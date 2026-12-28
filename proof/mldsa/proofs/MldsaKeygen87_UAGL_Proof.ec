(* crypto_sign_keypair of ML-DSA-87 against keygen_derand (FIPS 204,
   Algorithm 6, ML-DSA.KeyGen_internal).

   kg_*                    pk and sk are the keys of the seed xi
   crypto_sign_keypair_*   the same with frame, bounds and termination
   *_eq                    the same against the procedure of the specification  *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof.
require import MldsaKeygenSpec_UAGL_Proof MldsaUniform_UAGL_Proof MldsaExpand_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL.
require import MldsaKeygenW_UAGL_Proof Mldsa87Kg_UAGL.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87: frame of 104880 bytes, callees below it                        *)

op [opaque] kgeo_87 (pk sk xi s : int) =
  106240 <= s < 18446744073709551616 /\ pk + 2592 <= 18446744073709551616 /\ sk + 4896 <= 18446744073709551616 /\
  xi + 32 <= 18446744073709551616 /\ disjN pk 2592 sk 4896 /\ disjN (s - 106240) 106240 pk 2592 /\
  disjN (s - 106240) 106240 sk 4896 /\ disjN (s - 106240) 106240 xi 32.

lemma kgeoP_87 pk sk xi s : kgeo_87 pk sk xi s =>
  106240 <= s < 18446744073709551616 /\ pk + 2592 <= 18446744073709551616 /\ sk + 4896 <= 18446744073709551616 /\
  xi + 32 <= 18446744073709551616 /\ disjN pk 2592 sk 4896 /\ disjN (s - 106240) 106240 pk 2592 /\
  disjN (s - 106240) 106240 sk 4896 /\ disjN (s - 106240) 106240 xi 32.
proof. by rewrite /kgeo_87. qed.

equiv kg_87 (_pk _sk _xi _sp : W64.t) (_m : global_mem_t) :
  UMldsa87Kg.f_crypto_sign_keypair ~ Skip.f :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_xi{1} = _xi /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    kgeo_87 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp)
    ==>
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list (kpk_87 (bytes _m (to_uint _xi) 32)) /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list (ksk_87 (bytes _m (to_uint _xi) 32)) /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (to_uint _sp - 106240, 106240)] /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (kgeo_87 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp)) => [hg | hn]; last by exfalso => &1 &2 /#.
have [hs0 [hpk [hsk [hxi [dps [dfp [dfs dfx]]]]]]] := kgeoP_87 _ _ _ _ hg.
have [x ex] : exists x, x = bytes _m (to_uint _xi) 32 by exists (bytes _m (to_uint _xi) 32).
have [f ef] : exists f, f = to_uint _sp - 104880 by exists (to_uint _sp - 104880).
have [fp efp] : exists fp, fp = u_sub _sp (W64.of_int 104880) by exists (u_sub _sp (W64.of_int 104880)).
have hfp : to_uint fp = f by rewrite efp ef sub_at /#.
have hu : forall o, 0 <= o < 104880 => to_uint (u_frame fp o) = f + o by move=> o ho; rewrite efp ef frame_o /#.
have hl : forall o, 0 <= o < 104880 => to_uint (u_lea8 (u_frame fp o) W64.zero) = f + o.
+ by move=> o ho; rewrite efp ef loc8 /#.
have hlx : forall o z, 0 <= o < 104880 => 0 <= z => o + z < 104880 =>
    to_uint (u_lea8 (u_frame fp o) (W64.of_int z)) = f + o + z by move=> o z h1 h2 h3; rewrite efp ef loc8x /#.
have hv : forall o k (i : W64.t), 0 <= o => 0 < k <= 256 => o + 1024 * k <= 104880 => 0 <= to_uint i < k =>
    to_uint (u_leas (u_frame fp o) i 10) = f + o + 1024 * to_uint i.
+ move=> o k i h1 h2 h3 h4; have h5 := hu o _; first by smt().
  have [-> _] := leas_poly (u_frame fp o) i k _ _ _; 1..3: smt().
  by rewrite h5.
have hF : 1360 <= f /\ f + 104880 < 18446744073709551616 by smt().
have hP : f + 104880 <= to_uint _pk \/ to_uint _pk + 2592 <= f - 1360 by move: dfp; rewrite /disjN /#.
have hS : f + 104880 <= to_uint _sk \/ to_uint _sk + 4896 <= f - 1360 by move: dfs; rewrite /disjN /#.
have hX : f + 104880 <= to_uint _xi \/ to_uint _xi + 32 <= f - 1360 by move: dfx; rewrite /disjN /#.
have hPS : to_uint _pk + 2592 <= to_uint _sk \/ to_uint _sk + 4896 <= to_uint _pk by move: dps; rewrite /disjN.
have cf : forall a n, f - 1360 <= a => a + n <= f + 104880 => cov [(to_uint _pk, 2592); (to_uint _sk, 4896);
    (f - 1360, 106240)] a n by move=> a n h1 h2 y hy; rewrite /outs /= /#.
have cp : cov [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] (to_uint _pk) 2592 by move=> y hy;
    rewrite /outs /= /#.
have cs : cov [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] (to_uint _sk) 4896 by move=> y hy;
    rewrite /outs /= /#.
rewrite (_ : to_uint _sp - 106240 = f - 1360) 1:/# -ex.
proc.
seq 25 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 48) 34 = x ++ [W8.of_int 8; W8.of_int 7]).
+ auto => &1 &2 [#] -> -> -> -> -> hs /=; rewrite -efp hs !hu //= !hl //=.
  have -> : u_addr8 (u_frame fp 48) (W64.of_int 32) = f + 48 + 32 by rewrite -(hlx 48 32).
  have -> : u_addr8 (u_frame fp 48) (W64.of_int 33) = f + 48 + 33 by rewrite -(hlx 48 33).
  have -> : to_uint (u_lea8 _xi W64.zero) = to_uint _xi by rewrite lea80.
  have [z [ez hz]] : exists z, z =
      u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero
      (u_zero _m (f + 48) 34) (f + 88) 128) (f + 216) 32) (f + 248) 64) (f + 312) 32) (f + 344) 64)
      (f + 408) 7168) (f + 7576) 8192) (f + 15768) 7168) (f + 22936) 8192) (f + 31128) 8192) (f + 39320) 8192) (f +
      47512) 57344 /\ frameN _m z f 104880.
  + exists (
      u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero
      (u_zero _m (f + 48) 34) (f + 88) 128) (f + 216) 32) (f + 248) 64) (f + 312) 32) (f + 344) 64)
      (f + 408) 7168) (f + 7576) 8192) (f + 15768) 7168) (f + 22936) 8192) (f + 31128) 8192) (f + 39320) 8192) (f +
      47512) 57344); split => //.
    by do 13! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
  rewrite -ez !u8c; split; last first.
  + by apply (seed34 _m) => //; [move=> y hy; apply hz => /# | rewrite /disjN /# | rewrite ex].
  apply (frL_in _ _ _ f 104880); last by apply cf => /#.
  apply fr_store8; first by smt().
  apply fr_store8; first by smt().
  by apply fr_memcpy => //; [smt() | smt() | rewrite /disjN /#].
seq 3 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 88) 128 = hs_87 x).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 (u_frame fp 88) W64.zero) (u_lea8 (u_frame fp 48) W64.zero) fp 128 34 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL hb /=; rewrite hs !hl //= hfp /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); apply cf; smt().
  by rewrite /hs_87 -hb; apply h.
seq 9 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA87.Bytes64.to_list (mrhop_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x))).
+ auto => &1 &2 [#] -> -> -> -> hs hL hb /=; rewrite hs !hl //= !hlx //=.
  have hz : size (hs_87 x) = 128 by rewrite -hb /bytes size_mkseq.
  have := split3 Glob.mem{1} (f + 88) _ hb => /=; rewrite -?addzA /= => -[e1 [e2 [e3 hf]]]; split.
  + by apply (frL_2 _ Glob.mem{1} _ _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by rewrite e1 /mrho_87 MLDSA87.Bytes32.of_listK // size_takel //= hz.
  split; first by rewrite e2 /mrhop_87 MLDSA87.Bytes64.of_listK // size_takel //= size_drop // hz.
  by rewrite e3 /mK_87 MLDSA87.Bytes32.of_listK // size_drop // hz.
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA87.Bytes64.to_list (mrhop_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA87.Bytes64.to_list (mrhop_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
      to_uint v_r{1} <= 8 /\ vr Glob.mem{1} (f + 47512) (to_uint v_r{1} * 7) (vA_87 x) 0 8380416) (8 - to_uint v_r{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_rhp h_ks /=; rewrite hs hL h_rho h_rhp h_ks vr0 /=.
    move=> mem safe sp' r; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks hi hvr; have e : to_uint r = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; while (v_pk = _pk /\ v_sk = _sk /\ v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\
      frL _m Glob.mem [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
      bytes Glob.mem (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
      bytes Glob.mem (f + 248) 64 = (MLDSA87.Bytes64.to_list (mrhop_87 x)) /\
      bytes Glob.mem (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
      to_uint v_r < 8 /\ 8 - to_uint v_r = z /\ to_uint v_c <= 7 /\
      vr Glob.mem (f + 47512) (to_uint v_r * 7 + to_uint v_c) (vA_87 x) 0 8380416) (7 - to_uint v_c); last first.
  + auto => &hr [#] -> -> -> -> hs hL h_rho h_rhp h_ks hr hvr hlt hz /=.
    have h0 := W64.to_uint_cmp v_r{hr}; have hr' : to_uint v_r{hr} < 8 by move: hlt; rewrite ltc // /#.
    have er : to_uint (u_add v_r{hr} W64.one) = to_uint v_r{hr} + 1 by rewrite uaddc // /#.
    rewrite hs hL h_rho h_rhp h_ks hr' hz hvr /=; move=> mem safe sp' c; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks hc hvc; have e : to_uint c = 7 by move: hn; rewrite ltc // /#.
    rewrite er; move: hvc; rewrite e (_ : (to_uint v_r{hr} + 1) * 7 = to_uint v_r{hr} * 7 + 7) 1:/# => hvc.
    by do ! split => //; smt().
  move=> z2; wp; exists* Glob.mem, v_r, v_c; elim* => m1 r0 c0.
  call (uni_w_87 (f + 47512 + 1024 * (to_uint r0 * 7 + to_uint c0)) (f + 216) (to_uint r0) (to_uint c0) x fp m1).
  auto => &hr [#] -> -> -> -> -> -> -> hs hL h_rho h_rhp h_ks hr hz hc hvr hlt hz2 /=.
  have h0 := W64.to_uint_cmp v_r{hr}; have h1 := W64.to_uint_cmp v_c{hr}.
  have hc' : to_uint v_c{hr} < 7 by move: hlt; rewrite ltc // /#.
  have [i1 [i2 i3]] := idx_rc v_r{hr} v_c{hr} 7 _ _ _; 1..3: smt().
  have ha := hv 47512 56 (u_add (u_mul v_r{hr} (W64.of_int 7)) v_c{hr}) _ _ _ _; 1..4: smt().
  rewrite ?i3 nonce_rc 1,2:/# ha i1 hl //= hs hfp h_rho /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] hr1 hf -> -> /=.
  have ec : to_uint (u_add v_c{hr} W64.one) = to_uint v_c{hr} + 1 by rewrite uaddc // /#.
  rewrite ec hz; split; last by smt().
  split.
  + by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); apply cf; smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rho); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rhp); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_ks); smt().
  do 3! (split; first by smt()).
  rewrite addzA; apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf) => //; smt().
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA87.Bytes64.to_list (mrhop_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA87.Bytes64.to_list (mrhop_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
      to_uint v_i{1} <= 7 /\ vr Glob.mem{1} (f + 408) (to_uint v_i{1}) (vS1_87 x) (-2) 2) (7 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_rhp h_ks h_A /=; rewrite hs hL h_rho h_rhp h_ks h_A vr0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks g_A hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (eta_w_87 (f + 408 + 1024 * to_uint i0) (f + 248) (to_uint i0) (vS1_87 x (to_uint i0)) fp m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_rhp h_ks h_A hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 408 7 v_i{hr} _ _ _ _; 1..4: smt().
  rewrite ha hl //= hs hfp (en1_87 _ _ x _ h_rhp) 1:/# /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] hr1 hf -> -> /=; rewrite ei; split; last by smt().
  split.
  + by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); apply cf; smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rho); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rhp); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_ks); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
  split; first by smt().
  by apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf) => //; smt().
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA87.Bytes64.to_list (mrhop_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
      to_uint v_i{1} <= 8 /\ vr Glob.mem{1} (f + 7576) (to_uint v_i{1}) (vS2_87 x) (-2) 2) (8 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_rhp h_ks h_A h_s1 /=; rewrite hs hL h_rho h_rhp h_ks h_A h_s1 vr0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks g_A g_s1 hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (eta_w_87 (f + 7576 + 1024 * to_uint i0) (f + 248) (7 + to_uint i0) (vS2_87 x (to_uint i0)) fp m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_rhp h_ks h_A h_s1 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 7576 8 v_i{hr} _ _ _ _; 1..4: smt().
  rewrite add_ci ha hl //= hs hfp (en2_87 _ _ x _ h_rhp) 1:/# /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] hr1 hf -> -> /=; rewrite ei; split; last by smt().
  split.
  + by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); apply cf; smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rho); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rhp); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_ks); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_s1); smt().
  split; first by smt().
  by apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf) => //; smt().
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 15768) 7 (vS1_87 x) (-2) 2).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
      to_uint v_i{1} <= 7 /\ vr Glob.mem{1} (f + 15768) (to_uint v_i{1}) (vS1_87 x) (-2) 2) (7 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 /=; rewrite hs hL h_rho h_ks h_A h_s1 h_s2 vr0 /=.
    move=> mem safe i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_rho g_ks g_A g_s1 g_s2 hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (copy_w_87 (f + 15768 + 1024 * to_uint i0) (f + 408 + 1024 * to_uint i0) (vS1_87 x (to_uint i0)) (-2) 2 m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 15768 7 v_i{hr} _ _ _ _; 1..4: smt().
  have hb := hv 408 7 v_i{hr} _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint v_i{hr}) h_s1 _; first by smt().
  rewrite ha hb hs /disjN /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split.
  + by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  split; first by smt().
  by apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //; smt().
seq 1 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 15768) 7 (vH_87 x) (-(2 + qB)) (2 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (ntt_w_87 (f + 15768) (vS1_87 x) 2 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 h_h0 /=.
  rewrite hu //= hs ?h_rho ?h_ks ?h_A ?h_s1 ?h_s2 ?h_h0 /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  by apply (vr_eq _ _ _ (fun j => ntt (vS1_87 x j))) => // j hj; rewrite /vH_87.
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vm Glob.mem{1} (f + 22936) 8 (vD_87 x) 6283009).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 47512) 56 (vA_87 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 15768) 7 (vH_87 x) (-(2 + qB)) (2 + qB) /\
      to_uint v_r{1} <= 8 /\ vm Glob.mem{1} (f + 22936) (to_uint v_r{1}) (vD_87 x) 6283009) (8 - to_uint v_r{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 h_h /=; rewrite hs hL h_rho h_ks h_A h_s1 h_s2 h_h vm0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_ks g_A g_s1 g_s2 g_h hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; exists* v_r; elim* => r0.
  seq 3 : true 1%r 1%r 0%r 1%r (v_pk = _pk /\ v_sk = _sk /\ v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\
      frL _m Glob.mem [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
      bytes Glob.mem (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
      bytes Glob.mem (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
      vr Glob.mem (f + 47512) 56 (vA_87 x) 0 8380416 /\
      vr Glob.mem (f + 408) 7 (vS1_87 x) (-2) 2 /\
      vr Glob.mem (f + 7576) 8 (vS2_87 x) (-2) 2 /\
      vr Glob.mem (f + 15768) 7 (vH_87 x) (-(2 + qB)) (2 + qB) /\
      v_r = r0 /\ to_uint r0 < 8 /\ 8 - to_uint r0 = z /\
      vm Glob.mem (f + 22936) (to_uint r0 + 1) (vD_87 x) (7 * (q - 1))) => //.
  + exists* Glob.mem; elim* => m1.
    call (acc_h_87 (f + 22936 + 1024 * to_uint r0) (f + 47512) (f + 15768) (to_uint r0) x fp m1).
    auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 h_h hi hvr hlt hz /=.
    have h0 := W64.to_uint_cmp v_r{hr}; have hi' : to_uint v_r{hr} < 8 by move: hlt; rewrite ltc // /#.
    have [i1 [i2 i3]] := idx_rc v_r{hr} W64.zero 7 _ _ _; 1..3: smt().
    have ha := hv 22936 8 v_r{hr} _ _ _ _; 1..4: smt().
    have hb := hv 47512 56 (u_mul v_r{hr} (W64.of_int 7)) _ _ _ _; 1..4: smt().
    rewrite ?i3 ha hb i2 hu //= hs hfp h_A h_h /disjN /=; split; first by smt().
    move=> _ mem safe sp' [#] e1 e2 hf -> -> /=; rewrite hi' hz /=; split.
    + by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); apply cf; smt().
    split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rho); smt().
    split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_ks); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_s1); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_s2); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_h); smt().
    have hw := vm_le _ _ _ _ 6283009 (7 * (q - 1)) _ hvr; first by smt().
    by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hw hf) => //; smt().
  + by call acc_ll_87; auto.
  wp; exists* Glob.mem; elim* => m2; call (red_w_87 (f + 22936) (to_uint r0 + 1) (7 * (q - 1)) (vD_87 x) m2).
  auto => &hr [#] -> -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 h_h -> hi' hz hvr /=.
  have h0 := W64.to_uint_cmp r0; have ei : to_uint (u_add r0 W64.one) = to_uint r0 + 1 by rewrite uaddc // /#.
  rewrite hu //= hs hvr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; rewrite ei; split; last by smt().
  split.
  + by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by split; [smt() | apply h].
seq 1 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 22936) 8 (fun j => invntt (vD_87 x j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (inv_w_87 (f + 22936) (vD_87 x) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_td /=.
  rewrite hu //= hs ?h_rho ?h_ks ?h_s1 ?h_s2 ?h_td /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  by apply h.
seq 1 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 22936) 8 (vT_87 x) (-(4211197 + 2)) (4211197 + 2)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (add_w_87 (f + 22936) (f + 7576) 4211197 2 (fun j =>
    invntt (vD_87 x j)) (vS2_87 x) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_ti /=.
  rewrite !hu //= /disjN hs ?h_rho ?h_ks ?h_s1 ?h_s2 ?h_ti /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  by apply (vr_eq _ _ _ (fun j => (fun j0 => invntt (vD_87 x j0)) j &+ vS2_87 x j)) => // j hj /=; apply vT_eq_87.
seq 1 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 22936) 8 (vT_87 x) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_87 (f + 22936) (4211197 + 2) (vT_87 x) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_ta /=.
  rewrite hu //= hs ?h_rho ?h_ks ?h_s1 ?h_s2 ?h_ta /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  by apply h.
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 31128) 8 (vT1_87 x) 0 1023 /\
    vr Glob.mem{1} (f + 39320) 8 (vT0_87 x) (-4095) 4096).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 22936) 8 (vT_87 x) 0 8380416 /\
      to_uint v_i{1} <= 8 /\ vr Glob.mem{1} (f + 31128) (to_uint v_i{1}) (vT1_87 x) 0 1023 /\
      vr Glob.mem{1} (f + 39320) (to_uint v_i{1}) (vT0_87 x) (-4095) 4096) (8 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_tc /=; rewrite hs hL h_rho h_ks h_s1 h_s2 h_tc !vr0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_ks g_s1 g_s2 g_tc hi hvr hvs; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr hvs; rewrite e /= => hvr hvs; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (p2r_w_87 (f + 31128 + 1024 * to_uint i0) (f + 39320 + 1024 * to_uint i0) (f + 22936 + 1024 * to_uint i0) (vT_87 x (to_uint i0)) fp m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_tc hi hvr hvs hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 31128 8 v_i{hr} _ _ _ _; 1..4: smt().
  have hb := hv 39320 8 v_i{hr} _ _ _ _; 1..4: smt().
  have hc := hv 22936 8 v_i{hr} _ _ _ _; 1..4: smt().
  have hd := vrP _ _ _ _ _ _ (to_uint v_i{hr}) h_tc _; first by smt().
  rewrite ha hb hc hs hfp /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] hr1 hr0 hf -> -> /=; rewrite ei; split; last by smt().
  split.
  + by apply (frL_L _ Glob.mem{hr} mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (by_outL Glob.mem{hr} mem _ _ _ _ hf _ h_rho) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL Glob.mem{hr} mem _ _ _ _ hf _ h_ks) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL Glob.mem{hr} mem _ _ _ _ _ _ hf _ h_s1) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL Glob.mem{hr} mem _ _ _ _ _ _ hf _ h_s2) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL Glob.mem{hr} mem _ _ _ _ _ _ hf _ h_tc) => y hy; rewrite /outs /= /#.
  split; first by smt().
  split.
  + apply (vrSL Glob.mem{hr} mem _ _ _ _ _ _ hvr hf); first by move=> y hy; rewrite /outs /= /#.
    by rewrite -(vT1_eq_87 x (to_uint v_i{hr})) 1:/#; apply hr1.
  apply (vrSL Glob.mem{hr} mem _ _ _ _ _ _ hvs hf); first by move=> y hy; rewrite /outs /= /#.
  by rewrite -(vT0_eq_87 x (to_uint v_i{hr})) 1:/#; apply hr0.
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 39320) 8 (vT0_87 x) (-4095) 4096 /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = (MLDSA87.BytesPK.to_list (kpk_87 x))).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (pack_pk_87 _pk (u_lea8 (u_frame fp 216) W64.zero) (u_frame fp 31128) m1 (mT1_87 x)).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_t1 h_t0 /=; rewrite hs !hl //= /okv !hu //= /disjN /=; split.
  + do ! split; 1..5: smt().
    by move=> j hj; have := vrP _ _ _ _ _ _ _ h_t1 hj; rewrite /vT1_87.
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cp.
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t0); smt().
  by rewrite h /kpk_87 /b32_87 h_rho MLDSA87.Bytes32.to_listK.
seq 3 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (f - 1360, 106240)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA87.Bytes32.to_list (mrho_87 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA87.Bytes32.to_list (mK_87 x)) /\
    vr Glob.mem{1} (f + 408) 7 (vS1_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 7576) 8 (vS2_87 x) (-2) 2 /\
    vr Glob.mem{1} (f + 39320) 8 (vT0_87 x) (-4095) 4096 /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = (MLDSA87.BytesPK.to_list (kpk_87 x)) /\
    bytes Glob.mem{1} (f + 344) 64 = (MLDSA87.Bytes64.to_list (ktr_87 x))).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 (u_frame fp 344) W64.zero) _pk fp 64 2592 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_t0 h_pk /=; rewrite hs !hl //= hfp /disjN /=; split;
      first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); apply cf; smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_s2); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_t0); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_pk); smt().
  rewrite /ktr_87 /MLDSA87.H_tr -h_pk; rewrite MLDSA87.Bytes64.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
wp; exists* Glob.mem{1}; elim* => m1.
call{1} (pack_sk_87 _sk (u_lea8 (u_frame fp 216) W64.zero) (u_lea8 (u_frame fp 312) W64.zero)
  (u_lea8 (u_frame fp 344) W64.zero) (u_frame fp 39320) (u_frame fp 408) (u_frame fp 7576) m1 (mS1_87 x) (mS2_87 x) (mT0_87 x)).
auto => &1 &2 [#] <- _ -> -> _ hs hL h_rho h_ks h_s1 h_s2 h_t0 h_pk h_tr /=; rewrite hs /=; split.
+ rewrite /psk_87 /okv !hl //= !hu //= /disjN /=; do ! split; 1..13: smt().
  + by move=> j hj; have := vrP _ _ _ _ _ _ _ h_t0 hj; rewrite /vT0_87.
  + by move=> j hj; have := vrP _ _ _ _ _ _ _ h_s1 hj; rewrite /vS1_87.
  by move=> j hj; have := vrP _ _ _ _ _ _ _ h_s2 hj; rewrite /vS2_87.
move=> _ mem safe [#] h hf -> /=; split.
+ by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
split.
+ by rewrite h /ksk_87 /b32_87 /b64_87 !hl //= h_rho h_ks h_tr !MLDSA87.Bytes32.to_listK MLDSA87.Bytes64.to_listK.
split; last by rewrite efp add_sub.
by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cs.
qed.

phoare crypto_sign_keypair_87 (_pk _sk _xi _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Kg.f_crypto_sign_keypair :
    v_pk = _pk /\ v_sk = _sk /\ v_xi = _xi /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    kgeo_87 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp)
    ==>
    bytes Glob.mem (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list (kpk_87 (bytes _m (to_uint _xi) 32)) /\
    bytes Glob.mem (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list (ksk_87 (bytes _m (to_uint _xi) 32)) /\
    frL _m Glob.mem [(to_uint _pk, 2592); (to_uint _sk, 4896); (to_uint _sp - 106240, 106240)] /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
bypr => &m h; have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
by byequiv (kg_87 _pk _sk _xi _sp _m).
qed.

equiv crypto_sign_keypair_87_eq (SIB <: MLDSA87.XOF_SIB) (RO <: MLDSA87.LeakyRO) (_pk _sk _xi _sp : W64.t) (_m : global_mem_t) :
  UMldsa87Kg.f_crypto_sign_keypair ~ MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, SIB, RO).keygen_derand :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_xi{1} = _xi /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    kgeo_87 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp) /\ arg{2} = b32_87 _m (to_uint _xi)
    ==>
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list res{2}.`2 /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list res{2}.`1 /\
    frL _m Glob.mem{1} [(to_uint _pk, 2592); (to_uint _sk, 4896); (to_uint _sp - 106240, 106240)] /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (keygen_derand_87 SIB RO (b32_87 _m (to_uint _xi))).
call{1} (crypto_sign_keypair_87 _pk _sk _xi _sp _m).
by auto => &1 &2 [#] -> -> -> -> -> hs hg -> /=; rewrite hs hg b32E_87.
qed.
