(* crypto_sign_keypair of ML-DSA-65 against keygen_derand (FIPS 204,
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
require import MldsaKeygenW_UAGL_Proof Mldsa65Kg_UAGL.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: frame of 65968 bytes, callees below it                        *)

op [opaque] kgeo_65 (pk sk xi s : int) =
  67328 <= s < 18446744073709551616 /\ pk + 1952 <= 18446744073709551616 /\ sk + 4032 <= 18446744073709551616 /\
  xi + 32 <= 18446744073709551616 /\ disjN pk 1952 sk 4032 /\ disjN (s - 67328) 67328 pk 1952 /\
  disjN (s - 67328) 67328 sk 4032 /\ disjN (s - 67328) 67328 xi 32.

lemma kgeoP_65 pk sk xi s : kgeo_65 pk sk xi s =>
  67328 <= s < 18446744073709551616 /\ pk + 1952 <= 18446744073709551616 /\ sk + 4032 <= 18446744073709551616 /\
  xi + 32 <= 18446744073709551616 /\ disjN pk 1952 sk 4032 /\ disjN (s - 67328) 67328 pk 1952 /\
  disjN (s - 67328) 67328 sk 4032 /\ disjN (s - 67328) 67328 xi 32.
proof. by rewrite /kgeo_65. qed.

equiv kg_65 (_pk _sk _xi _sp : W64.t) (_m : global_mem_t) :
  UMldsa65Kg.f_mldsa65_crypto_sign_keypair ~ Skip.f :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_xi{1} = _xi /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    kgeo_65 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp)
    ==>
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list (kpk_65 (bytes _m (to_uint _xi) 32)) /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list (ksk_65 (bytes _m (to_uint _xi) 32)) /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (to_uint _sp - 67328, 67328)] /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (kgeo_65 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp)) => [hg | hn]; last by exfalso => &1 &2 /#.
have [hs0 [hpk [hsk [hxi [dps [dfp [dfs dfx]]]]]]] := kgeoP_65 _ _ _ _ hg.
have [x ex] : exists x, x = bytes _m (to_uint _xi) 32 by exists (bytes _m (to_uint _xi) 32).
have [f ef] : exists f, f = to_uint _sp - 65968 by exists (to_uint _sp - 65968).
have [fp efp] : exists fp, fp = u_sub _sp (W64.of_int 65968) by exists (u_sub _sp (W64.of_int 65968)).
have hfp : to_uint fp = f by rewrite efp ef sub_at /#.
have hu : forall o, 0 <= o < 65968 => to_uint (u_frame fp o) = f + o by move=> o ho; rewrite efp ef frame_o /#.
have hl : forall o, 0 <= o < 65968 => to_uint (u_lea8 (u_frame fp o) W64.zero) = f + o.
+ by move=> o ho; rewrite efp ef loc8 /#.
have hlx : forall o z, 0 <= o < 65968 => 0 <= z => o + z < 65968 =>
    to_uint (u_lea8 (u_frame fp o) (W64.of_int z)) = f + o + z by move=> o z h1 h2 h3; rewrite efp ef loc8x /#.
have hv : forall o k (i : W64.t), 0 <= o => 0 < k <= 256 => o + 1024 * k <= 65968 => 0 <= to_uint i < k =>
    to_uint (u_leas (u_frame fp o) i 10) = f + o + 1024 * to_uint i.
+ move=> o k i h1 h2 h3 h4; have h5 := hu o _; first by smt().
  have [-> _] := leas_poly (u_frame fp o) i k _ _ _; 1..3: smt().
  by rewrite h5.
have hF : 1360 <= f /\ f + 65968 < 18446744073709551616 by smt().
have hP : f + 65968 <= to_uint _pk \/ to_uint _pk + 1952 <= f - 1360 by move: dfp; rewrite /disjN /#.
have hS : f + 65968 <= to_uint _sk \/ to_uint _sk + 4032 <= f - 1360 by move: dfs; rewrite /disjN /#.
have hX : f + 65968 <= to_uint _xi \/ to_uint _xi + 32 <= f - 1360 by move: dfx; rewrite /disjN /#.
have hPS : to_uint _pk + 1952 <= to_uint _sk \/ to_uint _sk + 4032 <= to_uint _pk by move: dps; rewrite /disjN.
have cf : forall a n, f - 1360 <= a => a + n <= f + 65968 => cov [(to_uint _pk, 1952); (to_uint _sk, 4032);
    (f - 1360, 67328)] a n by move=> a n h1 h2 y hy; rewrite /outs /= /#.
have cp : cov [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] (to_uint _pk) 1952 by move=> y hy;
    rewrite /outs /= /#.
have cs : cov [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] (to_uint _sk) 4032 by move=> y hy;
    rewrite /outs /= /#.
rewrite (_ : to_uint _sp - 67328 = f - 1360) 1:/# -ex.
proc.
seq 25 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 48) 34 = x ++ [W8.of_int 6; W8.of_int 5]).
+ auto => &1 &2 [#] -> -> -> -> -> hs /=; rewrite -efp hs !hu //= !hl //=.
  have -> : u_addr8 (u_frame fp 48) (W64.of_int 32) = f + 48 + 32 by rewrite -(hlx 48 32).
  have -> : u_addr8 (u_frame fp 48) (W64.of_int 33) = f + 48 + 33 by rewrite -(hlx 48 33).
  have -> : to_uint (u_lea8 _xi W64.zero) = to_uint _xi by rewrite lea80.
  have [z [ez hz]] : exists z, z =
      u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero
      (u_zero _m (f + 48) 34) (f + 88) 128) (f + 216) 32) (f + 248) 64) (f + 312) 32) (f + 344) 64)
      (f + 408) 5120) (f + 5528) 6144) (f + 11672) 5120) (f + 16792) 6144) (f + 22936) 6144) (f + 29080) 6144) (f +
      35224) 30720 /\ frameN _m z f 65968.
  + exists (
      u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero (u_zero
      (u_zero _m (f + 48) 34) (f + 88) 128) (f + 216) 32) (f + 248) 64) (f + 312) 32) (f + 344) 64)
      (f + 408) 5120) (f + 5528) 6144) (f + 11672) 5120) (f + 16792) 6144) (f + 22936) 6144) (f + 29080) 6144) (f +
      35224) 30720); split => //.
    by do 13! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
  rewrite -ez !u8c; split; last first.
  + by apply (seed34 _m) => //; [move=> y hy; apply hz => /# | rewrite /disjN /# | rewrite ex].
  apply (frL_in _ _ _ f 65968); last by apply cf => /#.
  apply fr_store8; first by smt().
  apply fr_store8; first by smt().
  by apply fr_memcpy => //; [smt() | smt() | rewrite /disjN /#].
seq 3 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 88) 128 = hs_65 x).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 (u_frame fp 88) W64.zero) (u_lea8 (u_frame fp 48) W64.zero) fp 128 34 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL hb /=; rewrite hs !hl //= hfp /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); apply cf; smt().
  by rewrite /hs_65 -hb; apply h.
seq 9 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA65.Bytes64.to_list (mrhop_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x))).
+ auto => &1 &2 [#] -> -> -> -> hs hL hb /=; rewrite hs !hl //= !hlx //=.
  have hz : size (hs_65 x) = 128 by rewrite -hb /bytes size_mkseq.
  have := split3 Glob.mem{1} (f + 88) _ hb => /=; rewrite -?addzA /= => -[e1 [e2 [e3 hf]]]; split.
  + by apply (frL_2 _ Glob.mem{1} _ _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by rewrite e1 /mrho_65 MLDSA65.Bytes32.of_listK // size_takel //= hz.
  split; first by rewrite e2 /mrhop_65 MLDSA65.Bytes64.of_listK // size_takel //= size_drop // hz.
  by rewrite e3 /mK_65 MLDSA65.Bytes32.of_listK // size_drop // hz.
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA65.Bytes64.to_list (mrhop_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA65.Bytes64.to_list (mrhop_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
      to_uint v_r{1} <= 6 /\ vr Glob.mem{1} (f + 35224) (to_uint v_r{1} * 5) (vA_65 x) 0 8380416) (6 - to_uint v_r{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_rhp h_ks /=; rewrite hs hL h_rho h_rhp h_ks vr0 /=.
    move=> mem safe sp' r; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks hi hvr; have e : to_uint r = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; while (v_pk = _pk /\ v_sk = _sk /\ v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\
      frL _m Glob.mem [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
      bytes Glob.mem (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
      bytes Glob.mem (f + 248) 64 = (MLDSA65.Bytes64.to_list (mrhop_65 x)) /\
      bytes Glob.mem (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
      to_uint v_r < 6 /\ 6 - to_uint v_r = z /\ to_uint v_c <= 5 /\
      vr Glob.mem (f + 35224) (to_uint v_r * 5 + to_uint v_c) (vA_65 x) 0 8380416) (5 - to_uint v_c); last first.
  + auto => &hr [#] -> -> -> -> hs hL h_rho h_rhp h_ks hr hvr hlt hz /=.
    have h0 := W64.to_uint_cmp v_r{hr}; have hr' : to_uint v_r{hr} < 6 by move: hlt; rewrite ltc // /#.
    have er : to_uint (u_add v_r{hr} W64.one) = to_uint v_r{hr} + 1 by rewrite uaddc // /#.
    rewrite hs hL h_rho h_rhp h_ks hr' hz hvr /=; move=> mem safe sp' c; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks hc hvc; have e : to_uint c = 5 by move: hn; rewrite ltc // /#.
    rewrite er; move: hvc; rewrite e (_ : (to_uint v_r{hr} + 1) * 5 = to_uint v_r{hr} * 5 + 5) 1:/# => hvc.
    by do ! split => //; smt().
  move=> z2; wp; exists* Glob.mem, v_r, v_c; elim* => m1 r0 c0.
  call (uni_w_65 (f + 35224 + 1024 * (to_uint r0 * 5 + to_uint c0)) (f + 216) (to_uint r0) (to_uint c0) x fp m1).
  auto => &hr [#] -> -> -> -> -> -> -> hs hL h_rho h_rhp h_ks hr hz hc hvr hlt hz2 /=.
  have h0 := W64.to_uint_cmp v_r{hr}; have h1 := W64.to_uint_cmp v_c{hr}.
  have hc' : to_uint v_c{hr} < 5 by move: hlt; rewrite ltc // /#.
  have [i1 [i2 i3]] := idx_rc v_r{hr} v_c{hr} 5 _ _ _; 1..3: smt().
  have ha := hv 35224 30 (u_add (u_mul v_r{hr} (W64.of_int 5)) v_c{hr}) _ _ _ _; 1..4: smt().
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
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA65.Bytes64.to_list (mrhop_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA65.Bytes64.to_list (mrhop_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
      to_uint v_i{1} <= 5 /\ vr Glob.mem{1} (f + 408) (to_uint v_i{1}) (vS1_65 x) (-4) 4) (5 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_rhp h_ks h_A /=; rewrite hs hL h_rho h_rhp h_ks h_A vr0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks g_A hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (eta_w_65 (f + 408 + 1024 * to_uint i0) (f + 248) (to_uint i0) (vS1_65 x (to_uint i0)) fp m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_rhp h_ks h_A hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 408 5 v_i{hr} _ _ _ _; 1..4: smt().
  rewrite ha hl //= hs hfp (en1_65 _ _ x _ h_rhp) 1:/# /disjN /=; split; first by smt().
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
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 248) 64 = (MLDSA65.Bytes64.to_list (mrhop_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
      to_uint v_i{1} <= 6 /\ vr Glob.mem{1} (f + 5528) (to_uint v_i{1}) (vS2_65 x) (-4) 4) (6 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_rhp h_ks h_A h_s1 /=; rewrite hs hL h_rho h_rhp h_ks h_A h_s1 vr0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_rhp g_ks g_A g_s1 hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (eta_w_65 (f + 5528 + 1024 * to_uint i0) (f + 248) (5 + to_uint i0) (vS2_65 x (to_uint i0)) fp m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_rhp h_ks h_A h_s1 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 5528 6 v_i{hr} _ _ _ _; 1..4: smt().
  rewrite add_ci ha hl //= hs hfp (en2_65 _ _ x _ h_rhp) 1:/# /disjN /=; split; first by smt().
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
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 11672) 5 (vS1_65 x) (-4) 4).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
      to_uint v_i{1} <= 5 /\ vr Glob.mem{1} (f + 11672) (to_uint v_i{1}) (vS1_65 x) (-4) 4) (5 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 /=; rewrite hs hL h_rho h_ks h_A h_s1 h_s2 vr0 /=.
    move=> mem safe i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_rho g_ks g_A g_s1 g_s2 hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (copy_w_65 (f + 11672 + 1024 * to_uint i0) (f + 408 + 1024 * to_uint i0) (vS1_65 x (to_uint i0)) (-4) 4 m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 11672 5 v_i{hr} _ _ _ _; 1..4: smt().
  have hb := hv 408 5 v_i{hr} _ _ _ _; 1..4: smt().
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
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 11672) 5 (vH_65 x) (-(4 + qB)) (4 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (ntt_w_65 (f + 11672) (vS1_65 x) 4 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 h_h0 /=.
  rewrite hu //= hs ?h_rho ?h_ks ?h_A ?h_s1 ?h_s2 ?h_h0 /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  by apply (vr_eq _ _ _ (fun j => ntt (vS1_65 x j))) => // j hj; rewrite /vH_65.
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vm Glob.mem{1} (f + 16792) 6 (vD_65 x) 6283009).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 35224) 30 (vA_65 x) 0 8380416 /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 11672) 5 (vH_65 x) (-(4 + qB)) (4 + qB) /\
      to_uint v_r{1} <= 6 /\ vm Glob.mem{1} (f + 16792) (to_uint v_r{1}) (vD_65 x) 6283009) (6 - to_uint v_r{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 h_h /=; rewrite hs hL h_rho h_ks h_A h_s1 h_s2 h_h vm0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_ks g_A g_s1 g_s2 g_h hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; exists* v_r; elim* => r0.
  seq 3 : true 1%r 1%r 0%r 1%r (v_pk = _pk /\ v_sk = _sk /\ v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\
      frL _m Glob.mem [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
      bytes Glob.mem (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
      bytes Glob.mem (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
      vr Glob.mem (f + 35224) 30 (vA_65 x) 0 8380416 /\
      vr Glob.mem (f + 408) 5 (vS1_65 x) (-4) 4 /\
      vr Glob.mem (f + 5528) 6 (vS2_65 x) (-4) 4 /\
      vr Glob.mem (f + 11672) 5 (vH_65 x) (-(4 + qB)) (4 + qB) /\
      v_r = r0 /\ to_uint r0 < 6 /\ 6 - to_uint r0 = z /\
      vm Glob.mem (f + 16792) (to_uint r0 + 1) (vD_65 x) (5 * (q - 1))) => //.
  + exists* Glob.mem; elim* => m1.
    call (acc_h_65 (f + 16792 + 1024 * to_uint r0) (f + 35224) (f + 11672) (to_uint r0) x fp m1).
    auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_ks h_A h_s1 h_s2 h_h hi hvr hlt hz /=.
    have h0 := W64.to_uint_cmp v_r{hr}; have hi' : to_uint v_r{hr} < 6 by move: hlt; rewrite ltc // /#.
    have [i1 [i2 i3]] := idx_rc v_r{hr} W64.zero 5 _ _ _; 1..3: smt().
    have ha := hv 16792 6 v_r{hr} _ _ _ _; 1..4: smt().
    have hb := hv 35224 30 (u_mul v_r{hr} (W64.of_int 5)) _ _ _ _; 1..4: smt().
    rewrite ?i3 ha hb i2 hu //= hs hfp h_A h_h /disjN /=; split; first by smt().
    move=> _ mem safe sp' [#] e1 e2 hf -> -> /=; rewrite hi' hz /=; split.
    + by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); apply cf; smt().
    split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rho); smt().
    split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_ks); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_s1); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_s2); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_h); smt().
    have hw := vm_le _ _ _ _ 6283009 (5 * (q - 1)) _ hvr; first by smt().
    by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hw hf) => //; smt().
  + by call acc_ll_65; auto.
  wp; exists* Glob.mem; elim* => m2; call (red_w_65 (f + 16792) (to_uint r0 + 1) (5 * (q - 1)) (vD_65 x) m2).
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
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 16792) 6 (fun j => invntt (vD_65 x j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (inv_w_65 (f + 16792) (vD_65 x) m1).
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
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 16792) 6 (vT_65 x) (-(4211197 + 4)) (4211197 + 4)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (add_w_65 (f + 16792) (f + 5528) 4211197 4 (fun j =>
    invntt (vD_65 x j)) (vS2_65 x) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_ti /=.
  rewrite !hu //= /disjN hs ?h_rho ?h_ks ?h_s1 ?h_s2 ?h_ti /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cf; smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  by apply (vr_eq _ _ _ (fun j => (fun j0 => invntt (vD_65 x j0)) j &+ vS2_65 x j)) => // j hj /=; apply vT_eq_65.
seq 1 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 16792) 6 (vT_65 x) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_65 (f + 16792) (4211197 + 4) (vT_65 x) m1).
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
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 22936) 6 (vT1_65 x) 0 1023 /\
    vr Glob.mem{1} (f + 29080) 6 (vT0_65 x) (-4095) 4096).
+ while{1} (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 16792) 6 (vT_65 x) 0 8380416 /\
      to_uint v_i{1} <= 6 /\ vr Glob.mem{1} (f + 22936) (to_uint v_i{1}) (vT1_65 x) 0 1023 /\
      vr Glob.mem{1} (f + 29080) (to_uint v_i{1}) (vT0_65 x) (-4095) 4096) (6 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_tc /=; rewrite hs hL h_rho h_ks h_s1 h_s2 h_tc !vr0 /=.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rho g_ks g_s1 g_s2 g_tc hi hvr hvs; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr hvs; rewrite e /= => hvr hvs; do ! split.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (p2r_w_65 (f + 22936 + 1024 * to_uint i0) (f + 29080 + 1024 * to_uint i0) (f + 16792 + 1024 * to_uint i0) (vT_65 x (to_uint i0)) fp m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_tc hi hvr hvs hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv 22936 6 v_i{hr} _ _ _ _; 1..4: smt().
  have hb := hv 29080 6 v_i{hr} _ _ _ _; 1..4: smt().
  have hc := hv 16792 6 v_i{hr} _ _ _ _; 1..4: smt().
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
    by rewrite -(vT1_eq_65 x (to_uint v_i{hr})) 1:/#; apply hr1.
  apply (vrSL Glob.mem{hr} mem _ _ _ _ _ _ hvs hf); first by move=> y hy; rewrite /outs /= /#.
  by rewrite -(vT0_eq_65 x (to_uint v_i{hr})) 1:/#; apply hr0.
seq 2 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 29080) 6 (vT0_65 x) (-4095) 4096 /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = (MLDSA65.BytesPK.to_list (kpk_65 x))).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (pack_pk_65 _pk (u_lea8 (u_frame fp 216) W64.zero) (u_frame fp 22936) m1 (mT1_65 x)).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_rho h_ks h_s1 h_s2 h_t1 h_t0 /=; rewrite hs !hl //= /okv !hu //= /disjN /=; split.
  + do ! split; 1..5: smt().
    by move=> j hj; have := vrP _ _ _ _ _ _ _ h_t1 hj; rewrite /vT1_65.
  move=> _ mem safe [#] h hf -> /=; split.
  + by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cp.
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rho); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ks); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t0); smt().
  by rewrite h /kpk_65 /b32_65 h_rho MLDSA65.Bytes32.to_listK.
seq 3 0 : (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (f - 1360, 67328)] /\
    bytes Glob.mem{1} (f + 216) 32 = (MLDSA65.Bytes32.to_list (mrho_65 x)) /\
    bytes Glob.mem{1} (f + 312) 32 = (MLDSA65.Bytes32.to_list (mK_65 x)) /\
    vr Glob.mem{1} (f + 408) 5 (vS1_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 5528) 6 (vS2_65 x) (-4) 4 /\
    vr Glob.mem{1} (f + 29080) 6 (vT0_65 x) (-4095) 4096 /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = (MLDSA65.BytesPK.to_list (kpk_65 x)) /\
    bytes Glob.mem{1} (f + 344) 64 = (MLDSA65.Bytes64.to_list (ktr_65 x))).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 (u_frame fp 344) W64.zero) _pk fp 64 1952 m1).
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
  rewrite /ktr_65 /MLDSA65.H_tr -h_pk; rewrite MLDSA65.Bytes64.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
wp; exists* Glob.mem{1}; elim* => m1.
call{1} (pack_sk_65 _sk (u_lea8 (u_frame fp 216) W64.zero) (u_lea8 (u_frame fp 312) W64.zero)
  (u_lea8 (u_frame fp 344) W64.zero) (u_frame fp 29080) (u_frame fp 408) (u_frame fp 5528) m1 (mS1_65 x) (mS2_65 x) (mT0_65 x)).
auto => &1 &2 [#] <- _ -> -> _ hs hL h_rho h_ks h_s1 h_s2 h_t0 h_pk h_tr /=; rewrite hs /=; split.
+ rewrite /psk_65 /okv !hl //= !hu //= /disjN /=; do ! split; 1..13: smt().
  + by move=> j hj; have := vrP _ _ _ _ _ _ _ h_t0 hj; rewrite /vT0_65.
  + by move=> j hj; have := vrP _ _ _ _ _ _ _ h_s1 hj; rewrite /vS1_65.
  by move=> j hj; have := vrP _ _ _ _ _ _ _ h_s2 hj; rewrite /vS2_65.
move=> _ mem safe [#] h hf -> /=; split.
+ by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
split.
+ by rewrite h /ksk_65 /b32_65 /b64_65 !hl //= h_rho h_ks h_tr !MLDSA65.Bytes32.to_listK MLDSA65.Bytes64.to_listK.
split; last by rewrite efp add_sub.
by apply (frL_2 _ m1 mem _ _ _ _ _ hL (fr2F _ _ _ _ hf)); apply cs.
qed.

phoare crypto_sign_keypair_65 (_pk _sk _xi _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Kg.f_mldsa65_crypto_sign_keypair :
    v_pk = _pk /\ v_sk = _sk /\ v_xi = _xi /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    kgeo_65 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp)
    ==>
    bytes Glob.mem (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list (kpk_65 (bytes _m (to_uint _xi) 32)) /\
    bytes Glob.mem (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list (ksk_65 (bytes _m (to_uint _xi) 32)) /\
    frL _m Glob.mem [(to_uint _pk, 1952); (to_uint _sk, 4032); (to_uint _sp - 67328, 67328)] /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
bypr => &m h; have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
by byequiv (kg_65 _pk _sk _xi _sp _m).
qed.

equiv crypto_sign_keypair_65_eq (SIB <: MLDSA65.XOF_SIB) (RO <: MLDSA65.LeakyRO) (_pk _sk _xi _sp : W64.t) (_m : global_mem_t) :
  UMldsa65Kg.f_mldsa65_crypto_sign_keypair ~ MLDSA65.MLDSA(MLDSA65.MLDSA_XOFA, MLDSA65.MLDSA_XOFS, SIB, RO).keygen_derand :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_xi{1} = _xi /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    kgeo_65 (to_uint _pk) (to_uint _sk) (to_uint _xi) (to_uint _sp) /\ arg{2} = b32_65 _m (to_uint _xi)
    ==>
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list res{2}.`2 /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list res{2}.`1 /\
    frL _m Glob.mem{1} [(to_uint _pk, 1952); (to_uint _sk, 4032); (to_uint _sp - 67328, 67328)] /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (keygen_derand_65 SIB RO (b32_65 _m (to_uint _xi))).
call{1} (crypto_sign_keypair_65 _pk _sk _xi _sp _m).
by auto => &1 &2 [#] -> -> -> -> -> hs hg -> /=; rewrite hs hg b32E_65.
qed.
