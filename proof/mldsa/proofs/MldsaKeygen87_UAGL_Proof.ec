(*
UAGL ─ MldsaKeygen87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeygen87_UAGL_Proof.ec ◇
║  kapsam ─ 40911 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5ad0932e8eca8c6e8605ab4cad387852fd309e92d9327af4224fed26888d0d22f6252d6e89e431058a17f25cc551aa712fcfbed62afd021a93a70aee58fc5006
║
║  fa2a3303db7d54fa006d3fb824bcefccb561ad1af55825dd6fc3fa7356e22af3679fb6d02f881a0b8fca7580c5fa096d91cb9bafc16670dbb2d8643616c49006
║  9bb7358c0c0aaa1eef6ea64a761cacb3487d6b0eaa6dba0f295f51d446cac293975ddec77e41532e12f7d7a6fbbc5c973dd8f0445c3bd1215468be00e77c75dc
║  0c6757040af15e466254b449f2d73b0ac7615d59c377947d19e3618a47d1a5ea4aeb14d8e76a9c77934d5750e9dc36918a4338fb1e70031c81a035bc89d6db6a
║  2acbac73645ae486265ca974e711ae94401b6d5883d6192a8f351aee4189d8985e7ec55f4d7887a936ed153d5423f6fc5bd3e30fba28386f6eadd8769195a0c8
║  9e6350f818cb24a8085031bcaa1e4f83e51d7d9ad7d16d05bd8ef931a31555220e79b63e64d3e4fcf86eebb1e658d6cb41c54fbc83654951106ff9cb5d1cd060
║  391d119a1347743ea5df1f52962df7c2fc3cc693457e05d4595a8aa72059847005f416b2e24b8b6a5557ed5d603434f237c408b649b8b7b9ebcc9ae370eb3273
║  647be4c004c55ad2e415a63d228b9be115fa984edbcf017d1012d5329962d099648a673626014e7c5dc25faf39518053ea5a2551c549dc9f7a71295931794bab
║  ba8739ff9ccab53ff56c119430460db4afefe221ee5a0b40bee806a6e66c8b64d1980b0fcef4e58377ed64e6989f706756c9ec0045d2d6ebcbdab4745f64173e
║  63817ebc44a13bf95ad2b972b07eea91fbb25b67d2875afe7287ac3b3a2ce9db09761af6b684e929fdb4e684c5c7134e33753519046a9b761b35e917703c30d9
║  f8117477369924d5cb14b4f3737b9e9b588ce239521fb741c2de9a1bd1281677f5808dd9d05d402dfd05755d1ed3a051e5856082b3083c46a6b0b181bb93b2f2
║  ef059a69bfb9d7862f0ec0395b67d3eb64d677d1ce3df9877e5d1c3a2cfc480023c4b31d24f6aeb123dd1cb37954571221c823810ccbbc23e5ea8a19258b4164
║  4a356bb81ad25aadb4c08fe0c29149d6ee1f1f40a25b43bdd81c9f03fcc31c4649179b896c8c36c6a0e9f2ecee90470256fdd6f5fc3fdf478dbd015b8839aa48
║  d53a3363addd91cebaed6ca0f730662023f507c6a2b4588e9a22d5bcb711ce786c77239f6db3990cdd161b8f3feef7e96cfcb46b0dba76ac43bc18c99b3a42fd
║  32b3bd079a492c6e28d42a85e0f9aec4e04965686776abd3c133fd5a93bb4f7db4b75dea96ddef073c47aae5cc623762ba36a82ac5e72613c4343a0bf82fcc6d
║  a97d4076178151789b8581409170d2f06308e912d6eba22a4453009c00c5a0d3d2144701471905184a2759ec1e853dfa0c0a1a02c6c3ed28ba20d3035e438961
║  144b79e561efdf9aea7b67fba713c016ec4c4902a04efd266cb9d65c131e0b9717f376f195d0641f2b7d6db1fd5d481044f312ad5fe31b16d22b120f127b222c
║  519e4e2b2e6be817a846563e37ff11d2d7ca3f594d8e67091d96b3a4a1683a35fba58adfcd2963679cb910dba3115b5a57d653adf21beed20d59faf2fb4513c6
║  a2dd38b0b31f7fcf6270e319f9be3703a85a120d2436e66b08c447b7a3f012f677403d06713919c74d7fee0ac4e4dac0065ee09164ea484d577d55a10d2a725c
║  3f1a88dc501d38cf3b2d8d3de41828395031cf96c374ad20533b0b47e2c888df211e48dc116942dee57ea1dc9ecfe11debc7cdcca4cc25d6abd21e151e2905fd
║  80fbfb82f7117cdfb1f12e8aa61876b88e941ff5950c081a5228fcf35e8366a39802d6db91d16d626dd404d437d1343574e85342dbaff3c7e6da8871769ff14b
║  2001400199c8bc978402b07b69e61297ce82fe6e1eb65bda2f4431d01d912c125dcc90e0769d091a55cc34beac9170c8896acc2eb4a6dfb9e835b6f08a496bde
║  765cb19cedbee86ec5fbb85f5ed3588b18646f4511d9c3f1729ceaeda7345c6b6a10a27abf71e7defcb42a3c95660261198537b6041830d622eac0169077fda7
║  8bff95209eee2bda2fc955c0d591c993b9886de14baf560f2d0848388fb2c8dbbcd7c43d889f8b58a204db87b8d4982b8c027e814d1dfc3a3c42ea6f97dbb7f0
║  e036999a2a41a81aeaaba5bd3d11f20b2d34938ed740569a2e258e18e0671974f83e19f0e5dd5e6b36881b9b61fb3eeefb86a1f41a37736f03d2a9e076abd195
║  24b7d1aaea025df395aabe21a60f13284cb41066989a6af49a5672c4c6229257f6c54e885e1b59ec5ee693afb7134da712ae23729371758521ca071a490e0f93
║  b27fbdc80e4693d38bed3b592088760484311673a71a1c33d0a012f7c14a91a5be25a375cc42bc2c67effcf7588225117998828e6c9204bf9f824a84743723a7
║  501d01662017735af820a7b7c4abc9b00a4d67f62c748f784d15e73ed6ab3962c682aaf10259d95ab038a473e212ea599e778a78d054f69bbb05a24cb3bf0a4c
║  f9e8840a582f8b8e6b8618c85c9715d1f35dc0adce50791cc4772cf442f2962051177d14bd1bae0aa9f20b1ee20dcabc33eba513b788170dd49ff291b3301df9
║  e731e0f35527a92955d77ea99fa51107bf8a7795fce2af8ab459c9d47672731924c4d04c789529bb308ecc5ad8099677186358eaa88430b11f127f88d6d41731
║  4f57a07d9fe820428ae37ca9982e63036f7a37ff46267378735833fd2dad5a74a4c0e305095a7d71d6c4d98d4036ec64c37330b97fd1fb8a740fdb440de03aa3
║  498b3af701ec13037f9d01a0fe0b58ba707989e4df49cc8e22bde23cc31fc2b663d7a0bfc138ca1db24398b7be21e4578a2a755ff468ca4769b8ac96f6f0bc0f
║  4862e10449842d5a0a9c7c83a540535aeb6c7064c121aac1f0450de6972b49c07c098d67fbd9c5541d18e8501946c346a6e515095830205a1506b624a069cee3
║  88f152c8860d6e307b7c94e272c183c78b6a431a2a191aa8c187a404256ad4c554470879ecc6afbd37eed56b4529985c2efdc3785fd0b88dcb8c1bdea829dfed
║  156cadc77318b30fc50539cfc0cb03c4f48dd0c6c21765482c22dde9a8cf5ab5e7857d384d11350c8977a518bb0439d8ed8bfc79a863b1200b4b01dfb0e30a5f
║  bea401411f1d2c854cf31eb5538bf3426de67e65e68b66da3bcc8995dfe3ddf1685bb2c61b4b3aa3149949efaeb0763f9562947a5aa11fe75ff4e1856953584e
║  3c4891b1e03b3887cbd729f7ed8d95b0648471e7f53286aa389e7a74fb6ca19c8fc9fb972c0a0219731d2e92c1e7fd5890d78e6fabb2a3761f9cdb22e948625a
║  518d596a1a16e7aa11ae0ea7d56e825973c3143d79104c4bbda8b790260ff754a6cb7c25f172abb06d753320664b2ce1ec1ae6e860a77e297eef950ffc802342
║  fe12267d4f9475209c8e832438b928da1025e4737c1b7c02ab76f57442527dba11b374ee1d79c038c659a84ca2e051e9a04a6a6df5e58c59adb59d0ca6cedbb4
║  b652422bd6ce29d7252cfcf2badc4fab6637e74c3731d14fe9bc5c492918ff27f9e1948230ea86f12d44785de7e3e27961d9d9cff22a09b1d6bb61413d0a39ac
║  c7c601cb0fa171dbf20ae933089f819056fd57d77f4b7a773517e7896080ccd634f01c1c958be89cde90882102a18a8818581008286c99253c52791fdc645613
║  8a9e176a4156addccfeeb64a816bb2fb5874f8c07badb36d13b17b8097ec0eb6c2611a597dba79e13db735a4d7e977068ccf6c31438107e7e250c5de553988f2
║  f5029a8b0c8ac8d7abb1776fa68e76dabdf5faae051e7bbadba48cde362591c91b7e9b99f443f8c2e40af43786a1e353f57a3e229dbfcd1b187ba507c17ea895
║  7126fd4c53e5fe11a69dcab82004213861767f23663697dbde176bc9abb595942945d6ebf6ec6d2352b6cdffa8e1f282c316ee802567c9a056efdfa34ba45961
║  c7b6660062a7bf095cfbef4347994d0c71429605dad0f7444742721249b5a94c29d1262d9daaccc1d5029d0e86e97ed68648c2b555c43c7396b905bc94a30100
║  9f9467e73d5743e37806efae9aefc5c1c4c738cc6694e5b4b4e0b42d8fd894b64c6b04f03b832c0dd9b616a2a60938b96799d226ece4e058b501d1baeb1e2245
║  d029559066316a1cfc52f5ccdb6514eb32c4b2758b12b8dc5d1af2aa48769cfbf7de5fa872e6fb697d3aef45b59ce1195dd7be22403d30ecc8e3a1874d4c72a2
║  40d0d3361aa91d84201573b839ab4395765d208b5a53e7be68cbd27700b4c769235e34e58729e8028ebb370c9a0895881f367cd26ce860cb127e4052abe51aae
║  6b1c839e85b07394c1c5d4769afccaa9e2bcb39cbf979fd9cea575f2b7fe129daa386172d307c875d30548ae0ab8d59169079fc775a63b14e647f2f9b5ea972c
║  4e1b5b513c48974e157f1d888b4ec6be87940ff58bcc3fee23663950273d3934dc8036e80b8d89aa0b5181abce4eb0630fc2bece35e862df9a7c149be3282ea7
║  261624b7ce7c9b618c4741393c12ece7a49195b914587c628d31f7b5a6e207791682ec98d4ec162f11bd1f7c068dcc15ade91f53308770728743a5720a1c646e
║  47c3b130f5c4aef57c2775219c49ed7391fb33eb3e682ac7cf27aebf7277d86c4df002c3ff4333c7adbba0548c285157287c691a1be8736dab118d3f175d4174
║  692c6f2e9115f59c948b95bae85d5e4c5ce613d1a8c2d94eaf336b601e36d3073812402ae01f6275ebfefd75970d5be0baac7a94ed4f944ba2f300244c4ea0bd
║  36b7e839fc9a234346d976e1ec183c86b98f787f1b5f173b6c96cf3287f8e3b57e9aaea299ca14808f4dcbb33448a127110647826e50f00fae2f6a3b6b2ca405
║  f49b91dd6bf9a7618f564b2a7abf80795fc859c2846c40e833ab5682ce511f035394db7db92e28c156e25b46a9d8fb95c8f39354504fce6f0eeee742a754ad7d
║  77b804aa5ed17d7e25ad15f7283048e8b7f1feb6cc00b37c9e335b5a4b9d40262e33a81e96a54046251905117f66eb3a39978d88480018f345b8490f7fd6a545
║  041282739d05d26ad1dc4f8b5b85a62d1ec401f42eaa423be77634455e98caf9fe13341c9dbf7339a30b0987f218ca58167e79760a8d84c0d12aac741403ed5f
║  64b183bb08dffac400f2ebc71b91101970afd8d140ef8caef7cdb38c5417d482aff4a63cec89e9fe921385191a49f4f5916033d7d1fbcc90ec63bc47106b78af
║  fb2239477ae918314a3efc7b306d77c9d6ce3f4d73467ca0b02085ae677a480f02ee7818914cdb69dfa53cc8ce821e02e3689720317e2485faef62aa79f154cd
║  47635d295e13c3609c0ea3f51e3c615c4b646ebe60ac721046e0fc4b415d9598bd63f3940051adeb0b904235395b402d7dc5bd73799bb614d2aa518e991d0c06
║  e6c4597bb3cee7a616388e80518e28cb20d127095c9d11f79a88c9e531441f49c871995dceaaf9ec682d9f800015523588f10d57778b00bd1ce7fe7f9f319bfb
║  10cd7042ddb9803b0edd08348b9f244847f78b6ac305c5f1db3df13caf1ee87cfe3ec9a93aa9fd4b1df493ff414b7fa63a4337f82b1a2e2efee22919d5cb9ba5
║  74dbb8b7fc9e163e747791f2934cb7b27b286adedbf3713142030840688594f6e41935be04fc02f8fb8eea395c27cbc14f1ba57cf1767a1c77247e2bddef0fff
║  0eac62786a772c7b4beae85d43e96bc4c060f28f1e1699e20c0509b4acd4c75586c0968ff91f12f18252a88eb2418bf15bee3504a8d03aa135d2bce8e442b27c
║  21db2e019f9c7be39aaaec07b1db827dec0699d0cf51d6166a88bb508e4f6cc6fa17d8c212586c4820181b841745b398a70bfd52bc6979f5b33863e72af2c4ae
║  dfd1f4825b6b1f677858b77dbeb6582029ba2063e7e03d6c82f32956736ee3dcacf0871eaa763b6f177a3dd6586d07d79a7bc79800ec794ffb980e26d94babe6
║  bd9bcc6791854fd5af69f9fbc3386500c8dacf31560172e97c82db8f9cfa222af258742adb2727b5a69a97d3d89857cf9391fb60911096c1f0eccc9df85702a3
║  9058106cc9efbcfc7ceed0b09d995323d760682b471c4df9ce22331eda747b21abdae9c7fbd4125302136fbe3e531a93b638c8d6b167603a154ffddcb8002cfc
║  bd7632b7e065e057b8d16fe51abbf0ed515980c36141327b350aa6208378fef232316bf23036eb5e797f147ea02000badb268bda6881d326f094de18894d6548
║  53797782fb4bf16729b03b3734c1de1b95d6ef5940df3cf29cc1740b5d226206d7a1753211fda97bc44e604dcf8251ab2f501b3da84468c7c8dee03f7eadb4e9
║  9a29cc30da8940507d736654ee72ec95bf86bb2c0de451aa87e78636db52805bd0d3373326a40d9c6cda4d34de759f4af5b00dd388a6b8148548f495a8410bbe
║  f3b419500142d3a3ce8f5945d5d008adf047be3b6f07b79ae9a14f3b575c630db6c08a3c11c3b6161a7982e6392f332dd5fc711d74f1440de5b6ee92f182d474
║  1617820344518998091f595baad5deeaf7fa2b4fbcd9da192132377f97b8e2081e253942548ebdeff01b1c40a1b9dcfe19506eb8c6e200000000000000000000
║  0000000000000000000000030812171f293036
╚═══ 1 ═══╝
*)
