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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fd7117d15d022dd8a4cd7eba8eb071536c440e3ccb150b16b32bcce113b098305a138072695335bfb5d0d95f8628c497b8a06540b4bcea835928d22c7effca07
║
║  7b752ab2fa4df413321a1c5921c9d0b219b59a9edabeadbffda690974f49d85680e174b6d28576bc7fdc481b7493775fbd4234906a75c7b4053d06fcde11675a
║  bdce8b09b3722a1966df821fa63761fdc9066ccbdcd2a9cd29f3201c381fb3a25ff82e66b8b21cfc47d402a1d987dddb369c88a449ee77ebe7fb53b3a7140a4b
║  b8adb5722048b0f246b6d34ad24ea25f2cbf825fb6109a20b4a2c294a7589b94b5c863226cb7e5701ac4ebe3137daf03180e07a622e7c4248c9917ccfb1c548a
║  b81955a603fa568597658444b22d09dac228d89121600c0f1756623af94b0da9bebe31a5a175210995975df9a4637eeefe2a805bf0eb29262da6c7453a3721bd
║  96e70bc1f325c6e29774519ae205c61f264a17f4d0602cbb327b68b516c27f0786f4316818a4f5e9016c1bcf5e69383df23fce20077f66f12283806a2e05b4c2
║  f2e7f4ba9ed62d2a7de09489334b1f625e83b9f513ec1c75391f72ae7b5852128fbf1292e08fb547f8ec8eeb3b4da8a9414da843d158f46013c8025dee4f5788
║  e323d22a69fb50ed3e619f9c47706d2e54f42ec4598274c855d97711d35ad74532c58c68dcb633622914072c240053fb8038ec4ec286c6004c67a9f1f67233e2
║  eef81d077d506782cbb3609bd0ad45573c60261a915ae937e7cc1f7f1906f6dd185416fc05678941680f7f58e357730f21825c1d23dba59f9788c4180c3a8bb3
║  a54bfa41f411ce54e5f22bb9338241a638a326bcbb58ba10fe129a07a0efa7910c6d13461d6ff9e6feec020ab5718715441f7923fb4318619c8fdc9fd9a983a4
║  1664b15afb5b623df162419f37153a5cf1a07d38c9c6129a4a948f380659ca01380c2d53990a48ce066f322ff91cbd2801de0271031458fa3b79b2b2c97e00f6
║  897263f285c1d020d7849076bd36a42f5df72b88529a8e8041a92aca6b512bd46dbfa1d22dd957d08e4bf9d095bdbf06d071f4bd973d36be60f6f5e3e7f056f7
║  13b2c484e8c5c8ec443cb6d86ee285ea90fe05ce0f1db3b1655e29310ec6bcd634219b233f806af6cc50d40f759cf9bab67b89f4f2dc4f9986ffde070227b39d
║  db4aea0b84aad401d1e717f0dfc4e75956a45a26a0622218fcba533fdb21892c011a6c85140b91a5ef78f82796b7cc47636d1c1ca73df343eabd91d5468aa42d
║  7ea9c97e7546eb4546f44ae328896c5a3adb708ca00967b3fb9a182a0112ca296640a763f536c698fbd25c87711847d7f48945623cbdeeb51a7efcb42982c541
║  c661800047fb2048674db3a45d08ee3145f5b485a10e8d4495c4a7674e57ab2fd32d9e9c2f0117bca3462520c733f8f3d88c1ed7f0f67ff76d8b1619fc5845dc
║  3c6f2dd7997388be62b4e41367b972514e9e577b7bfc134f0021e6ef3d9aaaf966123dca6bc7bd0b91227190586211bf7b8fb45857decc85e7586a15662843ce
║  d5f9df8a3a6379289f87c46e3530e075c0be10f7661a07a23ccb6a74e7f9719ac15526e385fc8373063e05e38346a9e8841f32fc468908538ce114e8a6be7fd7
║  e991f27b98279e4f2040c9fc83460c48bdd09f2bf3429a8f6cd969d4dd4a8280fbd4e92733d7e9458dc3cdd73c608e1e44c74bda6f5c617ba44d782af67ce677
║  5165be65a6719e41cfc080237eac28b3e434ab638325446af5c78cdb0392ce3e8c6f94652e905407563a0855e11058a571a98084d410587adc5ac92748b0b841
║  c6289791feea8166f13d6dba88692e9848f6b9e50c560841c9f9416df4dbc4b780f54cd49112cfcd34dd4acc0826a0ec79336024d660a8e05df1bcf0cd7141bd
║  09b22826daa2e9ac5ea4b332427a3aed689bab29c832d0e88889e0122d607235ba785fefe126287cb76dd515cb6749aca4abab3915f9bd25b07ddcf40c2254e8
║  dc6bd85c7459866bbf6462688b013e41266d1b21c5a2e88a380b11f5a7b7ef7b91c179ff4a5e890613d738aed628bf0c9d0de5046b9653c029d5d18929d264a2
║  214f39cb866adb05fa64320e6a29702e7d72296ed27fba853598133b37d5ee731067670e6da70bebb7f17b8e21255dff519585a05b951cd9b2602b1bd40da3bc
║  8ba1b5c02cfb0473a9135928bd56be0937238b6c476352a44fbd70c53f5221aa000867a73f6ab7538833c3bc4032912eb9f51472a72b8bb93ae78b3d284b05e5
║  5932e0ad68508e4ff56e7e03c71ddde58722eb1213cd5d6e6797c22bfbd8b8ed8b2dbe867a79f6b4164890994510045cd1fc17f254387b65f8077458bad03573
║  b9fd0eff85a04af3b893d49ea0257b5ea00a96fdd78de605062be1239106192a41ddc2d04b031181f15ac262b8608e91bc91f4e0e603eec125fedc079208c768
║  4bdbdd06eaa405fefc7c72b827f7236a378ab9063e1aa8535fbfbae025d8eaa4bf0bc12a396aa133441d522c50b73d4e95f9789e063b71ca0305fa584e491fac
║  c79fc1da7b572f82cb79b26905eb0e1fc3c66676f29bf404fec2abd1f59c69b2aaa384a3d9c4801f3197b3585b0a8a5601604e596cf185b01b7d25f0724c6687
║  bd100d8ccb240d0c531ac4fe8626dc121e99501a8a369a981e17eeef470a25c7d14fa7b7c6aca142c78e9cfc68ff5b229ef428b8dc323559cd9cd91c07adb354
║  6099bbc13f9309b1edf0cadcacf0dc03a17d2937750c125a496ed265fd35a6a8bb15fd90cd5c782b68b1f2a6d6eb3e65ac56b3a36803224ab2ecd1deabb6bd34
║  8f627d8f588a91e7de4fc9c99c0a3c21aafb0a30c6d2d5e9d5d7633af13f75cddcb4b699774c08ff6a60672394abc46bd2fdecf39a8fc071343da403c57684fb
║  a031a9bf5bbe27e2b786c705ebafa70030fdbdf9b0c74482826c32c0cbc75c42fb169d101cb11558f8cb27f39ed61418dbe83196d52750edf2b0a42d89780d8d
║  121ca2c5768b42f2c295f4d53c2ddaad4b172a09a05c609fade38a58a30708555c1f5036b58f01fe7c589d58af5d4874db4b70cf0266a9e72e7edea46ec43297
║  16b5d3e41895c2ec258f5b767330797bcd55501f03899afb35b9168a41349b1f150f36f9537f1140f609fe66045447cee66006536a901dd8523a2a3acb2922c2
║  f02d794bfed1839ff6a8fd1c58c6efe886c55e99142ca99d3d8e996cc78e3618a00526f364d5436c6b5388beddb54cd360c112fa9b9f85b880ff1e4a92b4b6e4
║  5198016629f36a1d1496680ce0f345940d99567ab4b2ff5c14aa9a36a55f9d8566d36e829dcc8ed5e3313f20e2ba7c19d03782f507844ff08b25946887bc2b5d
║  36a3d9e3be7e0ee901d9c20bc560f39c82cc61da8251ff16215c9fe74e627e5b9af36da224066a1f1f0fd14b58413b3f57e0d6e9b73bf87bbdbc1b5ee967adcb
║  519ce5522266863b6c3def1decebea0ec0f546256cbad8459ed266931c4c0489051fe405099364e9006a076464f13aee06a36b9767fce9edd220d324f074286c
║  f70c0e9856ee66bbfa8eb6a187e3b366323212c6901741b9caf1c44fd1085e8eaac6f02884d46fef25a948d19856613d6f70dbbfcfeda3d335ee0d6a06c9be1f
║  2366182c97e0efe8051cd75550d5258bdd061f3e36e760c98397f37a181e189de4e93f519dfd7553a0359d0426a02a9063142f43b99afb48b016ae2ba36ece14
║  9a3c78dcbc2aff47e50733ee93c5ac6d27a5b4443f9cda53471795a29ea0467aa41bed7f3b8c8e6477a8eced37abd6991eeb0e289fb9d5f03f1246f91cf39284
║  8f47e8a610f535d62c0c1b329db0d2ff1dca86e2d34e9564ff9e36a999258fcdc39b328ce90020afa6695d88a525deb3e6e5fbfaa78f72ebbea3abd9de3f54c4
║  c4f71496b2f78f2de0f15a92a71c3e0109b76baaa97774d4b937b56864124e34d087d8342adf6597a46613e8882cc2f2888eacf8ec85a41cd8b7baa8851979b7
║  c8897d188466e9c0612a575140c513872af9eb1607a28efaa13b166868ab69d234ef88af6fdbd311853d0ef6b527f0686b04cca89f53c01951f5323bdffe4ab9
║  c353c52d3961a7e21ea30221f0d03f75e651b0602cb104019b156592be526adac0256e9041da5f5393524e2592bf93f95b05d340775354089c4e3fe93a03e147
║  765218e0d59866ac72661d36048464129f59555479f6f53dd39896e15a6ad312b74b1d419a3e5973789310967779350cb4451fb9bf4d746bb3d1e2c10dcef06b
║  e347fd8e7b0e3bcf498d1d1ae5dc5db3f72648462d69e8022c40137e9bca00e630b6b3b70eda6bd76bab9a181f8950c0846ebf67863ad490bcf829ea1f3bcf73
║  3de6f000be97ef4b52d3f6d2fd751c4918b42bf36e5d73ce8b1eb63bad04ec5a65cbaa63c2840826baec1fa8a571145af770f462e3e45e792aa95386c06684d5
║  30593f5a830c4552a8bad1d037965cc82ab6cc38ac421961d5ac079e0880db26c88d7cd69f9f2d56e37ad99b38ef54c3d1f5bd090f28184334716eeaced41a66
║  f3600e9965ec958e0f8a8139a2658b6e2dbb4650fe86c26ca31e48696e79d6af9dd8f20e5082e4c6f7e78faefe56161118847382f5272d2a2d680be3823d589f
║  cdacb101ad5534388e38d64b8675ac8082cb62c0ef8946bd1bc6361ae6bd8a8f67938d45e33a17f0ef034fa363132d5d20e4f96e5d26ca9e4550478098dbbb73
║  40404215df778e5ead9fc7c64687867d426a1de43240e72ff77edc69973a0b57e57b906db2aeb2d1f8e0ab5600b12e3db17b9d4c75f0c25d1837ea23713564d5
║  ff9774a77080518339f8f50cba4bc5be5c3b22823156aa08671e4faa569f8676e8b27f12076094147329535acd85035cf607e3c0cc9583082453e3fda257a686
║  dc08f960a19e55ff3c6c404a91d8e3883bd6064b740103dbbf87ae6568bc9f96dd1951f9979aced2c79bf53cd92e6feda3193737fe4c0a92e90dfd54b80eae9e
║  4698bfc89a6ea37bf35ac191b955c57ec219a506a69f3b5473089d52c34399cda38fa9e8edd3c9a9e1a9a3bb609c0d86c126a782646db96d2fb7e7ea0c5b1a56
║  a61f3e5d365750e14726464b5e69d72ff15c7a9337c70d455f5d4f67ef0421dce66ab4bf083039da74eb561950f1030190bc935b9e43d934d1c3ec66211d8354
║  b6f7220e7e38330ec202f7a371a5b64512fe992346b74c97f5c1f52c98e932eed16a333441bfe58031f315e6eb6c219298149536e551a48cdedc149bbfc16187
║  f570a38948bb621a1fa11a2c24e55b75a168432a05b7166d840f4ca6e7ae78bd7bdc2f7a8de9d52882deb80647969ad0fad736fa728d8cd296cd82520838fd7d
║  11aec9f2c35b6ed0f9a2efc9d6a45fcac8a253cef4d360ff68c882f785807fb348651a263bd9aff7eff679b9a58ce675d8f0f76e1e483b0e65e838eeefd9371e
║  4ec403e9b7259238faac5cd2788bc1446debc627598dada71e625ffbaa7619cf2b35b111399749fd774e7bf8a9c5e43c5bb83b75d63f440f85720fb88f4a34aa
║  811b568ffee7e71ad790913999d5cba6872c8af7671a926591874808d38b8540f1b18f496d82b62fc4af031f7411d2d5fa9a2781c3066623ac3c8a2b43f201fe
║  fe1c3ead53abe427cc2d6d108eca53b90bca492b8fe9d6d7aaa9a7ee65722f65be79e82b1394b5287cf69b08acb1c9db8acaa9f2406bd4bf159ad4c76ee67688
║  15c02ae1b4abcf8a601c1a7a3b4eea95ea692b00322a773521e7feeed2bfb84280c6d7639726c7a67306379b3505473c35525e9ddc39677818ab0705d5e8a257
║  06f5d830ea776eb865dd544ff0048fe414a462385e6852afe696bbdc79cf590f33ca3fc3bc944556ffcea35276398fae33b6072485c4b240fafb6f8158d72aaf
║  9db23f0e8ce9fda134c2b81b7d7612e9d088c8df760f669ae69b461cfb2a342c7b708e7bdf865d1130f4bea8de5593be026ab4fe611743ef9442bd6cff22718c
║  c55134e801ff6c45e154f1fa2bee581ffe61806fb415f2362674f609dab95228cf32f0b42d7e8f1475a8400d536afe3085a1807f77f0ed9d9468889601c5c290
║  3ec68c04ce3eb47b72c378a2613273335dfdd03bd17b200862d5f5bf143bd0a318a81bf29e241dc53444dbb303011eba3e424a66714e443818aa00425c9cf578
║  c7f588caa7be22153997edb10ad20ffa7627026c9a1880f8dbbdb0e890bda768520fafc6a45cd37c7d9a4ee4b54e0d42790f68a24820123884903f664877879e
║  0cbb8e9593ea830768dd487505e1c5b01daee455b4ad28fcdc2a4578631e1c2b45710f93287d1bb25812a2ada1e145906f5923973bcce473f761de89ffb2477e
║  226f3a0859259106abe0491e26bc939bf6aa84ad1dfc80b87092ced5df22673320069bb6ca2faec0744b16dde0bcab5a0b5bab06b619ff42bd6e2a2a94e372c8
║  8d1326a0ddeb93e7671d7e4ced5cdaa1df84afa69dd6143378cf07777eff20949c344d349829ae9c156c71bc9defb71b743dbc0817e79e0dcf6d45025903b71c
║  072f626684b6d4fd091a9fc1d7ff204b65a7d1df08220d484b555660629fde0042829ac9cdced82553546169859dc9e5040558acf4fa00000000000000000000
║  0000000000000000000000080e14161f273036
╚═══ 1 ═══╝
*)
