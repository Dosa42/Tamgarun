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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  745facb5dd03ef9260588f9f957f373fe3ddd291261c1b8eac468b868e60467aa447af28f76f26c8ab73700db35075e0a75cfba6290c46f6e8e877757012ca0a
║
║  f93a9693aaa78bbed4d96d4eee03cc2960c10ba25986d79a9cb953790a08897aad6a6a6c6575c68e066316c3b643d95699b9f2583c743a09ec88b457897cf95c
║  f197a41ff968d288fecd163ab3aa6353c4bd55d5dec927b8ab0bb74eed99afe3a9c5ba8740553ed1438cf908909298747dc93f4dd9c54d1ca9a1a50899aff199
║  4a480eced40dda0a79da292d3a0abfb1d8f98af6540f2e03c0c1514846202a69d26a964095053b42566001247b332258d062003310f6ebf9a7404a1be206ecab
║  0ec70eca681a3bbef7b9d868ec46223c6bd6093a76eb5ccd3be6828148bca03b25b6c49d865c2f5cc39f3bc3b69716f168c10e5b9c5182da9174ad68877b9bf0
║  0528ee09cbf49c3c429b5852e6dede1b52ece11688c62cdb2a2c035a7b47af187ab2019b5e143e61c867997fbd0b80554c6102bdb9ca5db44dbdd57bec0c4849
║  5d71e57bc3bb2d2445cc3332458d73e822538e4b64d01a623e34d4600f2a3c3f3be3a6612f3447012eb98ad049e0feebe1fd29a0c8b1ff992ddcabc234456076
║  27d41eb61b13eb8e8d98bea0f451d61ee67054e39288aabe2fc741a701d4c566394b84d1c27fe6a33b0735341efffbeaa4ac8b83e60e811491ca84c1b0dfbb9c
║  0d25e41aa066c1fabde43c53afa0a7a79321207128c35b3e4b27650cb097c1056bd754848e6ca08519ebfaff058adb641e82993fb7d74d5c2a0a70b5eafb8b8c
║  0daa38bcffb355ea1f0cc4a0254c76ac07ac256ee98527c7b9bf3f719de360ff283c2459e8df90d8687d921a1efea8233d237d35f209f775c621ecd40a87dd0c
║  50cdab65ec7b728ac3fdff8c835e16a86ddda94233273b7b403094b214da1d6255a30cbd419bde9c9ecb7392b76ff7e91ef6eb72b7ec7c9eb9baf0e3d2210474
║  3191f9fc57231ad96d14afa2505a2a2449c11e38ac4c124b6cca012fb9bac646e8762f5436976d5aac9f248dfe28843b8dbb8e292b7ea4bd241ed597f36e5262
║  271ab35a1794efbb470e9ad2c82e3e15429e577a00daaa2d6d78a8621d966204efe9e5bb3d5b30848bf17de7ac381f5a98d8d52723e6da80ff1c54416e42fb90
║  78b9d907ce9ac5075cff2d21171b92a04d5e886d1c1b875807296a18f3733a70893223d46095b6fc1ad50656ebf1b36044b90f59437e87dc601c9f495b422890
║  a467e6e8dfa9dbf527a5fb492dc5fc1efc3d4ea8780f5753de2c301f69c2c9a32e88a886b69400a431209c580e77dfae7a98c3e45a749360e313b293615e1994
║  92fdad4313de0ba26faafd07e17b965a5dc342fc75f2dbfb8fd15b7ad53e59cd2e78b482e96ab615401a81264dfc6ba82fb50ddef9df5dfed700678907eb83e8
║  e479775d9644580682236fe10489f0aa480825d6059a33c466531575f2960645d64754c2f88851140f05391150f940ecbc42c721b6883124d835d18a9bc8362b
║  e665f6335b79649866275cbb9ac49657d8bd904f39098d744a9beb215667d0264235ca523262656f4378b8d3d28f041e9a034a610dc75145cfb33de9b17cd2c5
║  9f84a06470a7cf07642b709453dbc01f8870260eb1d65c324f83d474052f7a1448f841ca87cbede84936e3bde6e527f1e4e92f7e9b27a3525196c4e237f7ab05
║  57c8cbd72503542f9e784b51213dd69734b389f9441a062b1fe259914f5fa52f7a39b7fc9ce61b9bd8bed40a2e267470aaf85e9543d46be51a26f5b6da39e406
║  b118a88e4bb5ef2cb6630d01020c907013066efeb5b2ace9aa5455cf6c385607ca62047f7cd26c73d4306c33d6d5aabaa236f014feab4c11d1cd160d993546a3
║  030af832d0d1a4e06001c43adff64a76f09b3b9f8fa0b1b38b36207e57acdd2c714c4801149b76925df0213edce7725736f9e6d310880906632d9ef64de17cc8
║  385dec7b98bfb3b4ea5898d8d9aa2db72aee482269ccf5ef06696434c2fc058ec4d0e44e708f56ff1144ad3f9dd7fccfc6d1faf3613032bb4e153f6b164a5f28
║  f4e16d46426bede2943f955c3133d4f33e64237c093567b5f2a018bf976f5a1699232966fc8edc4460fa956c51ccbaf915cd54112477f393388c8211af05e997
║  2d5008d8d230dc5c80d4b08447518e584228a8fbe11ee85c499dfc489326f646d847aff86a1e65dfafb96fab2834f144789399e9db67c16f969ae5fa727872b5
║  59d761846956b302f018b098e78e7378a2e873c67e930d382296b62bd5a4d6ef44eb47eacf575457ddf5f75d2b9ab41dd6d1db87e582271ebe378a82742415c8
║  bdeea724069d9e70a228a0dafb8298ebe676d9761ba541fd4cc75759118ab436762e324f4a983e26f8daacd62f21f78e5d6b20b07d9370ea73c7a130e41ad43f
║  87dc58686f50807870d5545150e1cdbfa9d91c078e21c120dee5cd4a5a76c270709d3916c0fe10dcaf0cc624e33346c069354e4027eb7d24ebc078dadb54489b
║  cbded33cde642663632e8ed43159ad24ce9b171509d2ed4da3b909c8f2dad48dc35a49cd495d31e7f247032628cfcaa0acb92da202496895cb8dfcfb44954351
║  a17bf752248a35c4f5cd9260e18eb488c8e4acdd9e4655b4ab5c51f37cfc4dda688eb2193b2515feec22ab4b188d2dfbf5cc8a12f5b5534f1d6b9132728dc2ee
║  d86132589c78e0aa9fe4158bc06fe218174b122b103a3d8a14fb30a93adef29f85a0ead98d38b9c67d2b87c0e9e607cbbdbcb14d83ae523d655c65bcf31a2a93
║  9403d27263fe948bed2df5a4f659e28283bbd2d512bf336df34a672a9c8d640e886b25300671cb87a81db80e9c86e2927618eaa792db753172bb53017175e16b
║  814bcc72e937bbe99675f34425a5597021187d8c5977e529cbbcd95e656f049af95d0ea104ccf831b5e96928169ff0d0fa24e8b4ea4939b1b5340719a9e74787
║  23807666bf15f27a2b3ba8c7d4011037166e8fb9cedde1312d6f35d4f0483900f3438d939b07179927f7cf40f57721b853422c0b45a083ab8d242f2f8348f342
║  35f273bbf1b5e188d7844269d2e5c6b4673e62f7ef54b473b2199d098303ba9448df062a4fb2eb2994e23f0d839f6e313bfc1596ac3a8cac5b783147fdfd0d5b
║  71f411f0ed289cb974293003e01f668c5436cf13101f7b0fbf018cf2eae6497425f86014ecbfad6a3b152ae94df3a812ed97efe843215580121b899686eb6eed
║  a759966f35d87f3a45ace35ae66a2f60e812e1d11efd7125a1728f21b01764683c6fb13e2f7a42f9bc6e1e627521aaee7b3ce7e4fdec740da9c46c2933283433
║  98514cfdc645f93396c630d46d24fdf53e21bc1d3eb23435cfcafefedbedaa30bec704106ef9a6077d3048185884b48a3186faf96751e098b6d26d190f0887d8
║  07f581fcdb57c4caeb668afe343cd87b4c1171204d67043431d2e246704f7082e0b8f034f4eb8e55fe5db810f6cc76fed6578588dec5fd44a47e38c209bcb5f0
║  a7d1c2651694f32b50c24390c06dfff1c01149a2ca46aea5d48c90d6a4e06badb36e4c0a15ca9c3356ee46f362d36de33f48bd18a68cac9c906a5e5909f9ba21
║  7c7c6d8e4634e1b7182e5c0f17fc268fdf077ceceaf8b0c17d5bd8afe6d790605d228c2083845675ca7f4852e09fd2700fd090ca9c86a390c9cd2db37d99df5f
║  5bef48eb002461012ca589ac0e48fa731619a19ab13eabd8aca83a1da9fe3a10df331c54c5d172fbaf9306fc885634eb9d38137c22eee5f81f3e7c4e8fdbeada
║  5eec4a52361c8a5196974c752f1ca42199026a0cbe4d2354d11d8b41913332c0df16a4861f8d027b7e7a3726445aa6110d5cac0fbb704e4693dec9e866699b39
║  f65cc4cb3b41d002800357ea53a3ff53133b657f9faea4e36ae9720db12005c48f765b76fc5fcb4bb8171072654e0c3acfff8083289c5d729ab5f8d975abdaa0
║  d091c856a8c39803c43e91515eb4b6a8fd13b807482baab08594555f4701930b7293cb8d33e8cacc13c33ea33db13529726c3bca9b16f6ad383fe907c672787d
║  76a35f472838152df84146f9dd6772e77d34c93dddb26d502065dba7a6b5494497079d1de4733354d4e1900a9b9f2e75ba7c83a144bc46d34074d244dd087523
║  7f5f710e06410ada03686551a09147aeae1707ba09ffade868b1a2884b85360de6763d276da85a704eba10104692a46205fd6301b73e15c18e2830a8d5a10662
║  e1e53c0adaf76c7ff0d6d21d03f85956204a0c6ab19c1b3ab8fbf33f4e53a0b8133d5d231c4215cce8924c870fc4428ce4b5724e65b53f86c80f06ffc5d729c6
║  e463c464e0395de4bcb2fcd2adb54889831d249486f3dbcd7bf4ec6cbeade5848fbb3b8e6bcbfd43831f9deb37f05ea14a5591abfab7639c6a53433b9a4a851d
║  4a0fa3c3dd5bf9b9187ed215163f29bf599eee8d88388f1f31b5b2354b0b6478a82bca638642eaf05df03647bfe2980626e689a019956d053b07fdc0fd8448f4
║  992274944dfb3e051a36d6c6c056af84a58c5c4c1ac2809c801fbcd9667f78fc9b125c0fb928f1638da549b2ba77cce434fce56b27f17d2df2bc75f110b7c03b
║  59fb6342e679ceb7e0bf8712da6995d4079fdc48027e6a80fc146affe29d42800813e8f41ab3120244118f4df311ab85edab310acd3d9f09f6b0943ffac84a82
║  53f0454e29b8eb2b341fe1e36ed9964ac8644f5cfe4f30916bd6df395e3acbf0610cdcbbd09033004ca6f3e2a197bcc269ca7baf7c3a04ddbfcae982d7f39cd5
║  504ea67b2323eb924249fb91027cd20f2bc6d8690ee17fa2ac729a67ad42182f52b5a0197ee8ef206a341e89f694736c95e54064d7d313ddc9bdf8db80737b50
║  8847fa071073706c849556cbfcf480efba10e4cdc46209d0ee2186f3489bc74259c96d31099b89916206bc2112487eb21e7e87b940b4bdbfd2096d3b220fe6e0
║  429becf02c5b4eb0308bd7be9946e54dd386476782805a0ba04211fb517cf6608f6e587fae721e29e036766dc605806d6b94349e8652197e9bd5552cd54b60dd
║  e395a4b26ea137b4f131ef1af9540cc8fb28fa70bfa6a74cafad60a11e29074f863876ccf0c604dbe8db28a4eeda369df55c203c35a9e165da6ae62e59692ad3
║  714d4f994520cb235026de214ee0cb77f7b9406e02ba80843cede9fc0d4ffdfbbeeb6dca3d67fa0843f3613bc6d84d8349303f7400ebd2ef99e85502f2f6fcb8
║  9d40b88cf9a1caef2db4b838649cbd7439fb5cc68887c8c161ffee347512a78633f6011c9ffeba74f1af8e7bb1e0bfaafcd6b0b70296a874a97d84782c8a6eb1
║  f67d5a8cc93b71d21ff96b8fba54fcbd994deeddbc2d42201a1468defb6351942ee44e2266e7a2927d660e5b979594fb67b2d239dae15d6fb7f6468b7d5d8967
║  bfc2798cdb82f2f2dceab28a86cff0b9e3ff7739834cb57f06149da66962150d4fb888f04926752cf5e525ddb6e76314f6e4727a4cddf557bed618f67b410d9d
║  eb06a5cebff393d4e3250e5e204dc32fe315ec7bfd3eb80466b45ad52e652495ccb8f88eb16848d9f1234c5a6f6cf3edb7fc475ec394af533b78ae11fa7482c8
║  2e1663de187680f9a57f81b0326636ba0334b82887c99ec18c3d6ac897e81e6bcf81be023f6497c79b89a25e2dd3c46a1381577e89acd47c64ace0f8cad89567
║  e34a5436c402fd13859bb7ae5a998d7bee632fa69b7cc5c510a93a07760bdd2a6dfe31676a81ccef226055a384517e0d9d60cdc9829ac4122bd048d26fc71e28
║  6175429b3348da93961badb396375031aed56d3d849c5b2f003d591b61ee6ed2bebe9d2d33aad40ae6698e7d4f22f631453aba0fe86cf39236f275a6f7ab079d
║  c9cf807628daceed2cf4311748e03baa3d39b384aa14cda4b756d03e9a39dfd4f77e0bd4fc7e092d98329e72f64cfd5bd23fcdd59da073e1795d53c689ac6778
║  d0c6a95dea1c0ed1e5b953f1a505cb06005459b671c110af2b079d4c354f69fd561b622ece060189770191f0afe89b775371c681f8d55387219d1501800d6c8a
║  eafee553279b1f44459909a6ff9c17f4031c9dd82beb2a65b2999b6cface0d4169794f21ff131b4c41150fa1b828a71f9820b89b351cb506d80fb08aa22ffc03
║  c37944a5292440cdda8e56cb17daafa70d31a397df59399d7d1ad51b8a57e04f9500e0f04019b9981df04367d8dae57777f1bffa152778790ae43b39cdb83571
║  a4e6aba22728f417ed8c25b362130f022c571a6191a7d4ead9f2a7421bb819caa7caab699f2323d6783c186f57e3f0c625798f63a44bd2cf9ee3b1cc5c15db70
║  b720e4f7bc01f6064cd8111773ca02ca320822a1b56e72b56e5239404b52948d9ac51869557be376db02f95178927b9209b679ee59cb652ef16336e033b63c01
║  4276e6b5e36989dfa5d994f94e52258ec274fd0f7ccb9edc5f38a9e821538bf04fc1c6cc24339147fe61247ecca6bf8551b65f9bf55aeaacdfeca81623145a9a
║  6a0d3253637c9030343c5c63b0c7c8d6e6454b597d9fde233f4057679ed322383a4c646681031f2297cfd910132e4e6be0000000000000000000000000000000
║  0000000000000000000000010711171e252b31
╚═══ 1 ═══╝
*)
