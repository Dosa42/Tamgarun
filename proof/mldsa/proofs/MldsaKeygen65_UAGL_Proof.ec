(*
UAGL ─ MldsaKeygen65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeygen65_UAGL_Proof.ec ◇
║  kapsam ─ 40871 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  779c1f07fa55653fc6ffe0c5901032537d89b76f81bcfcb05fc1363a4cfceb66bff21121b90a7375f6548452b8fbc0d0fd18f6809af432a7d739b6db82f55e0f
║
║  f27ad3e7027e212c2a67679850a23ed68dc52f0c6037db165bbdf0f60276d697fb954f068c1a60857f4d9b4e70c8f48e6a046c8f4b8d965767c44d4a50efd08e
║  d6e61acca4afd0e37e64925d13d856abf080a398675479ddd159612af6846fd3d995ff72cb212e8420a30de390b6e961503c4eceba64c2f26dfeb6f7c794781f
║  dae31ef589977276f2fdb8b94578d122503662c686c9aa795342569eb6d407a86dd1c71c8e818f2abb49568b12fffaff6818e504c68eabb7cd62375a40297f89
║  56934243cbcf35de692bc2cb3a9cf37e12a63ed4401a6a31dfba5a3611ad6eae90eb5c2117b1cbb724c9f4f2b5f220708327728887ffa03bbf3fdfe36cdbbcdf
║  380a58140dfa7cec42f05cb87be85cac1b57aa2c66171a85543f36b6fbd48c63aae4f1d1da5a4d8765030a75325af1a5b695b3b3b87c80415494ed9ae81a14d4
║  2b13d285859c74670a8571eb9ddc89bb09cbaa2b45270ba2115b48c007f90321efd945c1bab14aaaa42c666fdc3cb6e98cdc5c8a1d7b14e0a281c82eb78e3d1f
║  4814a4744bff7ccccbf2faaf1965cef49416d134c6635ba69919ecf9db0e80971b4b92606a38a94ec8b918cd8e3bee8988f74e595dd035873a69bf4723e9bfda
║  05cb84dc72ec9d5dfb16c2ab4c486c9165f921d8be9f5df1bd5a12fad8062c5c14d33242e515c0c5afd8c0158495d494578198e762451864f66dcff085041af1
║  a6dad304b3954bbe01b6bb2e3132c423984c1db5a4f41446db98f918c1010087129468ca3a3e2bd50734cabe3fcf1ebb10e7d8300eec47fe5d966692032db276
║  4eed336287b76123e61a16678fbf0bf11b956616f793502d4c9de742be9abdec119cc8410e5e1ab463f7229673627a58bd4fd9749c6451da5f2cf2e3198c0db4
║  43d580fcd9203f7c2ca3e08519d24d0894aa652e4a1dd8cee2dc67419e01d44ce5ab76ffc62ec05b44167e5c51f2276228f97161b3312a8327b8ecc2a1ca4a23
║  89aba4c3dbc37733c6aa9dd4e5b560580193cd8dee36f1b5dd91d7aa4af132862c64a0fe7249140a206857c9680e0370fdc969d9173c7d53c137cac9336fdd7b
║  cd897c2863c76fea575441db728c901443d48df0893a6e96f6f4fed2710f61780bafbd7f9789154d7a8ade9dfa48658e8b51ebadcf9d08533beba77e0efac16f
║  6b59cc3e8573dd3876cdfb2a215ecafb9670db6afbd327e74c18f308167f81fab968f5b30d1dfbd1cbfb190ff543691dfde7d98b551eab808bc70329f0e05d50
║  96498b7fb93f17a00206a5f2fe18ff7a691115eed0e50689b1acff7e5442f7820e421544fff6238c9296f9f303432be298050fc97a9a657332554d0b3e82329d
║  8767d1143fcc3ad80d0631f12c1f903f598bbc008b57e001551ef15b388439e9827a83cb8a284b9fa27f9fdfae5b80678b2f5d5c42853fc23cf65b7e0701ae0b
║  6fe8a373f7fa94a80e711ac21c3b68ade288dde8467071a1644816f055e7f0132e77c663e8f5e2eb16f369f88025a18ad1835045d2f117e10e8129b85bd8a4bd
║  c3bf233dca2a4d2d25f8c1c7ec7766ec4f998ad99373b1b3c1bcf367aa366ce9ed432dfbebfb45e5c351f09a5d623b8e1a3030cd941d67b1a91d77d3caafb38a
║  1c67ffb3fdc8a62991deb441a67eaca6edc024ef840e7b48e0124d1a6d4aaeb79fb70b93dd57369ba36d158bbe29194821848b821d7c0d471fbea1564cbfb5b7
║  8b49742ace0949eaf37bbe6de9e02b0a4bdb9ec0e2ffb1a3ec02065d5a52473f834667b0cc668fd583b395320dcac5025bacbcc3cd4f7441023972bcd8aa5daf
║  35b7d2cb620cffc005fccf2e7cdfc4ad59e6c674bc2cea46ac39d821d431db64eb659f90eba5a203e1115608dceb7b6bd0ba1b48648a9ab4b3c33e87244e8f7c
║  e1227972fcfd33e55bb957f0bf7d23d44ab340b2a22c4643c592a84ca7419890a300e876f6d13d71372104087068e1d56630192b40caa65236d151d91fd9522e
║  68d53e0716f918069ebf1b2786e3d854512fb5bc03591c74a8ec816530bcea4b18500df69f7534356c99c8c4dceecab04c94e44635affcad8d4e9d4bbe0420ce
║  c51c20dbbc9b845f771712a8fe7af2018f25f9dd84ba1e8b8520f49c9ff6a5cd4fdefbace00016178313c70267b434d20f857b21ed5436927505971824431e83
║  c64372d39c722664b909db4e9b3b3a1a02cde56c42c84b58e0412647c808c5937299c776ff89d8a91e465ca6c921319620555e4f460c3238386388bfb7fad2b3
║  39432ca4d3394f1ff4f9b86ee5042b7788ace90dcfb8e131430960c20c1fe5ee83798ac195fabb958b4ab9484f3454b5b8c140cdba80816a94ac9b1062122462
║  8f65e275514f56a46e5d6797b7899754e7cfd52565abc3555ea71f458c57168a57a18542030ada41d784b4e588646ff8432e40837efc044fbceefb292087b7a4
║  0fafe6b4fe66204bc386f63d5b0806cd192c25d4a10edf41024f765b5cbb4ca0f2857395acb5e8436f05b4ac8789182152a1757ac822c98b052b387a81aab49f
║  edaf6e39e36b3a58e050dab74106ce59ccefb830b28dee5fc5ba100af83bc155ef62cde6614ad1c0ca3b64fe5f57897e90929713838b61606dfa19f785891bab
║  bc80c1093a07781713bdc988bf6c968df26a3180e2631ed928383f75450704e207cb61db2fdb521650300625b55d4cbc7593239345a6ad0a568b4a41611ed876
║  1d23fdd71605f4cff8b5629ea676a22b546c62393f759d44f0ba0fb33e47f6857ac0a7961d3deadf6fc9ea989df8f3bd920e08d828513704524ff51d1b100a5b
║  d8d3c9a545d123e6c6ceb9402bdaba03635d16601a6991bedca98790717ba78dfb6ed59e13c86e6c3b89130c9b53a28db94ea96b4d20c7fcc17503897ce324b2
║  939581e981094c85dd81b530836f82bf9c012a9784fbf612c320ed0ca688ce88790090e5821060f78ad0238e0ec6365aa761cc29df49f66e316a74acce90a4eb
║  c56dd192fec740e3b70f966165beaad15db0d49faa06a95f34e03d4d86ce3aa6ba0b65a6931080f1f9485903f84b71071fc3b86a788894a43dff757fdaded6d3
║  32be3617dfea5fc245dbc9e499464e7aef6799a99634fc41e4871465cdbd1500c87bf714955664e86728e1469d88787034220bee322d260cbe52003856e5c477
║  777ee858cc665fffb423e0de3008b6afd0353ccd59ddf07bfca3ac4b381fd4e8f17dd787684a83688d0ab5d4ef5a19a9ccbcf4669c4672b1e37958b8bca646d6
║  cb0e8f892ab8aba6375cb2f1dca52d1e4a22e1d13675db87ec3d9240a27ae5912b15c21272cd0c5371f79783a00a14635766ee979ce77a0aefd4b76fbfdab3f7
║  dc6b4b90b3c482adb91031f84fa10b09113d4f8ac7bb3a296deeb5b6f56934d48137056d74895f48250ff3af7a44de0fa85b22447990c289a07aba5e70ca40db
║  4ce3827b1677aaa268114887403f7c95b8c354d47ffb3d31f469f0d928c44825ea269f2179cd832d5df1b34a5bd8ecbd7348e2043d5c792b61a96e2b2bd42b91
║  c339c0473d2ec72db362938f7ca0e7d2f5bccc8e2706f155d288307f329aee8fdbeb451e5347635de0765ce00f499310719429ff86e40dc5f25e65a573d3f645
║  5739f2a376811c9eeb4c27730424584fba95f98be9b6b22a481bca8f6ce3a1767c6fc2e91360c99e06d829634c48baf0323a97b39fe5ace3bf61728b53dad21e
║  3d703f4d1000aeba89bf790fa9e9beef53c590a7c313eda5678229df462caf45fd1281cd8979820a7b2e128ab5ca1f6d726de93ef7f68ba8cf0c65256d3abb1c
║  b9a00953de1b907f1800371b723a7e404fb2a3566240baffdb10c74c6cf13bd87d82fc0748f72d288bb6b248a4d7b1b38fa7f8cb2c87c2e91d7104d9d38284c5
║  d8b501fef8bf1e6e5b1b22a8e6d3700a5dd208ca261030cb6a82b226e04472504bc6b7eed3ae09f18452679e8ed132dc3e0e2133eed9b29ca8ce77211f9b3b92
║  8b2e5979feae3c9e895d44e5e44ebafb2a01b37f118329cc7db52ef95797f1586a1d53b96bb116e7e0f0c7d03b6b2fb8d2f9ec39921bf000a97f09cd6a41ee83
║  f3fd2ae5c400efaefb92b0bcc89177f28fad221f4d805eba906225d4b3513cddd2596ce1ad26ad6ff004ef0f6d8023d10551dc5a403b350d6374af9ea8bfa763
║  3d9d55a02e363c50ff3567cd1c086a3841a7996ee2a9c067ecd4dff9f39d6149efb53ac8a3fd6ca7cc354d2b62a0d88c50c14a9bf71b035aaf77d7a3b1c5cc08
║  e64de5712d158965b234da8f5a30cb71d164f59a4da7bf7e2e15b8bde544019db7d403148bfe4356c3d7ad8c8702408466dec08cc527ff63a6df2a3a6461c8e4
║  6e37dc29704fd4de2a39c42208abd0b35244af510fa7230eaed8034befbe0e323af8d613d17ae1f6035ffce106bc9a5bec71b78f9ecd61a6a7bc9a9ac245b8a7
║  e81378e8105c31ee13eba7f3387af5d579de0b2989cf6f5dd33e2fdbb94635c8810aefd8b78f8a498fe0c4e10da6fa6e9fc9ffb5c6cf85b81c23678d8af30a8f
║  0cbb6c1249ebc399223561279944500885c634a090fadf1d352233d824173630d3e8bc8aa457f51b94cae65f36395c982319064a7dacaf24c8bb2a6e6aaffb14
║  b1f5b298043141c2349f032a54558107ec5dafe80a6a772ed81f76c629848e23bce386ed2164c08f39904ac48d8d37a97b0620d5434d3f5d94a6c448d738ce52
║  bc7d30a1de34bace9b326767f3c717cbcde29e9f190403b7ebff9133d7014384f79a29d350af64d66fdbf59f56d6b440c1d50b665a46d65c6124a9a6f4785e29
║  c04d15bb8598d8b7e576cd28daf3e1bf1cb791003b41a2a9efbc961f4f19c3e91294a6114aff34873133f6abd32a54a794264e383e0a945a90250d7426d4eecc
║  5bf93e3eda4b466a5ea816aee5ea377bff906acd958adf50048e5026c5212978c273b71e52039ead6f347eb46095b5a791dc9bd197eda8a2b55e44c1fe6058e2
║  ef1a1bd9a88d797eeea86437edaa1cefd3bf01d0e1699334fecf616cc23aad8c4698dced672947a0b71ee7d233a241c9e9cbc50da9e247a6232171066bad3a9b
║  229a403d089b7df7096b4f958ad59cbedffa2aa51f940cbca75e04affd9e193f32b2e7c023cb772e2d46849eb5e73d80e3b0ff492e640519f3efe015de4bde94
║  a9e4ea0935b12c25bdba70287928d58b2f172404ed6a8189ee04faca891c4f6af0c1b7118833364ef72103c276af74bd504a00960f0c4f1cc8b1fbcfec69a85d
║  60079c484cb275cbbcfcfb86038cbba48d7fd1fbaf3e0d3676326db9c9a339e2aae59b0e8cdd86ceaa61072b5a81ca7e03c3710f6516fa5f30835005126db5fd
║  28c27ca5429c1a84ff4e6563847ee527254f3943d1ebddced769d5a9aec80b2b844f24df83b33e1c99f4d12c37b5b799da61a3e4c886e455c078f5cf205820d9
║  157ba987c108b43d7c26b24afc88cf67f1a823601cb4b39cefdc9abfba12d91cae66d8daf321cd5cc1f09d3ed60441862d644585c850467b0e1f353a43d442e2
║  dba409a06372a76358d1c287a69238f9ce27363b09edeacbd37560e140307010fb6793e5947d5230cf6d7d2c8bdb079450d3c35b4b59c1a9c357776f57519fec
║  130c14b01c9a6ed3aa51f9064e381fb71a14fc4da4f1bf5b81d3a43e0a37dd8d51161e943d52a7b2dcbf1f2fdecb3676dd2f62520805093f4adc9fd9d95a7c3e
║  dc302cb941290dd193852b6d3ecc2cd75adb832cc5d790065e98405063deceae611459f0bb5c58b65d54fdb7e85e8a637406140daaf20daa08f565e2168c7d30
║  5c322a526cf0ee9f8d7d50bfa77aab5ca8d61ba788c73dcc4dd6e6ac5ab023cdf059c0f4d7bf67c87418a5de3aa777e6271934a5c8138dce42dfda1a1892d68f
║  5e13c4d9adc12843002062de1aaf0ae3c4b00403200fb129c4c3aa5abbefcbc0beb914bca8309e9b737ef3da17e4798318e3c7973794a6756bdeb475cb6d6c01
║  15b41b18b589eb807ca476331ddf8c323371174fd99580b439710ec242ed46e4b11bcbd7d999fc1cb7184a1e428761dfad274f46ac6ff9936d4c3df5d13a6f86
║  2620cb713461872e4537bfaa33163e511ad31588203b94fc9e4a38a3646269f6dbfd1dbf83296230b08c90761d98295917d0031df9c2c5c716b17ade31290ccf
║  ea00764efcca255afaf4433ac49ac00ee5c1c3cc98be488359b873e8aa0767b775d8183c10434bec6d1377307f0763e2c70f3a36505babeb6ebf843876932a37
║  aa743e20fa7887ca2319806ba84ccd30651f2519ca94a24e18612ac1fde10b29f073ae3f4bdb9fa9c31e5967e2feae43259d2ea05886ac485fb2f20580a1a6fc
║  4ffbadcd05972ba2d41cb1feb50a10647fa8d7a4db8d95c0d0542689f6854a5d1afc52ff97ba7e92677d6ebdb815bd3ff50b1b970754d3e58751954d69d78510
║  1a1d507794a2a3bcdcf2036d98b3e0001e42a2e405202e3d557180818493a4b6e7f02040418ee6022d314e6b70738393ccd3e7e937446c77828598f700000000
║  00000000000000000000000a0f14222734373c
╚═══ 1 ═══╝
*)
