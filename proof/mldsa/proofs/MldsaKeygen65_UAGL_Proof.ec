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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f085425c76e12dcc269e7caa6a1a40d6c3d9f98cf4ffbbd02d946774eb3bf97bcea0413b76e02e30ce00f25a82de0ffe73ebe8311e403591fe11b80970c7da06
║
║  a42ecc7d31124e5286c2aaf315e0287210409036e1f18d4be4bc68a53233d488aa8b78277b9620509b09d71e223bc02dbea0c42fcc7092c2f4b5e8304d8250d0
║  6bde7a2c81510f3d6ae92382a4c12b419d6f637814b4ebced42c309b852cdf6c8f7f63bead87b44f81d5231f51867505e58ddfa6570b5afb6b9405e309ea93a0
║  d2487c5d06589fb25908782c4f1747415959ee6dd07fdfaa0b43a48654791307fcd3c505001da858d202edfd133c0abf531b2a92429139e43c271894f82ba765
║  7484eca3d8a80953cfacf41798eb092fcba3ca51258093f1b82b416761bf063adfc759c8fa6c74d04bd542ebc5e9310b032d1695827a860c78d52f9781cff249
║  17d70e7aef8998620477be037857c27723a52bc28175f37bc315faee76df725f6acb28a138c29fab4799f81eed8bef71469370b88461a943fd5baeb742137968
║  7a64a682c3a09e345417c8fce01ad4cf273d7e5a34258a8f615803ec51a2bed170103f8593ae6b0dcdd93a865845840ec4571e1ca3091841a6c0a1846e413c6f
║  1f986bedb5ab9a25ec48c7259d557cf37dd12e7b5aa56d4e4526f6b35217d1f1d7df8ef7320cd39199a25c3cf2e8818fa55c7a5f27308610c51090a901fb2913
║  9cf6b9eb8206fae8083c686e0b3a7c2665aadb7caecd6a8f016a9a0849fa451e901da14d92d8f054019b6df2665cbef8e2bf4d88d89b62f5ba1bcf64f11d2c15
║  f7578fa8de7f2363dcea03b775f1bdc3976d4d622531fd855ba4569b29a6175716547539f8eaf91045cc516da729d190bd0f8a151d0711f80487023c82401411
║  dd6f331e11ad4b5115260ea6c8fd5fa532754b5b4573f30c6bb1b09c017a1bdbb18564d6215e8583861c72354e896cc509f9b18ca75d1a1e52559146e0dadf06
║  9475b3a7c18feea43f9e45ef9ce2a23e73c05c8a2a21e38640f532f1878ebafec91182619143bad75fe3ec00929d7785051f0a3c2c1d8fbc8ba8962a012c8fd6
║  713c53854ba298a476969ec3e619ad6c7741c2160d515ee5a68213bfa07dc22f1a89a72ef3a6d0def41ed54a170f23b7df3579c761a58feb2f4a4c26f087bf5d
║  73a393d0bb8227e764b69fcbdd5f0dddf72755b475601894194d839d1a26096fec4c4296dd897998d85e6ee576e6ac90b2f8b0724343144de37586ff71b2b5d4
║  bec55c1e696032efd86e724f3bb3ea9af7cbb15f1a7d7a82e758fb70a83fb59f50b1501766ec51ef44b0bd93f2fe4cb14971803744706386e74a33ceab96c406
║  0196166a4602e8de9bef67084a87189d51776738d95e450d9ce36fcbf003c444384a9e41ed0c30ec413e19936c62ae2f7c385678578330c24d7db0db0ef72e81
║  7328f29909355e3e536638d3b789622f9a1f99b31390324a42d8471920abbc817b88dc62b3355e463be3fc07e5c02e7b02620e597170994cd54315243e0b267b
║  4a71414ce8639bb5b97083297241cd5d624fb147f6346939ccf1afb2e716e3dabcf5bf743ed908aba1090be8f2e2aaa17671c53607163b7aec1a73e4ec86e473
║  39641bd21ca668957c02b01970753abeeb9f456f726ffb1ff0c7d17c493e16f1de33104f210ea63d20dac363cf9e6c2f9017941edc49f69d75b38bb1128c46ab
║  7f72e96240041e25040df62f98f0d399f259948d42d89c9707a967b4306e562a5cfa09a3ff2f85108b43f1596d3665ee21824c29be84eed66f2d514e24b3d53c
║  bb9e3dcdf7f03596937b930a67ff49d23b34bd96a310c806a53f3d12149fc65ca4abbcb41c3b559b65d10c6a481b05ec300ee9265e33c53d05a65777628bc012
║  d95d179450b0263ff49507db064a62ae3a565ac228d086ed290aa1e001462667a6891173f8dcb6169813ef10869ca29e59354cbf3200b2173e76caee1483bc47
║  bf3ecaa02595919f7868b862062472c58db01fb86e874572c906ca574b00b10628132f4d811621206b660816db552dc2714d3fc53f5bb81c5e4cc24e51745533
║  8502dadf17969dc25f7edebdee4321c8480ad8c561b2015cb0162619f3eba7b0b3824a7eae384f07dcb5e93a06a519b58376b4449094b57cee491700adbd5c01
║  6bc8dd961e3aeaf3a149c96ff77200cb0d27565a49d2ef05fbf472feb994fb3c4d7d0a790385d85089b6e3c8f6b6e765ade1ab54e5814dac4e56e6a86d943597
║  442e9df72d2fc3ca1c5a5df7fb24008d5bbb5a1f31d657d190891d70b867696b063cca29334e9bc871841e162f597077a67bd6e4020fa7d7f984fd4e67b372ab
║  5c14a328689dc260df860ffdb985c7fc948d88c84afbb0dcb7bfc3038cef59290e4f364d2334e90148053d05914daf293fbd8f80b897f08a41843adb19141121
║  e408d41c7ed18dc53b7a4d02f8de76036b9d2bd7210c24a488c92566c1ac8ee95ace4d89ca1968b92c739831bc74af1f872bfb2b4c22101e9cd2a792f52fb95b
║  e6c417f054b1abee0ad74bba3f0c0d09236a55033db4fd74e14a2f9b98642187be24379bc904779c8340d983dd88d1cc61e90ba10a05c03067baef12d111f47a
║  d3a7f25c54acf6c6e3c893bcd1e252f3ba9342b7d2609313db3499db184f64aea89bbdf23a601d53f12644b89b3a3121a931852c23ef164f8f346242e7b85f7f
║  45f68b10246d5bccefa7926f57b1b043e9b5e91b1d3a934c6d1b5ac3538469ad729fd082efa454b8451d47585baaaae3ce7d4ec4dc345fe18f62c3963a09c9ad
║  167c231c4520d101d080a5fb5b6620b5f043e7554d4ead720f425bc8dce61e3519c4302334dc7f0a0419d673ee385329c83d6eabc9cac01333c36b6c1c1f1e65
║  83360a8e91907fff6aa0b8c4537a55e5b8dee5c1bcb64287e2196da9d57b44ee2f08b3606efbb0b4b6f6b7b30679553858a944ffe456f82822b0819db3bac33f
║  4602b25667f5dcc30bd03b09aa7cde7f53b58c875646a26bd7da32141bf1fce6ef71a4f05c7917e49345022de4f52b1c0af21d1b39c33973d687266878c9e09c
║  50ef165776a5d3ac2b6af6f0c2983d10bc3f6981ec459175db14525d88eaa208dc915b9b7a7b2e1d5fc7a9444de4f9a5cad6994c987b753556134f79a20caadf
║  923260f0018804176035529b6de57ad665308d06ab11edce082d9c4216938ee5ecdb60666240b295b7cfe61719925e2514b939dccd671cd45371aa8aff444789
║  88e7b97728c4c8dbb6f472e0c415427a68e7d25fc128862581b90bba397f0b9ad504726bf9734ff531fd75ca12680fc1a1b539d41d84003e08abf776fb6b33e2
║  97a00adf6ad70f5b0681864335b4fb72f1de28343b1835a2d28232fd6a91f585d8e651043dd167474b53875471b2f4c150b8d79ac528f3a99674863eab25e26a
║  b6caa3aa8c75f574783604d965a7f976aeef5292b43a6d1b9f1b172ed6ee59704eeb585fe58bdaacc5b3502aa9e2af84755bfaada2cffe8dd08e6291f11b7773
║  4ff89b01caf6279a7dc8032f414b35546d8c0bb5afaefa21f18366ee4fb12b60ecca99f59e11ebb4ad58b588101813ac41eed759c285e172552aa4e9f183802e
║  3432a35201f9be2f40e9e4b998f1eebc16b7f5c85ab7c9c38ae4ab79841c28d9f8cb59ee0a619c84669a7042673e93b01844df67807a2f3786c1f6fb950332af
║  53e96a2e8e5b627ed6f9ff40bd5010e8745571fc8be03611691791e3bb5c11da08a5285ac22b4a5f6e8ac2ee4d28292c2111f85640c1cab87043a731a3883dd5
║  1723481b3c64e0ea9737785c2a0b0a16f026aebc517dd6fde05aad2c272ce0a8800020fb0414f5720c17462a40de86b4871a1c556b3a8fefed63841077d25b9f
║  eeeb31da8f6b2ae47c12520ee7272dfe7cf166c9d3a6776f556e03acb2fb8ee6e171cc20185a4292a114811c7db553f494de0968b9a7b8196d44d0cb65740f18
║  2a2e6ddc9812263356f5194a4deffd443649140b86bd5933641f32a0fcd1994c405e6c3be44ce900f474c009d33038c1532f03b7d001d8487d1d13299ed3df73
║  36da2d7c109c5984fa33dcfab028eaf9300d7d5c258ab56ac3c7dc8cab68fa5f4008ca97521093daa4b3e07e7abbe7c8b3b194ef40a6d6b0f2a8a79c5215830c
║  9368a4d5a583ba8c6997f9e60bf37b9866be4ada1ffe1ef2914997b3e921a7e3be6c6b3b5fe283ace44bb3bec538d4f6b4760713a62da6ca45b262dbdf860fdd
║  f1c0e8dbde7026a9a361d481b2dc098b47ca29d55ae9ca266c6d77a0c3c375560e09d9c5a50d753c3ef62665cbc1e37fb785eba6dcf3834e2a9091974dfec991
║  b80d8863e9e4b43a83cb38ce55ad13410c377559dd729f7de9b4fe14d98ad5fc02f8c1f1d1a7bfbf7712c47324a1e0b3dda2e2d77573d90a87a7fd469f721e97
║  90c3eda2758b1d376db7e4b3ce8ceb5996ad285c67edef665936fb43f44c4ec21106e00fff07f893b58de51bb612ee976de94ff5a9ea9aed598a719f6e997e45
║  d2d10c1547c34f83fc53dd73b967178902a89d809b89d66c5febc1bcaff9e160a18547d6aa1bc52d68fb9a4053bfe9d48dc0a6e74845a20308968e8d4aa9859b
║  1b93511b3df3e7bcde2d5e3d6f3e733396100c13c7c3e1315b3772eee36008128799e22b05904c8c0e12a03ce22465dbb347079aeeddc86a044b25acf2bfe3fb
║  d04c474b1113a104f498c5c397b67e1983f1796d19d41e1e4c21e341130cdc7593cbb0a2b18db4276218f5f4e078512818fde0905aa71920b502c08ea73e0c7d
║  fc75ffc1961a590d934e04d1fa2ad2ba97b80fed1fbdd31f46abfe906dac808e823c4dd88fcf1895c0982459b4281d0431fd8728dcd33b383f944d2c355580fb
║  9d24a7203b923f0e74368f69e2370d80ebf4e38fa2e3b89ca6288c12789cc085a86992c1a4bc6a7435a4a58d8e92f932d9b2210f52466512b31ccc6e6dee8c39
║  a62e1b15fbc5da61140585bb8a53feb73b703a6c4be4c37104fd14aaa38bfaef67152ebbfb7f9671d021bcc5c09b56713d206e9b1d12b3d8b80bb6dfcc8ff10c
║  368b03693bd1054c30e05222b394a9785cbff1034f7e9d5d0b092d6d719dfcba2ca147f52f14c1875c190c350d35af6293c0a74bc4a2765dd87934ced62cf2c1
║  1a459f4065acfded36de2907d2fe50336b86ba4ceee180e629723919e7d3f0d5bddd957d7547a7fa4a53b363968e655c782c754572e176be3e1653e9fcaf772c
║  b185a887cec06cd9f2c0033088a453701ecf630cfa6341163bdc774e677b6181750b663d5c403f24efde609b41448a22ebc886e836d960d6fb9fb2c5f697852e
║  8cc05683c4f6c91885dde3dd05d2c5fffe0d9776c65e9ef13cc6483101e76826e849bb9bbce75cc386ad126ef52f2037f304a297ec021d1b4004369cddd18b79
║  af0231b179401fdf78b80cf1f67562f82ffd3b7fadcd570cfdfdb2e65d7e23831a71d303089a86edc639c4911b835097ffd949034eba11da1a71f5b6a2262f30
║  d43ebd5efefae8c783336a0c735edb2c6157a58eb74156d9feabd5d6feeb540fe1512e5abeab34a370beadc50d4a64cc274b06c81166f3fc23df563c862083d8
║  93f642afdc02b7aa59840ee0d706bcf54da08d2cd370661a246b9044aa17c105645e3747112d93e37f87ddc2b30e38e37bc72dbdf61c74df4afb8ff4cff10fb4
║  8852ae3ca9b5068e1a6d1e3163c0434503385450248cabbce6e1b28db72c800eb21616093292c1a4b89de99a6560f331d2085739657dddc9298b4bc400abaeb1
║  32144f9829604593899e6ea3b0a9d0649e30cb72537e26b03a56c8d82009e454036072ecc5bdcaba8ff1e9c24e2dee7af9e95889db03dbe34ed7b82edd7d8e2b
║  7c31752b75ca534b30c9d9f9d8be368561601f544d4dbb3eb70a50eb1651083c17972de0bfdcc1ef2e8d21893d9dfa7146a8b8630760f1c724f3a3517490b6a9
║  e4df6a77a6d406c9931b65eecc4b2a11e27a8fffbde119e7ef69aed290569807f35b130c3f570e9c69e13c1e3612bf71f934506511fd26748f28a77bb060bed3
║  1556a21c4e766c34e1e30daaba30a2fd7d46759a32733f9c9d8ec73a593d2bc7951fd9de63deaa152fe87835a09014249e249837176c4e6ecc4be5d8713f274b
║  56568b3bee751f5d29e8857a8bd635dfc27b8278daa8472cd02094c1790a57e89cebb7033f5f5825993299abefddc94479d3055df37d52b61228f70fbad4a380
║  ed12d3204c678bbc8f3c489dbf6cf73a88e4bb00111876787bd1b2ed872ae03c1e8217b680c4b7c6148f11a4cc0c19717cb67e5ddece88a23394c179a9d07df6
║  54a3e775b4d5407d2863afa7b68129d2e6947914b16acf5720af486b4864fb02fcc6234eaa6c0071e0ea1ed07436898e45649c2229b3888b57a36f9574ee1929
║  cd8b8b406811e9dd8fc1b1bdca1c9f5119d130738e02610c68bc92bccc95361a247fedaa54c1be2adbeaa631f6ed4dd986a9fc4941c37985b8ec4419795ab9c9
║  42b3bfc0d714448f9cc2e5f0f2081a4f6592b0d32e3ee2e3f4fe102143818f9ea2a7c0cbeced24496770737b84a2d0d3dae6ea2d686a99b5b6f50f1e4066757a
║  c5cde30000000000000000050d141a26333a43
╚═══ 1 ═══╝
*)
