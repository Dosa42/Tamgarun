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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  bf43e41ef31a056a2335beb231e8162c94fe7aef12e984e9ec183b0790637ccbf84314eefd52200e4a245279739af84112805ed2cbebdb31ca116ccfacee9f07
║
║  13c45ddc7fa644ce6f264809b3a3fb7635202237a904adbb33c349544d4b4a151e00e25dd2e764fbd8473ba8ca9ce371663417efb78011511f80c54decaf011b
║  dd3aa350960172f53b475c8cc1fc3b33cfe9f817209a024b1e883df01a87bbd15e7b9eb2b66f977946ee3e36f6d49a0781b2afb915c1925eddf3aa414d0ff400
║  aa970818fc54d8e9556e1f0f1a382a0e741b3b1bf02839f3213d95a486e57f36e38d70b0cc475d2f06306257f062221e20ac189ba25ecb345f5e01b7058eb366
║  696f2225542aab13051e3c3ca74788ab77d0afb7b478b275024bc4fad1d04104c93ea2a3b45493bf70c0f07a32dd78f2c7f873060a5d692f408310cbed615e23
║  21b519bc0695d0d6cd35821f576e0760e0429a4ffd6982cdd9bd8f91f9416bf82433a3868976f16d3e95d698d3c785007e9a3f5b93958c5f83d2e6f5edeb9443
║  97686d2939c294fc812cc45d2856b62246c5db620d11f6f29b1f283a9692f188d5ec722d83ebb67274d01974385417fed51de73913ffa41cfbe734401e75d31d
║  3a6a718974304bfe97c76ab3cb8c20b1291f2468d933ac3b41cc826662e946d75a36b94689bacd243405043267e2683152743bf45beb7a695102a0b2e9fdaacb
║  f5a08ce2c2d3b9c055e58b7dc26d7c97ef451d803c901657053f28ea8ad92d4c994812b6d01e4dc30cdf4489d9d9799510e1123c982a54112d5e0941e9f2522d
║  0596015b2e82bf3665e80cda170c4de9d002dd386c7383e9beb2e07fbcabd015d4647947c5fe55177fd67e58d490fdff76a03a3d7996bf73e6afe32b892a9ceb
║  9d3a0f9e867e853971e0e74d5d21bf09b8c0f3819f90480aeb3faf39d9ed5f0437903a1da25451295fd367287190ac3b64a282984158dd537aff00ea7e44ea8c
║  0d856885af4e79cacbd38738fbf7d61aa2c04b0769f5beec0e3af2e8ff039d1d0dda326b9296ce29e11fbe72a8aaa526c2e861455750db05ba4d72fc8747d4e2
║  e3e1d4ed2c0827c10fdd1d525e96f8cc5b12b7b456086bc925fc4d56b699139111c7d6a33804689e96858b87d120ac08665a5280d73937df5f9938d5dc1e424a
║  4c410ee0c4333029f5c0ec1647235738acb95e606b281f5e6d7e8df979c2026d9ef184fa712d5a26d74cedb55758dc2065c2cb8c0f3c12e395ebf9f20e3b8c95
║  4e612686c0377147f8a964b07d9d758fe4a09bae035d117b955e721259ded49d99df536b5ee5d493d22965d74ccca2060a2fa78b39d33460b0fe2ec9701c3b20
║  e6f2143bbe29f430a16d25eada5ede0184af5aa20008dda818a67252b1d9d627b95c8c34512f729a1f1ce02717d7fc2b2d881396171419d1d9e8ebbf2525cc8f
║  4b34378fd54067b45ace248542215c8ed78f501eff7ed3c03baff8c67e306b39b4422963ef8f6efbb6996226f6cd7978dfb57fc29115f4e0a723bbbf297f867d
║  7cf300e2020598fbbdb91c4308061c29747e6120dc0ee4705b54d73c5e10ad2bf0be8460b45aa15c85d09a527c0792197d7ef8cd5197c0591e4d9447d802fc19
║  0c6b1f08d5f2e9af2207ad5b64e4bafef2b2538a46db4a7c6d2889a5641fa5ab665a41f70abbae730de1d98f9c73805b71b2609839599097f28ab31218a01a5f
║  95f652ee679c9bd84668e4f2279d23e68e63ae7f04866f83c74afb62fe69ed679633ad25419f0a3a1383053e8f597e4a468870057121bce3a663b990ee23687e
║  4c7939223ab0622e293a1fb79db59ccc151cba0ad2fb29f6f9d103602e023563792a7957fc65cadb9696d0c4e98e7d76a079b94d618bd059fde3e9c0788c24f5
║  46cf75efc1afa999438131bb458500f49ee75b4f9cfe275655e8a5106f62305a5e9b551379023b8b3fbe46a27f70ccb1b88ad685f3929cf43acf20773985d963
║  4a323507ad5efb1d5b7f06705b20f1b6e1cce2c7f86ff0ed6bdbc848771e49a23880b1cb179be5a2d8100b85814137c323ed746641b4b89d76bf8b01c66e2b2f
║  4181fd0bfb14f40fe184f40cc73fc453de61d9cbea8073b137ffbff697247cb437339fb21fba875fb0dba5320bd707531e9dfc5d4de59ed25f95875c4fbd275d
║  c3d274e2aa2fbbef75e2241d1ee8952b6044fb5873bf2bbc2d59bccc771813550c15eb6cde2bbd01e57d7a8e7d68ace2bf4a1ea8ae075e0aa10f1bdaeb61080a
║  38b644d2556e7a4cf96268e8f707f5ae37e011c03896811185127a26ba68b44f6f1aeb62761fc4cfde2b365889a5ec4841cade5d3f515e26e5db58046e539876
║  f45818b403d6afee0439b50448c89f5dd7339507af17c5e903c09050611ed07e6507290eaffe004db05799b1e92e736fac920ceded7bca97a76724d1b63f6d16
║  1037d0f813bf461309b4ceb664f7d012875ea986ad4ef1b11e40a04e0a5991562130f28442284dec5e11df7f06258924f012cb4202f409e114baa5182ff735f4
║  072eb73d3729f417a8298ae2ea2207d294f90551512881078ec0728f0dc5044603121f3cb480c8b481018ab0e925d8a62ae1f528657d4cd996404d4929efc03b
║  734f57a88dafe07a2d47d89e1248fa7e0c9e1e1cf8e62132b7ec46a1509823c4074108f12bb3426d0615e93d8d669e9d05b84076c38a4c024e234ea92d874eca
║  f9ee6be005d32bffabc2b7e02d935b461d5b14e0d413b97d0e8c2c29d7e520589dcec518918e890f0d7698c7dcd0aa61a989aa9f7ac075a52893de488075304e
║  97d4722eb37ac93f18c639ef5680ac58334d5f592720b13b554542483c20553dcc21e3d884d5505fe98fd2c763956600ce4c7b3fb72fe8b0346e4926f0878480
║  6c6e574d0f6084928094afdc0252458fdda848b7a0f1c62d737f35be439781809c12250a31e6592268b43957617d3a6af8c237d1e425289d4e4a47c5f9048fdc
║  7f9de8f4c849cdf0903456f827496e79e7426adfc54980e35084f76f5dece7183e4684b1cc9de8edecf4a8cb06a9a05025172187a78ecbf91ee7785d50762942
║  daac515405b8cf952c8c29d3e5f5c1bc6a85e52a7d57c988e4cca0c7ee4ecfb51bb0105e3433cdbd24b5002fce9a854da5c751902fed3dc38cdd47d1975fbc92
║  9978f8f4a52f6aeb2f1cf505ff1748930cd9739c332d9a7413bc69680eb17d021201680119ee42c647b57218e0e7997936883dcd27bb61273a086d7c0a170957
║  2569507b652ba0a18e7060e5316caf21191a1eb92eaab6c7b778ca4c943098a8b9738cabe8d24dae5b7b863afb2fb52918207c65218e7866f593e147736566c2
║  3ec9cf294323a5ab25e4c398de344c969a4360e126fb299d6b7f8443c14d173bbf4f6954303c3eee3dc1ee9039a6e854bbb09595c8236580d041736b07501217
║  ba01013f4b954833284b8bb41270782671755129882a9e30f0cb915e506f59e99f83e7700d18da8ef2a15cee4672f44816d98953c7abf8f3116a7c3e3db136b6
║  4398f68272f56ffb84eb29ffc8b310ca43766691f189e2230308f2f3fd8136d4eacb86ece984068dce945769e876228b4003b35b2e1c678019c9be376ef6bdb6
║  8efe462914098a6a28e2557d958ab814f9165185af8c27f10709872cd2c83043e43133acdca97ddea93e92c5c6a9f9eadaaa0a6359d36408d268ccb75830baad
║  5bc0855844b1be0a7fcb5499c4a34c955775db99788d36ae72d71c7979752ceb16363b2a630be96b61b30415d2c6354da1dae070f555ba663b3d02ff5291d2dc
║  89524d66385231ce52ece2ccb1b292d8cc5b5b0b5c0c1b1d2478572d644de98e177ba127bf5fa377b22848e57bf3337577ce219ad00800a3cf68efefa3e4987e
║  64ac8571c891e98c659ca92c3d17a9b15cedd7222e60e43462a3fbc7d005baae022b92413000f174e11d63d102063a293a2168a3d762e30fb82b9dd2cd69e5ef
║  9714f685954c7f504d8200b1a9c61ee93a6b41d8b4240291eedcc3cb46b12bb3b6ae8c9de59be865eb9a34d8d5943d2f88c197115fda24f90009154061fe6e8f
║  aa28750b12740501abf2c048956976bcfd95cfd6114490cdf13f307f29ecb997e1cd7e846c57bde1dcc4590393b8833628ced733b4e93b73382f2c6fd14f56da
║  aa8d490ac0dd1a70771e65c4feb1d662eb7cdfe0cdb9ce33974b935e49d72339614aa6919c72806c86a3c0ad4dcbd33657d67e782c4708d90c739ca3684bee27
║  3fb870c98af88aad058cd1873e347f6dc01156b9835e49fdae6790b8af1503e692cf6c67ee10db671768b69d9bf9c5fbd52a746d08b43a2880c5f2bdf97a6030
║  ccc95b586589ccd13f90af6fa2a610709c50881e5deeff2b2cb2d9b5f40e7454546dcc64910bbbe6d7bbc41b3e74f65bef4c238fe2e397afcde98080a3fbbe62
║  2cff116cb49308dc0ab24879b110c8cf0e626b0bfb8f78b5eed0cd6f9e0f1a2842c658cea8a736048b3cd7b07dcd6ab620435b83c3b4b69f3c6eb38878fec351
║  70d8e52936eef3011f05806cf80b16e1f386e861d12f9b9de4e2d9713c33cadb413f1fc415fa17f321b3c22e0180c254c3db79ba399ccd2bd08a860238bc97e5
║  daa8cd64564506c09984c0920677465553343b012eec9e2353d1f541d6eb5d270049e863b389e7a3440e7da509592342649e13ed291c7da7eceb981bb0a82fd2
║  1492916be3c2be8607ca1509b17ed78f5752146ff133015a7145b13602d16d8892fe95d0da0fd44291874f262870a879f96ac7f2d7a9eff228f9fba927984a79
║  095dd328ee9d10bb3a0f80c63a633da0a4f7c250019233028a7236c5d5f65ff122bb4081553171461795897cbffcc1f66b63eb4c94946532664b50a1cbda8047
║  afb1b0d7ead9b0f7717c449346c6410520a5b09aa4028bd47af0373a45a34c606606125f80b6f2de3875846a715b02d7f775a4f40e28be47f079e88ad98768d3
║  32bf28577c7420a0be61bb804df666a2aacc765e19eb8eafc0055e047ffde37ba37053d28e52d15eaf986776a69d5941966578e88b59d1d5640d080c48576092
║  21e8585655ec6794df0025a97abd72e4bbde5122c809564deb6d5f9111e04e8f4b74bbcf3c89dc9181f724cf5c73b2c1af169c0ee7f82250b1b803c50773d55b
║  2352a3618e7caeb6b66212bfc07622e91ced710dd9baf306a70af2fbd61516fafd90d1425214a0989d88794e3ffed7f9a7bc05d5b7e8511113a6ccbc31ddd478
║  52b8268f414ec0ca39a50d1f3518ec9d635c8839e22cab6b3dee08bf48bc9e277e63d0f8d6f41ed9cedcff751f14aae505c015ba4f66afcb9893101bfa64191e
║  bec3bac3e0f6399c2d464d9fcb6c11a10f4ae5ab2b64234c5359ad85f8ea269d68b5aa42a62abf97fe7ed3283b4e115b2f6b6bef63ad285d4edafaaee701d910
║  589866407489fda79459af6af5244078e92298e50be054692669b093f4d6e658f9f104d831154419dbb1bd494364a21116ff83fda1e0dec62f6f161ceb31acff
║  587353e0dc658d815f6ad468a8c2fcb2e47b84b07895d839a15eef4fc77d5e161c778fd5713849e1335818575435453a582b19b1d578d6a53bdd0bda422048d2
║  d90d71f302625f7b5041fd4d88e97b0f45e834ee87404a6c5559c4483566dd9bc5047c7e53f6d18a01c71da35ccd67baefc8d9af60a63be46f1b2a7aa0b071ff
║  798b526c2831caede2a47a56c8a7a4c3b33cc0ee6ca471d1c87baeb95ab1f3338bdb4838deadd45c3e5d30e471e5bf294b52920e93d9040d355d048aaa37f01c
║  3d071f92d031000767e1ade0b393a5f4946c0a38c97023ad634df2b4003a67108aab9e55d860d8b1417f8cc21bbde891376d231e95e83c0678198735bdb16823
║  035a62a55a94bc112e5331725928e34100b5856b5fdfaa08662972912991a2b79126821f82b90e242d07a1508b64b01b8301a6c29fca097238865245cf40e681
║  8ce6ed0dc65312111f2ad71cf20db8b13001c9872a6c485bd533c07359d1586e9c4de02eb1386356250cb03e1e8dd57a5473d30eb1cc1d753cd6674635778001
║  d84974af5ded3388c46eb34802fe99641b0f3f157b38a96ddc010470dfddfd3329f3510207113c0229b0dbc44257b1c800cc53439c4e054f5c5d9209c257a8d2
║  1c213af5abceec38de79286851f538e2a2a22a192568c8e7fcfec0d20aba879f912c24542af1ada50fae3d4bd417326ba61b9cc81cbf8f80ea2bc50bf65c94ca
║  be97e71bc1b6e84a05601841098f986812e3a7a47cb81f8d91f704a9e9f3c7b092efc10dfe95861305a1242386f06c67a4172eebc46ef0164c88a070e23da250
║  127f634ecb76f4eeeaa899baeb1b418138fac7a5cb3616d1758fc7ca1aeb4a3a1abe3b53ee0ee12c58ceb4078d33a976c8fd0cfcf6a14c90d64ecc8c1d1cbf37
║  d5c7505adc1dc6aaa28be6c13e3252fb3bcd989ed6a2805a7fe00f06238559c599f9dbda67d3900eb47b4bbe9252ca44abd320a7fd002b95ccdaf838fb9db3e4
║  07273437628baa21246e95b0be52596ca1d2d4e1fa11537c2b37bef10019416b798aade0e10308204658cae0f300000000000000000000000000000000000000
║  0000000000000000000000070d15181c1f252d
╚═══ 1 ═══╝
*)
