(*
UAGL ─ MldsaSignTry65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* One attempt of the signing function of ML-DSA-65, first part: y, w, c~ and c
   of attempt n for the key k, mu (u) and rnd (r).                            *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaRound_UAGL_Proof MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaKeyEnc_UAGL_Proof MldsaPackHint_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof MldsaKeygenW_UAGL_Proof MldsaKeygenDbg_UAGL_Proof.
require import MldsaUniform_UAGL_Proof MldsaExpand_UAGL_Proof MldsaChallenge_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof.
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa65Sign_UAGL.
from CryptoSpecs require import Keccak1600_Spec.

(* ------------------------------------------------------------------------- *)
(* the mask y and its transform                                              *)

equiv i1_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i1 ~ Skip.f :
    S65.v_kappa{1} = W64.of_int (n * 5) /\ (0 <= n /\ n * 5 + 5 <= 65536) /\ UStack.v_sp{1} = fp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    bytes m0 (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r)
    ==>
    S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
        (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB).
proof.
case @[ambient] (0 <= n /\ n * 5 + 5 <= 65536) => [[hn0 hn1] | hn]; last by exfalso => &1 &2 /#.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_y := at_y_65 g1.
have e_rp := at_rp_65 g1.
have e_yb := at_yb_65 g1.
have e_n1 := at_n1_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cY : cov [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] (bA_65 + 48128) 5120 by move=> y hy; rewrite /outs /= /#.
have cB : cov [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] (bA_65 + 102400) 5120 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] (bA_65 + 109376) 8 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S65.v_kappa{1} = W64.of_int (n * 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r)).
+ auto => &1 &2 [#] -> -> -> hs h_rp /=; rewrite hs e_n1 /=.
  have hf := fr_store64 m0 m0 (bA_65 + 109376) 8 (bA_65 + 109376) (u_add (loadW64 m0 (bA_65 + 109376)) W64.one) _ _ (fr_refl _ _ _) => //.
  split; first by apply (frL_F _ m0 _ _ _ _ (frL0 m0 _) hf cN).
  by apply (by_out m0 _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rp); smt().
seq 2 0 : (S65.v_kappa{1} = W64.of_int (n * 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r) /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288).
+ while{1} (S65.v_kappa{1} = W64.of_int (n * 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r) /\
      to_uint S65.v_i{1} <= 5 /\
          vr Glob.mem{1} (bA_65 + 48128) (to_uint S65.v_i{1}) (lv_65 (gy_65 k u r n)) (-524288) 524288) (5 - to_uint S65.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> hs hL h_rp /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_rp.
      by apply vr0.
    move=> mem i safe sp'; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rp hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (gam_w_65 (bA_65 + 48128 + 1024 * to_uint i0) (bA_65 + 107584) n (to_uint i0) k u r fp m1).
  auto => &hr [#] -> -> -> -> hs hL h_rp hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_y S65.v_i{hr} 48128 5 e_y _ _ _ _; 1..4: smt().
  rewrite add_ci ha lea80 e_rp h_rp /disjN hs /=; split; first by smt().
  move=> _ mem safe sp' [#] hr1 hf -> -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cY);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rp); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf); [smt() | by apply (reps_w _ _ _ _ _ _ hr1)].
seq 1 0 : (S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288).
+ by auto => &1 &2 [#] -> -> hs hL h_rp h_y /=; rewrite hs add_ci to_uint_small.
seq 2 0 : (S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288).
+ while{1} (S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
      to_uint S65.v_i{1} <= 5 /\
          vr Glob.mem{1} (bA_65 + 102400) (to_uint S65.v_i{1}) (lv_65 (gy_65 k u r n)) (-524288) 524288) (5 - to_uint S65.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> hs hL h_y /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_y.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_y hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (copy_w_65 (bA_65 + 102400 + 1024 * to_uint i0) (bA_65 + 48128 + 1024 * to_uint i0) (lv_65 (gy_65 k u r n) (to_uint i0)) (-524288) 524288 m1).
  auto => &hr [#] -> -> -> -> hs hL h_y hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_y_backup S65.v_i{hr} 102400 5 e_yb _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__sign_y S65.v_i{hr} 48128 5 e_y _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_y _; first by smt().
  rewrite ha hb /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cB); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_y); smt().
  split; first by smt().
  by apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //; smt().
seq 1 0 : (S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttl_w_65 (bA_65 + 48128) (lv_65 (gy_65 k u r n)) 524288 m1).
  auto => &1 &2 [#] <- -> -> hs hL h_y h_yb /=.
  rewrite e_y hs ?h_y ?h_yb /=; split; first by do ! split; try apply h_y; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cY); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  by apply h.
by skip => &1 &2 [#] *; do ! split => //.
qed.

(* ------------------------------------------------------------------------- *)
(* w = A y                                                                   *)

equiv i2_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i2 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    vr m0 bA_65 30 (vA_s_65 k) 0 8380416 /\
    vr m0 (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB)
    ==>
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_w := at_w_65 g1.
have e_y := at_y_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cW : cov [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] (bA_65 + 53248) 6144 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy;
    rewrite /outs /= /#.
proc.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] /\
    vm Glob.mem{1} (bA_65 + 53248) 6 (gD_65 k u r n) 6283009).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} bA_65 30 (vA_s_65 k) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB) /\
      to_uint S65.v_r{1} <= 6 /\
          vm Glob.mem{1} (bA_65 + 53248) (to_uint S65.v_r{1}) (gD_65 k u r n) 6283009) (6 - to_uint S65.v_r{1});
          last first.
  + auto => &1 &2 [#] -> -> hs h_A h_yh /=; rewrite hs /=.
    split.
    + split; first by apply frL0.
      split; first by apply h_A.
      split; first by apply h_yh.
      by apply vm0.
    move=> mem i safe sp'; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_A g_yh hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; split.
  move=> _ z; exists* S65.v_r; elim* => i0.
  seq 3 : true 1%r 1%r 0%r 1%r (UStack.v_sp = fp /\ UGhost.safe /\
      frL m0 Glob.mem [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem bA_65 30 (vA_s_65 k) 0 8380416 /\
    vr Glob.mem (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB) /\
      S65.v_r = i0 /\ to_uint i0 < 6 /\ 6 - to_uint i0 = z /\
          vm Glob.mem (bA_65 + 53248) (to_uint i0 + 1) (gD_65 k u r n) (5 * (q - 1))) => //.
  + exists* Glob.mem; elim* => m1.
    call (accs_h_65 ((bA_65 + 53248) + 1024 * to_uint i0) bA_65 (bA_65 + 48128) (to_uint i0) k u r n (524288 + qB) fp m1).
    auto => &hr [#] -> -> -> hs hL h_A h_yh hi hvr hlt hz /=.
    have h0 := W64.to_uint_cmp S65.v_r{hr}; have hi' : to_uint S65.v_r{hr} < 6 by move: hlt; rewrite ltc // /#.
    have [i1 [i2 i3]] := idx_rc S65.v_r{hr} W64.zero 5 _ _ _; 1..3: smt().
    have ha := hv a_mldsa65__sign_w S65.v_r{hr} 53248 6 e_w _ _ _ _; 1..4: smt().
    have hb := hv a_mldsa65__sign_A (u_mul S65.v_r{hr} (W64.of_int 5)) 0 30 _ _ _ _ _; 1..5: smt().
    rewrite ?i3 ha hb i2 e_y hs h_A h_yh /disjN /=; split; first by smt().
    move=> _ mem safe sp' [#] eq1 eq2 hf -> -> /=; rewrite hi' hz /=.
    split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cW);
        smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_yh); smt().
    have hw := vm_le _ _ _ _ 6283009 (5 * (q - 1)) _ hvr; first by smt().
    by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hw hf) => //; smt().
  + by call acc_ll_65; auto.
  wp; exists* Glob.mem; elim* => m2; call (red_w_65 (bA_65 + 53248) (to_uint i0 + 1) (5 * (q - 1)) (gD_65 k u r n) m2).
  auto => &hr [#] -> -> hs hL h_A h_yh -> hi' hz hvr /=.
  have h0 := W64.to_uint_cmp i0; have ei : to_uint (u_add i0 W64.one) = to_uint i0 + 1 by rewrite uaddc // /#.
  rewrite e_w hs hvr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; rewrite ei; split; last by smt().
split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cW); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yh); smt().
  by split; [smt() | apply h].
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_65 (bA_65 + 53248) (gD_65 k u r n) 6283009 m1).
  auto => &1 &2 [#] <- -> hs hL h_wd /=.
  rewrite e_w hs ?h_wd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cW); smt().
  by apply (vr_eq _ _ _ (fun j => invntt (gD_65 k u r n j))) => // j hj /=; apply gD_w_65.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_65 (bA_65 + 53248) 4211197 (kv_65 (gw_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_wi /=.
  rewrite e_w hs ?h_wi /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cW); smt().
  by apply h.
by skip => &1 &2 hx; exact hx.
qed.

(* ------------------------------------------------------------------------- *)
(* c~ and c                                                                  *)

equiv i3_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i3 ~ Skip.f :
    S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    bytes m0 (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u /\
    vr m0 (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416
    ==>
    S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768);
        (bA_65 + 108416, 832); (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB).
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_w := at_w_65 g1.
have e_w1 := at_w1_65 g1.
have e_w0 := at_w0_65 g1.
have e_wp := at_wp_65 g1.
have e_mw := at_mw_65 g1.
have e_mu := at_mu_65 g1.
have e_c := at_c_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cX : cov [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] (bA_65 + 59392) 6144 by move=> y hy; rewrite /outs /= /#.
have cY : cov [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] (bA_65 + 65536) 6144 by move=> y hy; rewrite /outs /= /#.
have cP : cov [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] (bA_65 + 107648) 768 by move=> y hy; rewrite /outs /= /#.
have cM : cov [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] (bA_65 + 108416) 832 by move=> y hy; rewrite /outs /= /#.
have cC : cov [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] (bA_65 + 101376) 1024 by move=> y hy; rewrite /outs /= /#.
have cS : cov [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] (to_uint _sig) 48 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 59392) 6 (kv_65 (MLDSA65.PolyKVec.polykvec_HighBits (gw_65 k u r n))) 0 15).
+ exists* Glob.mem{1}; elim* => m1; call{1} (dec_w_65 (bA_65 + 59392) (bA_65 + 65536) (bA_65 + 53248) (gw_65 k u r n) fp m1).
  auto => &1 &2 [#] <- -> -> -> hs h_mu h_w /=.
  rewrite e_w e_w1 e_w0 hs ?h_mu ?h_w /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h h' hf -> -> /=.
  split; first by apply (frL_L _ m0 mem _ _ (frL0 m0 _) hf) => y; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ h_mu) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m0 mem _ _ _ _ _ _ hf _ h_w) => y hy; rewrite /outs /= /#.
  by apply h.
seq 2 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (bA_65 + 107648) 768 =
        MLDSA65.BytesW1.to_list (MLDSA65.w1Encode (MLDSA65.PolyKVec.polykvec_HighBits (gw_65 k u r n)))).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (pw1_w_65 (bA_65 + 107648) (bA_65 + 59392) (MLDSA65.PolyKVec.polykvec_HighBits (gw_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> -> hs hL h_mu h_w h_w1 /=.
  rewrite !lea80 e_wp e_w1 /disjN hs ?h_mu ?h_w ?h_w1 /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cP); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_mu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  by apply h.
have lw : to_uint (u_lea8 a_mldsa65__sign_mu_w1 (W64.of_int 64)) = bA_65 + 108416 + 64 by rewrite lea8_at ?e_mw //= /#.
have dj1 : disjN (bA_65 + 108416) 832 (bA_65 + 107520) 64 by rewrite /disjN; right; smt().
have dj2 : disjN (bA_65 + 108416) 832 (bA_65 + 107648) 768 by rewrite /disjN; right; smt().
seq 6 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (bA_65 + 108416) 832 = MLDSA65.Bytes64.to_list u ++
        MLDSA65.BytesW1.to_list (MLDSA65.w1Encode (MLDSA65.PolyKVec.polykvec_HighBits (gw_65 k u r n)))).
+ auto => &1 &2 [#] -> -> hs hL h_mu h_w h_wp /=.
  rewrite hs !lea80 lw e_mw e_mu e_wp /=.
  have := cat2 Glob.mem{1} (bA_65 + 108416) (bA_65 + 107520) (bA_65 + 107648) 64 768 _ _ dj1 dj2 => //=.
  move=> [e hf]; split; first by apply (frL_F _ _ _ _ _ _ hL hf cM).
  split; first by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  by rewrite e h_mu h_wp.
seq 3 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n)).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 _sig W64.zero) (u_lea8 a_mldsa65__sign_mu_w1 W64.zero) fp 48 832 m1).
  auto => &1 &2 [#] <- -> -> hs hL h_w h_mw /=.
  rewrite hs !lea80 e_mw /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cS);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_w); smt().
  rewrite /gct_65 /MLDSA65.H_ct -h_mw MLDSA65.BytesCT.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
seq 2 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (gc_65 k u r n) (-1) 1).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chl_w_65 (bA_65 + 101376) (to_uint _sig) (gct_65 k u r n) fp m1).
  auto => &1 &2 [#] <- -> -> hs hL h_w h_ct /=.
  rewrite !lea80 e_c /disjN hs ?h_w ?h_ct /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cC);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_w); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_ct); smt().
  by by rewrite /gc_65; apply h.
seq 1 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768); (bA_65 + 108416, 832);
    (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (ntt1_w_65 (bA_65 + 101376) (gc_65 k u r n) 1 m1).
  auto => &1 &2 [#] <- -> -> hs hL h_w h_ct h_c0 /=.
  rewrite e_c hs ?h_w ?h_ct ?h_c0 /=; split; first by do ! split; try apply h_c0; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cC); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ct); smt().
  by apply h.
by skip => &1 &2 hx; exact hx.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignTry65_UAGL_Proof.ec ◇
║  kapsam ─ 27723 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1a8c2363b3465fd854c69b24f3eee27e8e20184a631b9a514e5a26161cc4e0764a976d0959dcaaa3ae71f484a6d8b35b24780adb3f0e1d9d714fdfdd0e33b402
║
║  1a8374052a28bd972ce1a40a55bafce82564b39f2d8d87e767df3cee75789f0988193ae4565fc30609e1627abc93372e6c2ad5560f85d95b99e723ef6b790129
║  39792645a2b10e98da00fd7d26dae2fc769f76ec269be7cde8e13721c51141af9a2563714d4f4e1888044b5bb178ae760b158dce6fcd40c8e505f6c339644219
║  77cb15014a0a72ce8dd1bde9c0b5573a5f7fe3b22fd3b298623aaf642db69afe8e3e4ba3d8967ae424c81d3dd992ab82e4bd91d5d9a6fd01411e493935eb265d
║  047fa4e801ba9d49a56b617c17a4d7f5f03107439f340d2252bd7229254284ad1d8d76e37468448617e7456ca6f2def3f539419f150ec3660a3991c3c627b1bd
║  aed34cc00074e53ec8def723edcd403e77a7052821b7879beec28cc34826b8950f61a8fd696b81471c03b5858c23fb86677c3e8281f57f99bfaf766756dea8d6
║  cd3884f415180525ce50df453b7f32cfe636f7fc92ab5a178ea00aa190b0936c93052a43c8c3d407c39ae2046c18e70361df9a9e58324d011aa889c57e39fa35
║  a9d7a20973080b960707dffeae441d179e246fd735ad07bd0683834f0f6f677629f90b1d5b1cdaad0f9c9952cd07866c34ce0111e0787969a27c3e14585327b5
║  18cdd058ff5e508bc5b782aa114d4b3fc68e52ffaedc6a32fe98f1d601e8d85fb2c89b529450d9154ec14d30f783727e11ec6eaab6ad761da16ab1196c6436eb
║  03238040a1578cca13b00bba872815afe0283fd6994e5a8f61512138df823f7a053af14d79cc22930b8fbf9a0a8c56c90ad655780768c5303671901c564fc327
║  1ce2b2d74191863988de9d9c429e8da522c9c246902dd101ae708f684fc83d3aa7ccfa9fab9d19379302c3347cdbbe76f232ef8b0b068774b633173937016869
║  639dc014ff3a1053459dff2581a1f14fbb1c6f5171c9cb11e08f4a80b7c7cd9a237920817e8e9f97b98679cbd615ed3abee92a0fdcb708c8a52b4ed18f3d5b2c
║  30e9c879888ed984f00bd5cf4ed6422f06b3d8ccc1dd1f4add574895e3bc5d1b9b13f69e7b347ab4fc081e39de8e2f09221e239155cf8115846bc7cc64165f78
║  5e74f3e7007187ea7a0de94fb3846810e0628515864c5f4639b8dad80614998fcb0ba90c95695d9b414f21fbfa52fea6fa704ccad43a6da38dbb0809bfa94c1d
║  6416cde8159dcf7a5c7f06f28163759a78d9bb40d71c89aa2b01a5b724bce5f3354f9a577ec6b14c84bf5ef44f034e8785f948161e4e33046d869db9ada660c8
║  86a705ac2e12d514e7b0d1e0a4891ed3b8d1e666bb923929b8ee9cec1cfccb656011d683d84f4975310b2870b25dba731d2b2caf011cfc3d3eec8282b32189e8
║  7f1b2d817b78c68c52bd2dc4411a1be22c04c9368895afb7501b0a9d681f631c5bd0ecf899f0e99e73567b23355ffc02f79064ec146e373ffea4ac8bf53770a2
║  c83eb1aa085eb8e6d2574da6f49845f88848c02c02a7c7f17e126ae6c3018608d14d8bac3e871589fcc6bd9f2169b238d6a6d9223db39b3cd9ce542090ecea64
║  645113a844f81e100faeab7dd5d2cf342555a8e2818f58a7a1e640f74bea934a22ed87c648470501c4b000ace37e45d1da9d2ac3c00c458cea78b62ccfcbf012
║  d19ad09c496fed3a4b32031cf93f2fcf9c2d61f1d3fa365c199eed72d682675c64349d54f9b01443c2fd1497e91b8eb6dc8b561ac81da38aef14e2dfecbb6e55
║  3ecf655b05ae0cc846a0c277cbc43d224e9dd2fe430a91ff9e6b3ab369b26770423b669e425150b04a3d2b732c753a7f2b5ddce6323d135811fdfe703bdd535f
║  48cbad8114a9140d798c47c6f4680c2a1f62550fbadd1bb62a318efe5948e8b8ae91edbe11cb8c35730e56c646b8b75095d9b3dd3a52aca46735c23823753713
║  57b6d35e57abe254c1ef130ca00bca0481369bc684ff125d1f172b696807b836a821100b33a71438356dfb2442414d3f491745ee2935bfe422fcb2e34fbf41eb
║  aa12e978675ad04ac25731b3923f32661746a05d4623fbef24009c193659eac4c6fdb95db4652f8b9a3256743dd660bb0f11f3c7ee9a99e996cb8b5fa102a903
║  d2fd995434173f81746adb40f8ac26a1077770f21b972817b55afbca1ceac85ef4b9336c8d89b8e06276bfc128bd59b49035f73c8e37109ab7950844fd656035
║  7f56fefc1d69f97c33fdfe689c27726eb265f5c9502625270b080d38663fc5bb6da8e05b72b99111c85cac164a74e956e0e78e8d091b8f15a3e2506321999591
║  da097984b66d7d53ee6f917fc60f94635a9fb298e944a50d2c04070564cd86fcde83970a8b8e2db5f38a07ed115d0863bd042f1fbf934d8d25822e619f731445
║  f30b5ccc065fc0dc3b23e9c8ace1dee26538a052af86657b23bd0c68c58d4ada658f7667fb722b57ac5193378a5acbc4b91f568dc80a4372c7fd08f929986833
║  b2a0b5a34b5ce0c10bcb7464e01e228b5e0f61eaf5b91486cba72fa6dac745ae589c39044304cdb4ae33f3efe1312e340bf1d179259186025af4198463533294
║  6cb6c191d8d837f7c500e17a983029702270ba77ca35240ebbba3398812e4ceeb74a0f6e09a0456ace4de98cdfb5051f4578318945024789653545cd35d55ed2
║  5b81c86610ab2a182d007f4105dd5c24aec7b4bb918662dca9769d43a34ffcf5227f1ff9524fc5d468b0d9f19f62e52eb5e3a3297aebf1d18847eec68ed01df7
║  2b8f636e08f5872f24872af9e6004180f4354d3ccc0b3c5e49f849d6116deabdffed57beac44a7bdbebb077002ff8900fd637aee90313f26349ce007dc006ae5
║  f9fa15b06e8272decbd24b3863de388bce6b6921f9d0b22a4c3bfa70d32ea24ac2c8833722754d91888e257131b629f3fbeb74f314c9aac4aa53e9d02da4d563
║  a8a044fb478c6feed01b5c4a245a4734af93478758a3c81810828095aee14b1a780dcea3f390bb435bafb772b90aa8281ffaedf884f42168ce1e7acb858e967a
║  29afa440f8ea4c27861c89ab0ffd6b0cb8656fa33de1c0c847ac99275b4f77ab074b76e0939b87a7e0783fc5fdd48559038eb5d61df85f311c20c61d47df1688
║  0c2485a73f34f87cde65950e3405879c3d20d282a58310c82b8032e4fe7e555fe54bbaaf2d9ddce4085c66878897f1432a31649a4068a0b587c9e7633e4927ce
║  c3f717f079fbb4e98fcac321c42f6b4dc1ce12e435078a91e65fd123638188c69663398583c067734ab51b0bc8bd6efd17ddb43225130acc2d45b21e14577499
║  a16461bc95ed16ca5d9bcc81c42363fc33ceffcc091bcdd55f7975349e24372bba787d5136acb422451c6a12095b2f32c5bd0af74e9f654c6fc39a89f5a75a93
║  e82fdb7566ef22de18ebc328c9d31a7fcb023b59b893c5bb92ac02353e5ce15b1fb043b25980586a2adbe519cb55e37d39d7eafebebe813d5af64d962e97eec7
║  6fb89c94dd041e5f59ac876af1862bf4c5eba52210f3c59b695163f20672d3d9fbdb0d3e985ca551dd287a7db7b0d531f1762bfebea5b78b4bf96fbfdbac8628
║  f7aa9852dcd450a656e68980b27eb5c0ff0dfabcdf1adbc755dcb242f28fa4116549fb8f1973c8234602924a0fcabef2da4a1a31da260c0a6a6b4cf813bd8eb7
║  c15bc63fb9d1d610014dcdc51b15f85cf024e90bfd7e2c09c21c609f86993b9b080d862050eefbc94b8a012f2fef6b88443da9dc6ac75415e0935362b206d37d
║  15d5516211a368c79731e0f45450f70084d5fd181a0f3232eb1afc219f29972a6eaa840b630dc605a342515ff4daf4346c03fa549f9bb275ffda8d4a8511f2d8
║  eb7f77a2bc9318875e32840ab5bb647565af0cef4e494c0a05cbf19947811fec70e6d7c9f2cbd6062d20411f8c78271284c7cfd67a802041d23ada539f4f9dff
║  771ce0751f833496804b7803bb69cc194d3b8083709060bb9d90cc04f110d9f0d569c5187b6c8bc0794378072e974e55fefb81865b79062830aa0a32dd4fb09f
║  4aa0548346722de75e2e01e95f63361f880202df40794e85eddbb843f02f9dce55f928cffb8d25b90747d1ecdc2acb8bc35021e92787799479ab987cc03778a6
║  4d0bb08d9cb28b21990dd09479cd11bdb4d079a7f7470d8794e77395f589bf70df3acef7d020300644fc15f395fb5e3315cd8994a713127e539fff68f7e17e95
║  b53b0a66ab5e44b3a0aff8833dd12527896d419783c05d08150bbe1d9150fe0d53c63e8615d2a29767f2651b4aabee31061d4244b90f8d09e3a1930b8af411d9
║  fc34ed5dbd15220a3217be2860d46bb84bb2f83538fa810ddda3aeb3071c0f4e24cfcc3ec52dfd0e257c4542b563c8a56e6e2bcfda0ea9931e359754adc25b46
║  11d9742d96c6545fcb6b3045911c53ae1c5f03e8bc668bf98cb5968b0aad1367b50dbba95b38201b92d0c3862560409b9b989d918c60b3b5923a624f631ae159
║  99463e71cfdf77c459a8ed7c4404f35d72138d5bfe377801d91d22cdd0a9c75bea271c78071e976898073280605ca7eb5f745ab8c9c80b340ae5347d13f1a15d
║  b73fdd742c65a56fe46a277fe46363a6cff57aa2c32c162a616b92eeae5a1e58f0077d5d5e4a7d379d3fb1a720a1aacbc6540c2e9a9b02571f49cc6f2a4c8f28
║  a64244a30834643e0b09c17433dd28c947cc6b3abef1b8c4a680423912d6a295eaf02ebcf323b8aa97ae33592b2c14565f6b5502debff375aa94d9b64a06e909
║  2dd7ffd5dbba7e076c33cca2b56ac069f47b6712235affa79b7d16da0eb3260f9367aa5265da02a99dd5477875d02c494aa70a1364b41cb39666f94c339469c8
║  5f4faad0e4b3ee52e972b826a306b2a9a2017c9debb525ff02b1064d63ce4b2ed537a8f50ef57cef972b59e1d890db786ce512b97414e92fca43cc9fc321523c
║  c364c7b4fa7a7c62ecfbde1eb362617bb14da7d7e1dd15e843172c2859a9e1175f5841a2b5ca862e1b97d2faaf9071351bc09c4ad836d77194a334934a90f455
║  9fc7399eb3d4364b33890fa344cf22653e6d47ca36575c1f0e3f965aabc0227309a634b56e7bb93644ed55a031e5c765d9fe4d25a35216a8aa496a4b330341cd
║  8d97211bb23f682937d9990f7379abf40b6762f1c9a75fa4e90054668e6570f409342450406b06959b6869245d30c69e0448702320c8220a4303ecbc622adc74
║  42e85846bad07e2690df94a0d7abc26cb04f8d89e68671637f7ac2ac67022576e4acb029edfa7819b27d37d7f064d665a4106420e4540790fa33be32282e7482
║  c38fae8c5f0ec3a21fa349c4a13d0d3a4a1553b3509c0ad49dd0e36cdad8da9d81912798238b4351914053cadab4707fe57de340347b114db9ab01475c208da6
║  c0619490e0e7a672abcea6545b027788843e0e4e7aab7b4df962a23159b4ad86119ec612d547a45ddc2116514feaf9d79cd8347cd0e58de65293057977baadfc
║  2113cacb763ab4299039d16f763e8847bee352b4fa2958d5565eb8f3f887bd3630f2e77d1a207bda8376a5bb169890c335887ad35488538682014d5519a925b2
║  28eaae901dc586656773b114b082d06bf6bb2868487f8057625a85afd65ed9bc72f719257dc807b4ac33f20cf0085e8e8913a1ec5c847a38c0597635c7e1db15
║  a259dae786e89100e9348fbb6b3bdba17fe472cfc13e19b33d45fdec107e24eef2a1a0f85cdf275e82ecb86638c2dbaa9d52b503d088b354b5f226d5dedadb35
║  9f1a983dc400131ba9daa8acbc6522e0b2f067f3c571e9c6b3e7dd7d5326bdfaa351e98b889ba06f5f9219d7f66d992ccf963ce91d8d1a082d4b845fd0e0ab7a
║  b64149a7a14f7d4b1e3be9b81e21aec1f8e41d27bddc4f21c06bf674c4d0f3d2fedd224452f888cb8a188aac21a7243022a96e884a02ddc0af7fbfe8c39373ab
║  63ee18d1c2677d8e26167559ba97d114b02b529b5305ab2727e2fd97b8b2124e4a1bb27950b0f8d2cabc9a70896345637131fdd9699335c8cd5c2cc0ef46a3ee
║  17ea7cdcda8f5b3586b5f13cdd7934806a864aa0aa443e556065964bdd8d51e1d14ace41cc63273b848485291d87b4736e9d00c81f322bcd87228060a93220cd
║  713a5400c387f299acb06f01cf97a340053be3d194de32eb0e0a186bd4116fa0e05dd6053e3fbfc2a1a4d290c040132f16fd0de39428ffeeb2c84040f6878ccb
║  bb5af37340e6c4ffdf40252450ce678eb0d7b58f50cd9577d4a94362ffbdaa3f7047cffaf1ac0475b51380dc9af51c3480827a2e5dc3069e1a914a66990f3777
║  1711e54b51dc556cf5cb3e37c796f7dbe33825745c6399bdea936cde9cf9c62f6d6ae3884c5f5454bcd0b2afdb9468676f4dda27033899a5512f5aa17b647b3e
║  c4c7c6eba2ec10ca4436f1fe6c46624d8c94e8f9d2084fde6a98b8b306f67b6e01d1edc6c410986199d58fbf9e1158f34c39b4dc4d5c993143a4f0f6653c56bc
║  2235499caecfd114263b4ba21e639cb4bfd2142c385b787c87d7063581949bafd7f603122a7c98d1dd1d9cd9ea31376873b9fb00000000000000000000000000
║  0000000000000000000000070c121a22292d33
╚═══ 1 ═══╝
*)
