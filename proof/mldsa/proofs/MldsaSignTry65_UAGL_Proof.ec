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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4767f99d0906f27f6450f255df5c2d03fc1322c76ee65c1f1c2025b84d1dec0aeef1fb4e04660e161b3a8aafaa295e0c11c8c4ced83a012fc58ab0da8df8af07
║
║  41c14113078c38adb1a6d5263cabc433e5b25fc518863154b4ac175abd103cea10386293ed00adc51588cd0d39392279fe6437649f7275ee09cc2c09afd913a3
║  8f11fda8b27958c244abcf143c7cf8c7f99b12cdd65843949ba3d6b13674c3ba6328b44b58d3d017b8e919f4b070a7b8bd8b9409b1a686d0d15ff18e6f3695fe
║  e04298bdfbc789190b3c1b978f946bc063f56cb2d4e8a1c577556f8093b9c9514709452505a6595942ab5f013df7014ed9ae6dc4b9fd46f3ed5a02d4697a75a0
║  f42ed00513c99cecbfecd3760fb68e4b74d7c7ae36adf9c93220514fc694c25c4dd2239e47086a4ee4bb11504893236585ce1d0366cd0dc53dc4514c8252d60e
║  6616633d32ad8c60651f6f14bd627b58777592224404a83b2453f8d50e62f8d4bd0667ee116845c31753080ea2b8ed3aeaf9a2d1a66e88a6d06bd9429eebcea9
║  28fa3b9c86de0c6b0428e1c8209280673aa1f15c921b19e7a67de55df3b44e04d872b306edebbef6f0b50c898eb7c50ecf4e8d6c9bae8f0e308ac442bd62c063
║  6f1a199814089b9fd91a5c1da9329c9b7a1bc9c80fc47d133cd1004742c1d0368c218be053db5c6a2f5205f13de8932583d0a570d5c7f573af7865ca738cb78c
║  dd687d21dcbb2d7bc26011e0afd2d2dd046c74fcaf71c10c7f24ad8d38b41288c78bc749a6d130f8316309ad814958d19cd59aa49321507a0fee7d6382e0234e
║  7a9a45b018c11848b04396747a18b3fd451c58635f4e752c25aa91c29c3b04c416a7f2d623f899c357ef062da68eadb65d30ed8e46c170d9b0efaf88777e2ec2
║  e47d99d5a838c6b7b12095087ea2a0362b36d585089b2b92b64845a8c9535428eb323edae51d72eb787c3ddd5d31628a3a6d95b37b764220dc4c3c656fd4a6b1
║  1319373201bbb857b39cd104578c75e55d50937aa087d7ceaeb0af36909bf52bf53fa49f0660b39e4ef13c0069ad113751947a63fbe28a2d42f210a76b7cd1b5
║  881edbc5b129eedac9d977ecc555ea6fa7644f353759aad723d075900634dfa68e2c87248455c840e176b405e8261a88e375244099630b2c07317aac9c601be2
║  31d149f286c95f2230d197b29b4788e53d65a01ea5385b1dffaccff2363d1089c7e24cf8fc9de508f5cb8ed20035ed465ac2c0f5df93116874e908c35449d31c
║  9df9367018fa541d72cc3079e131dad6371230ec98bdb7d0a0137da43f4737112703159d5358d74e432a0b2eb5a3151b81cc791ec578f360f28df4535aa1bf00
║  1b61a7afc91703438129f94200ab2bf4ecef1c71c7873e551cb54b4c78b55587cb739dd7c7cf39a1eb9087765cb8095b735695e1b035a30aacad85ccbd6e72ad
║  f164557180f6f55fef90b382da94f50c36a3173159aa15dbd0158b70b12cf6d202fb6a625c1313d2efe3a15343a55f9420cb0a75ae0ae1267bcadf673cb8980b
║  2504d644f1271547d5a79dea27da9d3cc269c456de8af155bfeb48c4c45e98dc40d924881bbec14562d89f1e51829c0d45f1df5691da100c5700cb020d8b0913
║  755ab89876e9550cab53794a56df77d14128c06f7ce2e6030f7565b0294745c63731a6139b991527fe49c8d423cf96c651585f700d6368381853688d28df7d91
║  418cad1a5806dc55495e65b5c98e4d59dac9a5d88dccca9b7133d3812775f2e4832e5a05118c85b5fe5b6659e1ace955ad6de189076109fb7331da1f7d372a2a
║  f6cc8799dab21353341ac1ee4a126c937f54a9c617c7bea9fe693f380dc200cbcd7d52f5c2bdac3228c20ab5280dd046c959be3616d05a0871dc04edbb149f52
║  835151d4e7e32effe46586b4f966e2719d31a88cfef69f0c2e4057745ba62f8df7b59a8432cc3ea8b8bc77e7773e67117fbcddd36f4a1c01e03f7641e1a85820
║  cfea07301a19498d6aff87e5cb0b214cc544169b9ba7771adfadba47c87e2febb9970549b9ebdb587b95e1dc2f5a8f02d2f54128c4c81579ca1e66ff55082ef2
║  2e7e8f247d2cb3b6cb2ee2e1efaf9009d43325fb238e92f4daf1c28fb5dbbcb6837ce2ab25987738ae1afa123529c6659bccb16e34e8e611c3ccf369ee2f5f85
║  ef366735f4753054a21abe130194034b845be5e58f8f7b8cb538959cc73f2c244b3dc8841729f622cd364611b763541188291c86c86cd04530bc636f8eb438e5
║  99ff85321d4c321123ef8c1ec0a878ebdb075b33591ed09df4fbe198c9cb72d5ae553740823a922f0c23ac660a2ce5aa6f26fe8fa44be4512f035631b07e2b6d
║  c6726fb6a5d99b28d56c3605376abdf8db2bade27529e4f2f123a8d8b781a87bb76bc81f692c220ea4945dc292fa6cbb9a82ef0033e108107d96b8165f01366d
║  1086d3b577beb1f4190b708a4c6ba3d78fff7ca04319368a588b7b639883a63bfd842273ebf100bd0782972565a5dbf8a45f317a0c053557edde41dea04e0119
║  db3d61e01db4e6a1022e765f7bed0cb0da9bb7e859ccaa3d91005f302c6743e067b9ca4ae4a696ce525e729fc395f44933b27cf9a78c74777ff9c3c8955cc873
║  aba4cecc5bc138a998fcff81d346d7fdfdc4640c81278365131b0e7fd6b106d8789bf63e001fc6b625d9708e44d551faf356c6d97bc5fc43b330422019648b60
║  cd4b861c3477b59be279e8fc24bc935f42b53fd8a58b4aa81c18b85d9d50ac92c600de596616a5d9965362074d35a42f53febc78b59ee9b1d20d98b69434bf8b
║  8e657e9cd9c9b8ee5073a0d5204bde912be2d48963d362db125dc8591f876c5b75719e3e639124f1777d58921aceb4a11fa0aa91eef409cbc865b802eef437b9
║  8c301301cef8fb6eca57ffea121197935e9a19143769836ee7f71796a66006fa3744d78f396d5bfef1f0b500e0157cc687f7ce46e48b83bee1f6a4f3703310ff
║  17370afff70c485f930d056620466f0abc57ac6f97a536e80d109f0b2ae07a72539957e574b0c1ce804de691a11adec945567a3f72ae94c1d89f9f7b67821670
║  543d0e8fe49f319e9e90c95f0d4f0118d7540452a74bd3ebb1ac40f98803bf9cd95d6c09d0f6ba90501dda54d371f619e8d46c3f27d5de45df59c2db542ac954
║  e7b969270e239660830c439d3ee7fa0bccf424a055cad859a1373cdf01f6b5edb1cb3637a990502fe8bd6b23418b426805d2d8352492bf53c3df93296f582205
║  1d999d2d7b88f3571951797873cb94105d4a70e3563dd0abc787726a2f4e3c4a5429484426034c1585ec29a434899b8d2392e829f3fb0c30e83b6d4d6c550d8d
║  dddd3474db0b014343bbbeda5f17d0bff11b5a050933e26badeda3713dc560d4060caeb259bfeb09043cb08aa6586130a13366c512019d737267cc63ea73a82d
║  931144641c8264898deaa27d9a45628175780f773f33b6e5b867347d144eba249d1625def80c9e3d4e2c086648db6c27efa2e8f025795b01bf8c49372843b12a
║  26811a696278a30d50b2afba3aaa42cc86459f7ebe32d9d55f5f2adc2aae517bb9bd29f22e531cff077e74524442aa1069832a25067609fe88c34a93f9c2df04
║  a6849923f651510b7e4196f5293113a250dbb092fc0e354995a69b393b481951c3dc4dc93656e38e00fced4964a23d3cbd1b7cbf27c953ec6c0b693334714e12
║  7e079b657677b5536e19cb78586b4126949a9da619f423ac3a5a6318a84dd5d814311d719f6c20c315971963bdc9bc361410a5bc90d5587110b79e3610e7738c
║  f761384a7d1a324833b7ca7bc5803776a78399a699f500ec0362c839f659df3048a0f223c36903d08b392858be7a1a1b2286b22f16bd0e76ec4893d93a0dfda0
║  3997ddd84c5ac9027c917d354c351747ab6b97931d18459bdeb64f1962fba3e794e2653983f8b11a80bb75513230c2793f33bc1aef50d09cdd292331394ec49b
║  67da1483f37fc1b3af9ab8f0c83108b09242ba3973b397ba980f1c47354b7e1f9b37af388986a21d0e8e47154c0de1b16491b7b85520e527f7ca0dd4891c932e
║  dcdd77d32b01e6fab262886717d04251c5a5acdff58460093b9e3d5cf9d669b2756d7821f23a77cf6a21db9bcbe589faddac7f338de63e2bcccab7aa1b3e5ba0
║  4c28d64a81633288e9db96cf4c6a41f72478b17a62caa31cb8177415f86457eb871caa122ca84a99906d2cf327bc02409ceac25bd4316072cc038512364819c4
║  8083f1c782fc4b5ec4ca96236ccb925ba8ce25ed3c3f900fbe5089a72faba83c81cd75d8afdd54ff44002beab6a9a48f625cab9bfef8753927d4a79540979b57
║  7d8068f8b19f651fe24421db15be67d7b194292ba7c0183f0f92776c2d776bd8888cd5f8ddbd782ccecfdc466b70baab5b524079877e73457b40e8a7bdf91592
║  f0a74d9c12f6fd20339d1ea5bf2ab08e73a6a5086fb0daabd60344eb0e35f2a792e27b8125ff0aeff8733c02270710b0836fcedebfdb19e9892b02643b5dea13
║  710abcf78ba852d0caf47fba90aa5ae9c9472beb26225460f58cb31ded3ac97c67ed40886153519d1d226bd2d336191c7ca1048089b3f87943b4f7846707d471
║  4cfec8ee10421e659ad97f274d75e10c414703a18feba41f8da61b5023d47e0093bdb72d0e0be723977fae56a796f07880469f6cede707b9c3eb5eb20efc21bf
║  38dae5df57dc3a76fe6e2dd01e30a0024e8290e7707f392647449e90c331c946ca93bdf4762b3c9e90f5590fe6b0a47a4ad0bfd913c2aca75d2d5ca648dc76db
║  2206c13a5ec0d599e87f9182ceacb5f5ff1ffb8664e0fca73883ab39e967bf9a54ca9135203dee75e8604c27057e129f2d64d0120bf9de7dda16ea769f49006f
║  5c494f024995c4e6407601ae75c56eb50633fe8a0f7f7a5234b1d7e1fcbc5fcee7cddd695d1ed3fc4ec34303ea3cf37926e4337178fbfd165abc42cfce584348
║  a3f5bb40a609696246418b3829fe6fd5782c5d7fdc68e6dbc301d3bef62246e6f68b957b458825bcd70127fca5fb5befb7d9aa42bded1d903597ce6269747f7c
║  658982d9b4228e9b319bffa5ff582f7a28fed7c02b005eaa6f52825c9a284faf0ccd49c2feafe6edd1b7651e1a823cc5f358661201936e3a321c80880130a17d
║  d625d6262bbf3009e43f30d3dddd6a686fba1aa39d563464b9a1a40be571393fe0bcb89c59a669771d326479bbf87621d38b3aef8691c35a8fa6640a60ebbf69
║  67d36b54cdad89dfb0c1d5d400832e1a75ebfca3c2920a5d87a5a1d55ab811c8469f8447e7d9fa10c2be422f0334833fd1d38f842c9655b2d6fb5d5ae7e929db
║  ded38af32c3ff5b99ced91595152501b7493be9968907e6a456b0622aba7f2a6a08824ae496108d6fc94f6079f86356d09a92603ca2e44d26baabf6d0e67a703
║  aff7d5b689d5c22fa267f40ca5356d8a7c6faca2172ba96fb01ba4ab723bb9815fec2035e9e45dec28b08f2d1d140280b8eab0b239c47960370355c587cffba2
║  b71539df061860612acdeb7000df9532616eb81ead78f05bf63558aa343b6e9a4562e9fdb5afcda636232812ddd21a47ee4cca1754cbb81f82e774121714342c
║  f258d59d0fd6b54bd337396ec11e01b2b6a11116939311d5622b538df2e1fc540905386f668a7b6e9f67a916c5792c3169056c7dc510dea8381316154f5fb58b
║  6b65345f8615d06fd1c5e84345cd45c27ea80f060facbd8e4ea27a92c45593d3bb4aa97b660038b6df810f2a5c37fc530e682962ec343cf461ae1a678e09cbac
║  1dc245bd7aaf8d14a1897faa3adc9d73492443742d97dafe0e055889484e84a90a24a6694be6e81b0320f58ab64a1ccd76cc4347b206f6bfa86566d02aa3a35a
║  2576b4c270ba86cfbe98ca6efd3f2f376c9e368df2a1f90a27068fc11d7d5033883397a13cf608a55370d79036dfe281808e4ad1e6480da04a43d332ca7bc43a
║  08b77d375d415823dc5aaa799e598e55e274eb4ed353c18c111358215e730194acb9c4357b9fc82b2475bc3c325c71db1c9e30f4abe8685d233f128ebd9df24f
║  654b030b4503c9ebb7bf99d9bd3acbb8aa1388123774899ebcd2e5ea97af366b975b56aa282c0b7fbb59715e6bacb5ab50737624ab16f6290f0d68e7cd1cd583
║  d480891a36223378577e9f9659dfd6f30ce624c1ab23fba91fd65c1779902c3e0714b528aac520d1ef529fc0cda74a35ed83783d5917e0bbe5dc54c9c2d15cf1
║  5fdf066798568ec113962d27b7d645643ff5014799c09dc7f8a15a497ee9fe82151d850465bdb8d6743cb1f17ff4c156dc380c424ae881ae1d65ef7fbd893b16
║  78823d7dd6302291688c2a6e5859f8a87fa81d14243d179e98fae8e20c0f1637cc928718256b5bd04c726a263d89a525f2e21f1b61273f5a2c8c40343dab5f25
║  9fb613c8fcaa633a06aafd5d8b760fd24026580caa8d9d22ca48110aedfb8a6824969458a1cc43f710628512bd133807429d8613ed1adddcac5e37313725e7d2
║  030a14227e9dc7e2095d8aaebdd648527780aabb07171db00921294a6b848adb3169b4c2c9d7f20d373c464d50787c91bdef1c2f4aa2a9b4d2f6000000000000
║  0000000000000000000000080e14182027323a
╚═══ 1 ═══╝
*)
