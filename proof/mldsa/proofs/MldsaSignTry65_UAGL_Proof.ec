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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  acf18671369da853f41cf3fe724e3ba034301d6bba56ad5a4ef00b2aca1695e128fd737e7163895ac223435fdb5d9314c43afc67e564808f34fe32c7c9e5fa03
║
║  a6d9938fc21fc52caa828d4827394a1a6194f4e4efd1e123d00650a3bf36a88007c337d9295741d5ff99f37c9b3e6f160025f912a2a74a1f0a2b104d69ad3b18
║  dcfeeafbebeb32a3a51a2dba654df92b531177c30861829579489da2315d9c80694b109ab469a29366278ff3d346f36317664f2791c41c09ec45470ee073fca1
║  cd265caa6a963792ff47b89cf37830c0e098b8f56824c73f396394c58b519d62fd389cc0d4be3af3273cca64e77aea3e0818733e36f116e48e44983eafb82934
║  300d77e6271d22912dacd74e830107d0631866b1c861f1749747d4b66883258338c37b054be3044e8b5aff237cde1af0a919866fd77fba5b3f35d4a94397fcc2
║  7761c8809bfa2f8c185993dbc350bfbb68a9a70c42a9b4d20bd7f57dc1fd900720a5ca46ce58eb4a1eb76461e3972d00be163b5894a746b65b0c6eb6ca2c540b
║  3c24274414f33edc428c00a3ee8a82859e3fe387b3a65a6ecc59a14b2dacc582093561520abaa2fbb80019c7e4fd9b59948661cf6a14f1429b2327c3319ed897
║  563e045f501a54cf9fe6e8eed22da069e409fc917c8ab75baa0c1d02b4f8ca4105c94d66bb72cc86eeaa82b53a53b99dbb5c687d5e3ddd33b8bd37696a4281f0
║  f2427715d5a4e2e0cba7f55acb41e4cce9c3cbff529d0cb564558f50b83a97e1703ad26f1656dd3a13207014c1db3ff450d8912bc37775c45b8d558e5e9dc81f
║  8cc5007b3cd583287ad29c4ab26b90ada37974664416933fc633f8820d59a5440680f4399edd6185c69532488e1e916afd6c130517c7ca71016bf8e77101609d
║  c49d3267684c9e3dc66a43f43567cf6cbb86ce035c5c36f01a620d99bfe2f397f7a79a3996fc55f7707216b503e998ecfc6afcfc0dd5a8de095e6cb3ed68475a
║  168fa349f044b932a64adb709d6590431c4d7bc5f3b0affa45045e36d1cccbfd65ee978f2634088bfd7a0711026ee61b07cfb8c5a327d0b458eeccdaba2c07fc
║  bb7db773d7b6e39331956b3a687f6255cd792cf5339a0c3b1cb16d16c57997fb22ee5054de8168f5e80aa9975b4de661f78e8e024a2a66531dee4b8dddc9ace7
║  54009c76c7f62cac81f3742ac0214f4edb9d27069e41c75ba082d5c219c8735d535f0549f68bc8ff5baf556c584c61786138587109a851352dff4e31bd7bedf7
║  4b4811bc40bf6565bba47b82cf2b755296f5e14931c8824529bd22050adaa70f296c02eab69a429538ebe936662989d980f56f1b0687f1c8186af2724475d40a
║  7a91c661388267e3b6fc028e419c66851c02af9a601fdaa46f8fdc9100ca3af84f0bf1fda895f5b78c384983e7fdd9b5da9c53b5ea85d542f83ad530d7d525e7
║  7b80a8b71df5e3224bfeda77f25bd87c480f54746dd4d70bad702e9e2682d80626da673bcb2d0b2ea8caa46cca91dafa03763920a71bfb26768b39605f45fa36
║  b97fdd759ee6be6a807faff27bd694f9d799634b64ec93180c7911c8aaa58178f8ce6c4fdb64a4576614832dc123ec8f09d619d995889a770454379070fccb6d
║  8572e40227a4dea6cc41d0a262051860d98df39b3fb68862e5e3f084e7af11407778beeae1bb2da4e7f63266b65f153aac3de9b251b4a951a67db451d1c0ab5b
║  8c7e19b99ac4af8e12045ba643f5a2789abb53eb653f92b8a4891dec8462b9f77c244f1442563d4379d85831ad1bee9afa7c0bc34135d09fdb28d00e545f9129
║  485bf8b59a79c91e51146cf922016328e446f3d77ae3f57b17000f50826ec2b2295c0b7a6c92d8982dfa0529dffae62fc3441a85a65c3dbad1b49af8b3e15af0
║  1da5c64c07ceabf12f3664b558196a112846b9484491e1d56d8b84fd41e1e73cc7d4425efb9e974850e130a4cfc21b78aeb5e6879427ef6868729ccbdfd1146c
║  8b5c882687fcbaa09af5afcc623040c75b9f8cf8f9d2e827edf776408d98b2a46fa79432bc584a938fa9be9742186e1330a0a25fb0eb6a7ff1c5e4dbbd157533
║  a50cf28bcda6e9d9a2677a25d59c328a2ca8377cd409d4b94dcee594df3b4e2dda45c80858fdf90a5c7d4170229aabff0d8018947e1ece717859bfe0c664a047
║  41a4d7de5d0ee4df428790d07c1d9158780c32af3dc36db135ba35689b24a2b8054f2a4ec9cab293a648761c64fb62b1e9f590b9421d2c84edc0b13820f284b0
║  71dbe4354a9c3e8c73933f51fc099d9e649dbf7b2705f774fc017776ff8b1b243bd938f32c433702ec22fced726d0c04ce9abab24884c76bab596c8be7839122
║  21d802764e29f505570bb41c80de820842bf32bd24a8f82c000d2afa709f7ac1643de8e893f38ed344f61b4c8e4d44597c84f6b5ffcfe4f39ac1c66b018c00fc
║  79cbec818e38e93c824fbfbe6c7e79e074b211c604f0ea11ac36c20752cdd6569d210d1e20687b95d1e6f1d57bac4ba8f01c14c7438726675b93165abb701475
║  46a0023529990796d28acf5d1fc389e17a3fd58caa9e22dc844a7d842af4b4d628c56c004b46853a7f3ad66db237276205e1bb5551aaef66cf4dfd3890ba7bea
║  b4f8eef3e94a25f29e3727ee936dce1ea597d6a6acd4dd7036f16e4c8168813d85f8b1d6ced9f57440f2c289d1e080adcb37ff3fb6f8fe16de5b343cf1fef784
║  ba5d6a7067cc65b032e3315e710b312fbf94bcf6014f05d3d31f6746bd3944bf2e8d89ec6d3b3728c0acee2dfb73e6986d1a0dc93f48aaa44188b2217933a30b
║  cef58c1082961e26b87f8f84544bfa1a1e877b11ef83b994e8b55f09c790895a142d26b27325c9188ab1b0d60364f9d19ea3964d65fe2c5a974e0ef61921986a
║  da63a222618e2d568dc6cc3ccccada15aec1050d63565f2e787b2e0d9ce8f2c814877aca5d912338359d71c03b73c7fa2948e6e4fac7f83acead0e48389e6bbe
║  7d43f37406412bb4e24ec504a5b17c657baa181cc33588a3dc4bdf152aa16b549adf33d1b97fff6a5e543005e3719293ea69e110ccf81af241b4885d0dbc8cc0
║  cc7042b73c8f62f2b59bcda6f890b9024567a12b1ada78fd1c3deb6d0033f005c27532f1a3e89ee6fcbb038c3b4536b2e73ca168c05def5d61a53416237a5e06
║  0348634c527f1dde8bd070dba3f3be8496bf762c479febd1abf16b46f6f4aaebd0b357d1c68ef4826c7c15e27ba067527e9b83bc89193fc1407b4132ca49b36b
║  f123f0f391f978d5dd0dbeaac9c892ea4b9bc25fc73798e9b8615ebfa021a1e66459f07cc332fea4ff51249c67e7840ad1cdd52c504bbaf925e29f4450a59a3e
║  de90dc02a263f1fa279a52d187b679ffb0c0349e90f615f505b0fc247064bed4083c1d609f72a3ab70a1afffd30a12f363f0f03468d6377709634ecf1ad4dbd8
║  7129eeeba32d01f767377950b4430680560e62ed9be01f551a2d6a49a511e1c71fabc23cb9a48025f744d46fe7504e6da87bb5df6a1ef59eccc0329a4621c28b
║  5d0773b5ef928a4eea9f87ee717d6412b87618162551a28ad8a7250c4369a3cd96effc577bacb3805c064582992b6e702615a110b87ef6d8f1e244d38ed8e840
║  21cb738d4dc6961f30a8bb8291a23d050bce65be6b534edc33fc99ac97b5230d342e21304042b5646de6484cec7f23877875851c9ec733380bccaa843551b82e
║  d369853d38c51303a820ccf532409d0f77274c9f2bce9849e0082722b7e4dd88535d7669363fe8252af0be3f26bf821ead89057a8f22b34565937be641ed24bc
║  c39e3024c49c66dabd38f079bebedf7fdf57b4551c242505e79815766683d93f4abed2f67968baaf1527303324eb846b205e6c94250c35eeb2b2c66f60f6d0f9
║  d8b913900d3552b2a6a806b0d43c0d207adce124adc335bc243a4fae674bbfd2951e24d7a634f836913c400b8a73dfd7000652c611ebababecdf7d519ee6c84f
║  ec2ce79880f006d28bdc4d1f1a19f5118092cbabe65718d8b2d2052d9234525e90533f76aabaade2791bba004340da44b1d713518800aa996f585a0845a1b2fc
║  fd5a1b9f403fa19be301006e9cb969445d92c83256daff02d249eee5c0fc0a0ae53e59e6d412bdc64028758bc8f417d2a63d7df2a1d2feebd1e2fd8384039264
║  d8e0cefa71024256294ff894db42e48a9e3913373bdd91f03fd821a690475004789098d60a097bafa02b4e2e086b79806e5eb4400f590ee699659fdfe98a7f5c
║  44dc21494221f5233de715be8241fe220658ee833b3f7e1889e799757cb8ecb33d3a2bff6cbf1addb1134a2c06f97a34b8279545a7eb2006ae81a882ee90b40e
║  41dad28ef1b6611119c3127854fa101e4ae0f4ce5a7ac80907982c118fdec4350d21016e4d97a4fdf690072753863da1a5c72b00adbb747114a04ad1594e44bb
║  83afebc36176176ca2e41f258e44ee7ae3b62bc61c11afb294ea2d4189e86c712880e792a6b273b1339ad053b7e1f3449768a90623526917668d3aa2f7b013fc
║  dbd765b14279152f8d6260a875f286aff2bb89069a98db96889ce6be35f6aec42e2b6ab3a84f3768b01b3de1d048b18bcc7bc0a20d1f02702d4ce365a4e3daac
║  a0511d677390b263861fab3aef7df5b93ebb4d245a2fd411eca8bc7b093c7f82d0103a9a360132249800079cdbe780b901c2df9a2138a0a63f55437ba3620544
║  db0532ce17c45aabd372e5608c9f3a25590a3496fd5175254c094895f79e8784d1195925e40295d21a76f616fd119a697ab7e94e482576f66ae974ab54ea4c25
║  4210caeaba42691ab365de273460ba0f77c725093d2ceb52513ce9e86d6ec89b66b71499c5386adea7d9b55195af7842471ff852248651b52d2e21b8ed3021f3
║  3911fddfcebfde7162b60fe2e79501edfb1a8f83b6dccfd91266e361b749a7e015350e63c8eb126b4f5c2eee81f370681dd0106c8e65a2fada2ecb44419c202a
║  7fbd13af9a12f013a7ebe9e12c93e1906a7b44fcba70978fbf4f2c6bed5c4d8bbaa6761803f0e1f96ed7bac20786c42995855d7e65dc42d09a4df99923c7191a
║  414673b26d5973eb508c64ac595d061c7d3e22f7cc64203252f9594eea1ec0abc26199b540354c6015e575fd788629a21d1be585f12a37d01d23b9df0a162be2
║  58cdc8e18124576682a12af2cb7378223a00965711784777ab870815c3563a485865ff9bbb489e26f79f6c5af8f5eb829745bab84978fa93a7e4593b6518d89e
║  659663246809e988c3fa16af1895535547f4684b1944f9fd23f7427d82c6944055b2d6a083005faf4a4d6068507753a546f512d55e04244b434e8dbbb75b35e1
║  92c15aae6df1ab10d75b534ac6421c5a46b59f0575d4dab528ed6d60af6c355e6aed39db83a1be4e4e6ee52afc4a6236a4803af9a0ff2455cef3dce752dfe8c3
║  afeb08f93764710a1bbec2dc8676486edaafa8720878f592f56d6a7cee76c9b8b78ccadfab508011c1c22654ea2e51578e8744cb055c3ecf8d7a2109da0b2d2d
║  01e949e58c11ff4c3d2a1d98840a518b3fb3ae1f1d9b209adb74c1ebd466a3f710edaf0e4210e66cfb2533fb81a9bc34df38cfcbf5041df749e87359779369c0
║  45e370a76411ea4ed39f6092330cd2df782be11228b415fd3c93bca1bffb20acb2998204d116c38941199a0c3163b4321d1f1c3e253fde146ef7188d2a415811
║  d18780026fa1169c3d316c6ec8b646c58244cb4b42d007f86206fdbe995959b31ebac73fe09fab994217150582f293dd969595f4200f1296b44eb4a8e34df94f
║  b5e167f5a0e6f087b4d84b408b9bd76cadf90598a8739d612b80d31209daf6e045b8009e050b998976d80f4d123ee273e20d9fe0a7bd5d6610204e4e39817c88
║  8b19d0bfa1722630f37e571946189b9b95cd7517b930d1faa9d9d4343c8aa56d1978e91fe38f847b2994be123c548419250220e3ecc972a2111c7de7c2f99279
║  1143807092abf600c5768754035350b6dee198dd88b27f5e4e5e328e976e074a0e5035f95fd6b4e69ccecd380d16312830af057016d688d4d96da4d1320b5179
║  c13ac3c123aa0f00951f4317ce67fd96da75d89d69e13c1d0273a8642e67dabf4a043ace8736a6304f1424e64944ffb13b8212e3c2fc7098b9fc31ce6d46b1f6
║  9c3daff7bf35bb057043096b9c23353ddcf2127bb68e7426ced73681b4cfc0a6a50b2c60de12d08137259a410c9fb05af7dc7595a5a00b76fe46d6cfd4c8e813
║  33b21cf62cab449040141f5b483eacdc51f84ce6793cffcc08ce2a43842a017e85ec40c827b34a47cea7a11d94e2b856ae185f4080519663907d7feae6cd8f35
║  21692ec171f1d8d0adfe2b35cd25a1b192073fd5bfc248d7c9dd6a53b7de9cad3ea753dbc6283513cda5cc07a4533fb7279587783e2692e9c163c40d64506977
║  eb4857d92e4f072dcf539f188dec00dbb74ec4102aac31a597abde66950f2d6e0bf8fc5762daa708c2102b032cdc4f922f84a2ade542acb594598035b8995acb
║  d42877a7af0e585d6e76c3e300021e2a638fccfd6090bfe7fc3e45597a91e6031350959eb0cb41444d5572989c00000000000000000000000000000000000000
║  000000000000000000000001050c14191f262d
╚═══ 1 ═══╝
*)
