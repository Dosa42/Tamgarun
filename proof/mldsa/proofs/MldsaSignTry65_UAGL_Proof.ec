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
