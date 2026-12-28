(* One attempt of the signing function of ML-DSA-65, second part: z, w - c s2
   and c t0, with the first three tests.                                      *)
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
(* z = y + c s1 and its test                                                 *)

equiv i4_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i4 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr m0 (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288
    ==>
    S65.v_norm_flag{1} = W64.of_int (b2i (! g1_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_z := at_z_65 g1.
have e_c := at_c_65 g1.
have e_s1 := at_s1_65 g1.
have e_yb := at_yb_65 g1.
have e_n2 := at_n2_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cZ : cov [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] (bA_65 + 71680) 5120 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] (bA_65 + 109384) 8 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288).
+ by auto => &1 &2 [#] -> -> hs h_ch h_s1 h_yb /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vm Glob.mem{1} (bA_65 + 71680) 5 (eZ_65 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
      to_uint S65.v_i{1} <= 5 /\
          vm Glob.mem{1} (bA_65 + 71680) (to_uint S65.v_i{1}) (eZ_65 k u r n) (q - 1)) (5 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_s1 h_yb /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_s1.
      split; first by apply h_yb.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_s1 g_yb hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (pw_w_65 (bA_65 + 71680 + 1024 * to_uint i0) (bA_65 + 101376) (bA_65 + 30720 + 1024 * to_uint i0) (ntt (gc_65 k u r n)) (ntt (lv_65 (gS1_65 k) (to_uint i0))) (1 + qB) (11 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_s1 h_yb hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_z S65.v_i{hr} 71680 5 e_z _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__sign_s1 S65.v_i{hr} 30720 5 e_s1 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_s1 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (fun j => invntt (eZ_65 k u r n j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invl_w_65 (bA_65 + 71680) (eZ_65 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_yb h_zd /=.
  rewrite e_z hs ?h_yb ?h_zd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-(4211197 + 524288)) (4211197 + 524288)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (addl_w_65 (bA_65 + 71680) (bA_65 + 102400) 4211197 524288 (fun j =>
    invntt (eZ_65 k u r n j)) (lv_65 (gy_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_yb h_zi /=.
  rewrite e_z e_yb /disjN hs ?h_yb ?h_zi /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  by apply (vr_eq _ _ _ (fun j => lv_65 (gy_65 k u r n) j &+ (fun j0 => invntt (eZ_65 k u r n j0)) j)) =>
      // j hj /=; apply gz_e_65.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (rdcl_w_65 (bA_65 + 71680) (-(4211197 + 524288)) (4211197 + 524288) (lv_65 (gz_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_za /=.
  rewrite e_z hs ?h_za /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  by apply h.
seq 1 0 : (S65.v_norm_flag{1} = W64.of_int (b2i (! g1_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chkl_w_65 (bA_65 + 71680) 524092 6283009 (lv_65 (gz_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_z /=.
  rewrite e_z hs ?h_z /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g1_e_65.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_z _ /=; rewrite hs e_n2 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_65 + 109384) 8 (bA_65 + 109384)
  (u_add (loadW64 Glob.mem{1} (bA_65 + 109384)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* w - c s2 and the test of its low part                                     *)

equiv i5_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i5 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr m0 (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416
    ==>
    S65.v_norm_flag{1} = W64.of_int (b2i (! g2_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144);
        (bA_65 + 65536, 6144); (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_cs2 := at_cs2_65 g1.
have e_c := at_c_65 g1.
have e_s2 := at_s2_65 g1.
have e_w := at_w_65 g1.
have e_wm := at_wm_65 g1.
have e_w1 := at_w1_65 g1.
have e_w0 := at_w0_65 g1.
have e_n3 := at_n3_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 76800) 6144 by move=> y hy; rewrite /outs /= /#.
have cM : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 95232) 6144 by move=> y hy; rewrite /outs /= /#.
have cX : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 59392) 6144 by move=> y hy; rewrite /outs /= /#.
have cY : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 65536) 6144 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 109392) 8 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416).
+ by auto => &1 &2 [#] -> -> hs h_ch h_s2 h_w /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    vm Glob.mem{1} (bA_65 + 76800) 6 (eR_65 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
      to_uint S65.v_i{1} <= 6 /\
          vm Glob.mem{1} (bA_65 + 76800) (to_uint S65.v_i{1}) (eR_65 k u r n) (q - 1)) (6 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_s2 h_w /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_s2.
      split; first by apply h_w.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_s2 g_w hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (pw_w_65 (bA_65 + 76800 + 1024 * to_uint i0) (bA_65 + 101376) (bA_65 + 35840 + 1024 * to_uint i0) (ntt (gc_65 k u r n)) (ntt (kv_65 (gS2_65 k) (to_uint i0))) (1 + qB) (11 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_s2 h_w hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_cs2 S65.v_i{hr} 76800 6 e_cs2 _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__sign_s2 S65.v_i{hr} 35840 6 e_s2 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_s2 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 76800) 6 (fun j => invntt (eR_65 k u r n j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_65 (bA_65 + 76800) (eR_65 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_w h_rd /=.
  rewrite e_cs2 hs ?h_w ?h_rd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) (-(8380416 + 4211197)) (8380416 + 4211197)).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (subk_w_65 (bA_65 + 95232) (bA_65 + 53248) (bA_65 + 76800) 8380416 4211197 (kv_65 (gw_65 k u r n)) (fun j => invntt (eR_65 k u r n j)) m1).
  auto => &1 &2 [#] <- -> hs hL h_w h_ri /=.
  have h_w' := vr_w _ _ _ _ _ _ (-8380416) 8380416 h_w _ _ => //.
  rewrite e_wm e_w e_cs2 /disjN hs ?h_w ?h_ri /=; split; first by rewrite h_w' /=; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply (vr_eq _ _ _ (fun j => kv_65 (gw_65 k u r n) j &+ (&-) ((fun j0 => invntt (eR_65 k u r n j0)) j))) =>
      // j hj /=; apply gr_e_65.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (rdck_w_65 (bA_65 + 95232) (-(8380416 + 4211197)) (8380416 + 4211197) (kv_65 (gr_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_ra /=.
  rewrite e_wm hs ?h_ra /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_65 (bA_65 + 95232) 6283009 (kv_65 (gr_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_rr /=.
  rewrite e_wm hs ?h_rr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 65536) 6 (kv_65 (MLDSA65.PolyKVec.polykvec_LowBits (gr_65 k u r n))) (-261888) 261888).
+ exists* Glob.mem{1}; elim* => m1; call{1} (dec_w_65 (bA_65 + 59392) (bA_65 + 65536) (bA_65 + 95232) (gr_65 k u r n) fp m1).
  auto => &1 &2 [#] <- -> hs hL h_r /=.
  rewrite e_wm e_w1 e_w0 /disjN hs ?h_r /=; split; first by smt().
  move=> _ mem safe sp' [#] h h' hf -> -> /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_r) => y hy; rewrite /outs /= /#.
  by apply h'.
seq 1 0 : (S65.v_norm_flag{1} = W64.of_int (b2i (! g2_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (chkk_w_65 (bA_65 + 65536) 261692 261888 (kv_65 (MLDSA65.PolyKVec.polykvec_LowBits (gr_65 k u r n))) m1).
  auto => &1 &2 [#] <- -> hs hL h_r h_r0 /=.
  rewrite e_w0 hs ?h_r ?h_r0 /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g2_e_65.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_r _ /=; rewrite hs e_n3 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_65 + 109392) 8 (bA_65 + 109392)
  (u_add (loadW64 Glob.mem{1} (bA_65 + 109392)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* c t0 and its test                                                         *)

equiv i6_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i6 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB)
    ==>
    S65.v_norm_flag{1} = W64.of_int (b2i (! g3_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_ct0 := at_ct0_65 g1.
have e_c := at_c_65 g1.
have e_t0 := at_t0_65 g1.
have e_n4 := at_n4_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cT : cov [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] (bA_65 + 82944) 6144 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] (bA_65 + 109400) 8 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB)).
+ by auto => &1 &2 [#] -> -> hs h_ch h_t0 /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vm Glob.mem{1} (bA_65 + 82944) 6 (eT_65 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB) /\
      to_uint S65.v_i{1} <= 6 /\
          vm Glob.mem{1} (bA_65 + 82944) (to_uint S65.v_i{1}) (eT_65 k u r n) (q - 1)) (6 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_t0 /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_t0.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_t0 hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (pw_w_65 (bA_65 + 82944 + 1024 * to_uint i0) (bA_65 + 101376) (bA_65 + 41984 + 1024 * to_uint i0) (ntt (gc_65 k u r n)) (ntt (kv_65 (gT0_65 k) (to_uint i0))) (1 + qB) (4096 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_t0 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_ct0 S65.v_i{hr} 82944 6 e_ct0 _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__sign_t0 S65.v_i{hr} 41984 6 e_t0 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_t0 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t0); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_65 (bA_65 + 82944) (eT_65 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_td /=.
  rewrite e_ct0 hs ?h_td /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  by apply (vr_eq _ _ _ (fun j => invntt (eT_65 k u r n j))) => // j hj /=; apply gt_e_65.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (rdck_w_65 (bA_65 + 82944) (-4211197) 4211197 (kv_65 (gt_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_ti /=.
  rewrite e_ct0 hs ?h_ti /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  by apply h.
seq 1 0 : (S65.v_norm_flag{1} = W64.of_int (b2i (! g3_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chkk_w_65 (bA_65 + 82944) 261888 6283009 (kv_65 (gt_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_t /=.
  rewrite e_ct0 hs ?h_t /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g3_e_65.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_t _ /=; rewrite hs e_n4 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_65 + 109400) 8 (bA_65 + 109400)
  (u_add (loadW64 Glob.mem{1} (bA_65 + 109400)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t); smt().
qed.
