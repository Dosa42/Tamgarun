(* The signing function of ML-DSA-65 up to the first attempt.                 *)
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof Mldsa65Sign_UAGL.

(* ------------------------------------------------------------------------- *)
(* s1, s2 and t0 of the key, in the NTT domain                                *)

equiv setA_65 (_sig _sk _rn _mu fp _sp : W64.t) (k : MLDSA65.BytesSK.t) (m0 : global_mem_t) :
  S65.setA ~ Skip.f :
    S65.v_sk{1} = _sk /\ UStack.v_sp{1} = _sp /\ fp = u_sub _sp (W64.of_int 112) /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k
    ==>
    S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB).
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_s1 := at_s1_65 g1.
have e_s2 := at_s2_65 g1.
have e_t0 := at_t0_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(bA_65 + 30720, 17408)] (bA_65 + 30720) 17408 by move=> y hy; rewrite /outs /= /#.
proc.
seq 10 0 : (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k).
+ by auto => &1 &2 [#] -> -> -> -> hs _ hk /=; rewrite hs hk.
seq 2 0 : (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (lv_65 (gS1_65 k)) (-11) 11).
+ while{1} (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
      to_uint S65.v_i{1} <= 5 /\
          vr Glob.mem{1} (bA_65 + 30720) (to_uint S65.v_i{1}) (lv_65 (gS1_65 k)) (-11) 11) (5 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> -> hdn -> hs hL h_sk /=; rewrite hdn hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sk.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_sk hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (ueta_w_65 (bA_65 + 30720 + 1024 * to_uint i0) (to_uint _sk + (128 + 128 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> hdn -> hs hL h_sk hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S65.v_i{hr} 128 128 _ _ _; 1..3: smt().
  have hx := lea_ix _sk S65.v_i{hr} 128 128 4032 _ _ _ _ _; 1..5: smt().
  have ha := hv a_mldsa65__sign_s1 S65.v_i{hr} 30720 5 e_s1 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hdn hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sk); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (us1_65 Glob.mem{hr} (to_uint _sk) k (to_uint S65.v_i{hr}) h_sk) 1:/# =>
      hh; apply (reps_w _ _ _ _ _ _ hh)].
seq 2 0 : (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (lv_65 (gS1_65 k)) (-11) 11 /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (kv_65 (gS2_65 k)) (-11) 11).
+ while{1} (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (lv_65 (gS1_65 k)) (-11) 11 /\
      to_uint S65.v_i{1} <= 6 /\
          vr Glob.mem{1} (bA_65 + 35840) (to_uint S65.v_i{1}) (kv_65 (gS2_65 k)) (-11) 11) (6 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> -> hdn -> hs hL h_sk h_r1 /=; rewrite hdn hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sk.
      split; first by apply h_r1.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_sk g_r1 hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (ueta_w_65 (bA_65 + 35840 + 1024 * to_uint i0) (to_uint _sk + (768 + 128 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> hdn -> hs hL h_sk h_r1 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S65.v_i{hr} 768 128 _ _ _; 1..3: smt().
  have hx := lea_ix _sk S65.v_i{hr} 768 128 4032 _ _ _ _ _; 1..5: smt().
  have ha := hv a_mldsa65__sign_s2 S65.v_i{hr} 35840 6 e_s2 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hdn hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sk); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r1); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (us2_65 Glob.mem{hr} (to_uint _sk) k (to_uint S65.v_i{hr}) h_sk) 1:/# =>
      hh; apply (reps_w _ _ _ _ _ _ hh)].
seq 2 0 : (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (lv_65 (gS1_65 k)) (-11) 11 /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (kv_65 (gS2_65 k)) (-11) 11 /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (kv_65 (gT0_65 k)) (-4096) 4096).
+ while{1} (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (lv_65 (gS1_65 k)) (-11) 11 /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (kv_65 (gS2_65 k)) (-11) 11 /\
      to_uint S65.v_i{1} <= 6 /\
          vr Glob.mem{1} (bA_65 + 41984) (to_uint S65.v_i{1}) (kv_65 (gT0_65 k)) (-4096) 4096) (6 - to_uint S65.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> hdn -> hs hL h_sk h_r1 h_r2 /=; rewrite hdn hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sk.
      split; first by apply h_r1.
      split; first by apply h_r2.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_sk g_r1 g_r2 hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (ut0_w_65 (bA_65 + 41984 + 1024 * to_uint i0) (to_uint _sk + (1536 + 416 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> hdn -> hs hL h_sk h_r1 h_r2 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S65.v_i{hr} 1536 416 _ _ _; 1..3: smt().
  have hx := lea_ix _sk S65.v_i{hr} 1536 416 4032 _ _ _ _ _; 1..5: smt().
  have ha := hv a_mldsa65__sign_t0 S65.v_i{hr} 41984 6 e_t0 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hdn hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sk); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r2); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (ut0_65 Glob.mem{hr} (to_uint _sk) k (to_uint S65.v_i{hr}) h_sk) 1:/# =>
      hh; apply (reps_w _ _ _ _ _ _ hh)].
seq 1 0 : (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (kv_65 (gS2_65 k)) (-11) 11 /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (kv_65 (gT0_65 k)) (-4096) 4096).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttl_w_65 (bA_65 + 30720) (lv_65 (gS1_65 k)) 11 m1).
  auto => &1 &2 [#] <- -> -> hdn -> hs hL h_r1 h_r2 h_r3 /=.
  rewrite e_s1 hdn hs ?h_r1 ?h_r2 ?h_r3 /=; split; first by do ! split; try apply h_r1; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply h.
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r2); smt().
  by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r3); smt().
seq 1 0 : (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (kv_65 (gT0_65 k)) (-4096) 4096).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttk_w_65 (bA_65 + 35840) (kv_65 (gS2_65 k)) 11 m1).
  auto => &1 &2 [#] <- -> -> hdn -> hs hL h_h1 h_r2 h_r3 /=.
  rewrite e_s2 hdn hs ?h_h1 ?h_r2 ?h_r3 /=; split; first by do ! split; try apply h_r2; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h1); smt().
  split; first by apply h.
  by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r3); smt().
seq 1 0 : (S65.v_sk{1} = _sk /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 30720, 17408)] /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttk_w_65 (bA_65 + 41984) (kv_65 (gT0_65 k)) 4096 m1).
  auto => &1 &2 [#] <- -> -> hdn -> hs hL h_h1 h_h2 h_r3 /=.
  rewrite e_t0 hdn hs ?h_h1 ?h_h2 ?h_r3 /=; split; first by do ! split; try apply h_r3; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h2); smt().
  by apply h.
by skip => &1 &2 [#] *; do ! split => //.
qed.

(* ------------------------------------------------------------------------- *)
(* the matrix                                                                 *)

equiv setB_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (m0 : global_mem_t) :
  S65.setB ~ Skip.f :
    S65.v_sk{1} = _sk /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k
    ==>
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65, 30720); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} bA_65 30 (vA_s_65 k) 0 8380416.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(bA_65, 30720); (to_uint fp - 1360, 1360)] bA_65 30720 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65, 30720); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S65.v_sk{1} = _sk /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65, 30720); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 32 = MLDSA65.Bytes32.to_list (skD_65 k).`1 /\ S65.v_r{1} = W64.zero).
+ by auto => &1 &2 [#] -> -> -> hs hk /=; rewrite hs (rho_65 _ _ _ hk).
while{1} (S65.v_sk{1} = _sk /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65, 30720); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 32 = MLDSA65.Bytes32.to_list (skD_65 k).`1 /\
    to_uint S65.v_r{1} <= 6 /\
        vr Glob.mem{1} bA_65 (to_uint S65.v_r{1} * 5) (vA_s_65 k) 0 8380416) (6 - to_uint S65.v_r{1}); last first.
+ auto => &1 &2 [#] -> -> hs hL h_rh -> /=; rewrite hs /=; split.
  + split; first by apply hL.
    split; first by apply h_rh.
    by apply vr0.
  move=> mem r safe sp'; split; first by move=> hh h; rewrite ltc // /#.
  move=> hn [#] -> -> gL g_rh hi hvr; have e : to_uint r = 6 by move: hn; rewrite ltc // /#.
  by move: hvr; rewrite e /= => hvr; do ! split.
move=> _ z; wp; while (S65.v_sk = _sk /\ UStack.v_sp = fp /\ UGhost.safe /\
    frL m0 Glob.mem [(bA_65, 30720); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem (to_uint _sk) 32 = MLDSA65.Bytes32.to_list (skD_65 k).`1 /\
    to_uint S65.v_r < 6 /\ 6 - to_uint S65.v_r = z /\ to_uint S65.v_i <= 5 /\
    vr Glob.mem bA_65 (to_uint S65.v_r * 5 + to_uint S65.v_i) (vA_s_65 k) 0 8380416) (5 - to_uint S65.v_i); last first.
+ auto => &hr [#] -> -> hs hL h_rh hr hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_r{hr}; have hr' : to_uint S65.v_r{hr} < 6 by move: hlt; rewrite ltc // /#.
  have er : to_uint (u_add S65.v_r{hr} W64.one) = to_uint S65.v_r{hr} + 1 by rewrite uaddc // /#.
  rewrite hs hr' hz /=; split.
  + split; first by apply hL.
    by split; [apply h_rh | apply hvr].
  move=> mem c safe sp'; split; first by move=> hh h; rewrite ltc // /#.
  move=> hn [#] -> -> gL g_rh hc hvc; have e : to_uint c = 5 by move: hn; rewrite ltc // /#.
  rewrite er; move: hvc; rewrite e (_ : (to_uint S65.v_r{hr} + 1) * 5 = to_uint S65.v_r{hr} * 5 + 5) 1:/# => hvc.
  by do ! split => //; smt().
move=> z2; wp; exists* Glob.mem, S65.v_r, S65.v_i; elim* => m1 r0 i0.
call (unis_w_65 (bA_65 + 1024 * (to_uint r0 * 5 + to_uint i0)) (to_uint _sk) (to_uint r0) (to_uint i0) k fp m1).
auto => &hr [#] -> -> -> -> -> hs hL h_rh hr hz hc hvr hlt hz2 /=.
have h0 := W64.to_uint_cmp S65.v_r{hr}; have h1 := W64.to_uint_cmp S65.v_i{hr}.
have hc' : to_uint S65.v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
have [i1 [i2 i3]] := idx_rc S65.v_r{hr} S65.v_i{hr} 5 _ _ _; 1..3: smt().
have ha := hv a_mldsa65__sign_A (u_add (u_mul S65.v_r{hr} (W64.of_int 5)) S65.v_i{hr}) 0 30 _ _ _ _ _; 1..5: smt().
rewrite ?i3 nonce_rc 1,2:/# ha i1 lea80 //= hs h_rh /disjN /=; split; first by smt().
move=> _ mem safe sp' [#] hr1 hf -> -> /=.
have ec : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
rewrite ec hz; split; last by smt().
split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cS);
    smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rh); smt().
do 3! (split; first by smt()).
rewrite addzA; apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf) => //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* rho'' and the counters                                                     *)

equiv setC_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (m0 : global_mem_t) :
  S65.setC ~ Skip.f :
    S65.v_sk{1} = _sk /\ S65.v_rnd{1} = _rn /\ S65.v_mu{1} = _mu /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\
        UGhost.safe{1} /\
    sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
    bytes m0 (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\ bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u
    ==>
    S65.v_kappa{1} = W64.zero /\ S65.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 107584, 64); (bA_65 + 109248, 128); (bA_65 + 109376, 48);
        (to_uint fp - 1360, 1360); (bA_65 + 107520, 64)] /\
    bytes Glob.mem{1} (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u /\
    bytes Glob.mem{1} (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r).
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_mu := at_mu_65 g1.
have e_rp := at_rp_65 g1.
have e_kr := at_kr_65 g1.
have e_n1 := at_n1_65 g1.
have e_n2 := at_n2_65 g1.
have e_n3 := at_n3_65 g1.
have e_n4 := at_n4_65 g1.
have e_n5 := at_n5_65 g1.
have e_n6 := at_n6_65 g1.
have cR : cov [(bA_65 + 107584, 64); (bA_65 + 109248, 128); (bA_65 + 109376, 48); (to_uint fp - 1360, 1360);
    (bA_65 + 107520, 64)] (bA_65 + 107584) 64 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 107584, 64); (bA_65 + 109248, 128); (bA_65 + 109376, 48); (to_uint fp - 1360, 1360);
    (bA_65 + 107520, 64)] (bA_65 + 109376) 48 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65 + 107584, 64); (bA_65 + 109248, 128); (bA_65 + 109376, 48); (to_uint fp - 1360, 1360);
    (bA_65 + 107520, 64)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
have l1 : to_uint (u_lea8 a_mldsa65__sign_K_rnd_mu (W64.of_int 32)) = bA_65 + 109248 + 32 by rewrite lea8_at ?e_kr //= /#.
have l2 : to_uint (u_lea8 a_mldsa65__sign_K_rnd_mu (W64.of_int 64)) = bA_65 + 109248 + 64 by rewrite lea8_at ?e_kr //= /#.
have l3 : to_uint (u_lea8 _sk (W64.of_int 32)) = to_uint _sk + 32 by rewrite lea8_at //= /#.
proc.
seq 10 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 107584, 64);
    (bA_65 + 109248, 128); (bA_65 + 109376, 48); (to_uint fp - 1360, 1360); (bA_65 + 107520, 64)] /\
    bytes Glob.mem{1} (bA_65 + 109248) 128 = MLDSA65.Bytes32.to_list (skD_65 k).`2 ++ MLDSA65.Bytes32.to_list r ++
        MLDSA65.Bytes64.to_list u /\
    bytes Glob.mem{1} (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u).
+ auto => &1 &2 [#] -> -> -> -> -> hs hk hr hu /=.
  rewrite hs !lea80 l1 l2 l3 e_kr e_mu /=.
  have [m1 em] : exists m1, m1 = u_memcpy m0 (bA_65 + 107520) (to_uint _mu) 64
      by exists (u_memcpy m0 (bA_65 + 107520) (to_uint _mu) 64).
  have fc1 := cpy_fr m0 (bA_65 + 107520) (to_uint _mu) 64 _ _ => //; first by rewrite /disjN /#.
  have ec1 := cpy_in m0 (bA_65 + 107520) (to_uint _mu) 64 _ _ => //; first by rewrite /disjN /#.
  move: fc1 ec1; rewrite -em hu => fc1 ec1.
  have := cat3 m1 (bA_65 + 109248) (to_uint _sk + 32) (to_uint _rn) (bA_65 + 107520) 32 32 64 _ _ _ _ _ _ => //=;
    1..3: by rewrite /disjN /#.
  move=> [e hf]; split.
  + apply (frL_F _ m1 _ _ _ _ _ hf); first by apply (frL_F _ m0 _ _ _ _ (frL0 m0 _) fc1) => y hy; rewrite /outs /= /#.
    by move=> y hy; rewrite /outs /= /#.
  split; last by rewrite (bytes_frame m1 _ _ _ _ _ hf) 1:/disjN 1:/# ec1.
  rewrite e ec1 (bytes_frame m0 m1 _ _ _ _ fc1) 1:/disjN 1:/# (kk_65 _ _ _ hk).
  by rewrite (bytes_frame m0 m1 _ _ _ _ fc1) 1:/disjN 1:/# hr.
seq 3 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 107584, 64); (bA_65 + 109248, 128);
    (bA_65 + 109376, 48); (to_uint fp - 1360, 1360); (bA_65 + 107520, 64)] /\
    bytes Glob.mem{1} (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u /\
    bytes Glob.mem{1} (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r)).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 a_mldsa65__sign_rho_pp W64.zero) (u_lea8 a_mldsa65__sign_K_rnd_mu W64.zero) fp 64 128 m1).
  auto => &1 &2 [#] <- -> hs hL h_kr h_mu /=.
  rewrite hs !lea80 e_rp e_kr /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cR);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_mu); smt().
  rewrite /gR_65 /MLDSA65.H_rhopp /MLDSA65.rnd_to_list -h_kr MLDSA65.Bytes64.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
auto => &1 &2 [#] -> hs hL h_mu h_rp /=; rewrite hs e_n1 e_n2 e_n3 e_n4 e_n5 e_n6 /=.
have [mm [em hf]] : exists m', m' =
    storeW64 (storeW64 (storeW64 (storeW64 (storeW64 (storeW64 Glob.mem{1} (bA_65 + 109376) W64.zero) (bA_65 + 109384) W64.zero)
      (bA_65 + 109392) W64.zero) (bA_65 + 109400) W64.zero) (bA_65 + 109408) W64.zero) (bA_65 + 109416) W64.zero /\
    frameN Glob.mem{1} m' (bA_65 + 109376) 48.
+ exists (
    storeW64 (storeW64 (storeW64 (storeW64 (storeW64 (storeW64 Glob.mem{1} (bA_65 + 109376) W64.zero) (bA_65 + 109384) W64.zero)
      (bA_65 + 109392) W64.zero) (bA_65 + 109400) W64.zero) (bA_65 + 109408) W64.zero) (bA_65 + 109416) W64.zero);
          split => //.
  by do 6! (apply fr_store64; [smt() | smt() | ]); apply fr_refl.
rewrite -em; split; first by apply (frL_F _ Glob.mem{1} mm _ _ _ hL hf cN).
split; first by apply (by_out Glob.mem{1} mm _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_mu); smt().
by apply (by_out Glob.mem{1} mm _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rp); smt().
qed.
