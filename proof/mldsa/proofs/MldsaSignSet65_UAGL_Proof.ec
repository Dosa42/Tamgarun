(*
UAGL ─ MldsaSignSet65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignSet65_UAGL_Proof.ec ◇
║  kapsam ─ 25369 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3973e43bb83db33e59fde941192e7155d4887c96f4f4146dbfe2c1fdd53606ec3c651bb97b39db9f50bc86254d822353cbd8d5a18b7eba460eb328ee7ff6e40a
║
║  e2c81c51057c330055a9788835b450eeacf6c31ed818583cee2f00abf9d8ea05ee33940a3a90297aeb8d16271b5f3ed33c28d1b4102c1c660e9ea98b1a37c5b1
║  62e6e7fb32ab0fa7fe62f01663d44a58920a1a1377c16f645fcdada3e6c70497253b7a9cd647f6bf4922740e1a81b8ec2eaa65f470ed24c4f558a75f9dba635b
║  59675b4d3d85638ab54d663e7312e0e0ce16582508152e025171ef14b934d1feb692d0686dd6ec4701566b063096a183f318d26771d53333dc945bc69dca6ef8
║  a9b097233e95b8a462a3fe34371e02f9f495175662551b984b9b88fdd7c90d78043da788b0d0aa12bb096d100e4c6d1dd2c0c63be7b385b10760cd22e5b30585
║  509c2569df155232c6fc2d5c765d84ca17125117026877190947a7b731f5c19623564f1bd81adc932435a59ee1b3d1ae2aa23537663003167c63cfa31185ee8a
║  1010cf72618e3cb288ddf28fb871785056d8fe7a3a71aab6c2dd452308def5f9746c867f3f7a6a5b2da586b79544d5ff4f4fbcb5b472dc16df516f8c2d3b77e3
║  ffb8ffefb6a50ccc74574d4c833d593b7a14f279765f11774c536fb36ebb1cd899bf5d338cbe31d9c843c40af9efd859dddb30d72acd5cdc7fd6648d8b9e1e4e
║  e28bcbdc3820236e07fa804e86e753b6c2f6ffcfca674ddbe9d3018d6e2bb46d6619bfb689755d19dbaecbd4f93aedb4646e38df505ae255ca4187708265307e
║  773914aabb3a92b6d29167ff1c2affb8e94d8ebb48276cace50a378862b56e06af659813872b36ff17033d0f7f199f85bd12faa20e9dced6e7c3439e88221c7e
║  e717d852d8d96a38a2dca50900c5dd6c1bcf125b718a46d4533f316827cfb003ce113ee5f10b5eee4e7e3862d23e69839c13599ba53aba271f6d5650c1c2eb46
║  6911a311674f60ab2f3f61278ea97b9fcdca3431500d38c691c995e2e2db990c4d8a908fd487b9ce4373238fbb3697a3705a974c1e1ed390fe93a8ea790e5c7a
║  c3bc3b526368c197a8bdaf92a1f9aad3392068fd7b46471090da0e4e10b70162338061d8e77628dacf6563b98dfcac72002f4349f52e3f19f88ce8742897a6d6
║  a131e8fe7a370f0fc17e24bf625c9600c53f65a7e93968549e5f1f68a0fb5847fd6af868ad4b354d20fbad63fe1dfa19bae40856f605cd2a90f80e6d05505504
║  7a9f28655aa82ede1f5d5815539a7f3e46d5f83cd229b55354cac0eaf248b1e159619afd3bc96aca74f5a922cb176acd55eb18c3bf0ca9360398a121664157dc
║  f344158cd170024705198928a1598ca2061fcaa8575ecefdf8f18b8fc53973d36f15ec58000bb83c779c81c84580920b4b2da305cbbf8c0e6371ca5e3da98469
║  88720fe81fda426e8042d0a53eb604967ec8ae903a0f6fb130952a996c5b1093fba0ca7ba0e7f7cb1d41fc8a834a93d6b40b741e5a446a3b7ca5c8e83807b69a
║  1babebebe77cd58a01b387d310fc584f701de2f5ea272992e2ee78d641fffca84bdc09066b49334a9d2174a29e3f0ea95d11a6271fcb8a93c275be3b69124a9a
║  4a4c582d6378c778dde50e3ffae14cbb19bbeed3737a4d550b47768850dfb2ed1a4a46c54e7937d257ecc099a142aff80ade1fec24d8dc504013ff4c9501b6d4
║  150dcc3f2e2a36f1c13379a6803e0a32d51cf48ffb456a352f1dc3fd75364d373672e503887880f80aa2491908abda45e22ca784977a9c4cd0bd905fdc281021
║  3a72d9a09f10dfcf71328487b554c23dffab05cbc395e1dc32bae6145b8de7aae0711774bd77dcf3d4c4b232a5bdb3ebcefbe1dea36c9c7490dd017c7f757427
║  48c8348fa45ec867a33c4c078602161efb71be7f3394286fc012a24b96f244481f890e02b08dcdad6ae1cc4b3708005e1f4954250d120e4c50cee157cb94bfb7
║  c210213a2b846cffa1b9f110324fd77916a1b4fc27284f680ea549539cbc1a43f35ae49e9f871c3d115f529f633d222dd7886537b89cafcb706505821d9a8aff
║  d3eb1a41d253442950b2f1d41b71328feee811cac8f78575a0637e35b6532a53bfa580b135663c927674c21ff6dca4fe83efc50010e335dec58a7cb137e4951e
║  1d43d4bc60f821f315b2103b6502eeb4bf8817a16a89f5d612b1f50422296681a928603ac9a49580c8186b02678fef92e8a3d20039f68f94e3cbdf425b96ad97
║  b61e2576e836f2ccfcc8848edcaf4e536ae9512c0b894de6f49c1d3dc9e8811c896fcc4a2263dbade3a561908b55613fcd1713f4459d3da082e053af7b8b6378
║  16e4fde8a90f7cd2ec71a02fc56857961886c6a12f3aa9608fb010c7c014fc2ee7d3a854620c6d1e2a21ba87336ee06c655ef17a986439cc0b2d047a75ed49af
║  15a9b679f3b00cabc9f72b1d3a136f4ce19a58aec2ff40c01e24db9b9795964d90d25897dbd7c12dfe378a85b55aa5b77b46f93b818912899ca30e5ad1817a0f
║  b8f569a0070a2e9d1e78eed80f98a4348c0b2a284e602144622f8a428f6f893be7d2581833698ecf4e12a20a5c10a8fda41b444a630746094cb6851d17d48880
║  c874ff0852d6906e6238bd7e998c77e569d51de080e2f576c1738a593d5a7461b0255b47bb832635ee03b5516278ee9c08359c6674f209cb4c71600a73b870e0
║  f416c7209193cb17424269f881c38549a4291b83c7b376248a5b3df314a68d5392fa7711a7c4bb389b985d19ad3945fa596cef59adbe7407487e93df1b6a8eb7
║  8c70e982f2ad8e9e0cde19792a4d63b3d6302fe8c53c878cb730767aee467e1646591680083c5c487396f8ae450e36ecd3ece9061fefbeb6e9331594e33bce71
║  d08e380debd0575c1fc123f7ec25997ad584be1eee4aa07b95ea6068fb4772707a7c540b6aa83427ab5520c2210f09230daef2cf1de0b6bedfadb8405f350c12
║  a2ee1a435b4d9c72220bfd715ead8768cec3fa4ec8a5c42cf219043dd5802b572ba154c1a5dedd7acdafefd4cc6c27389c6009aa861b8ec36e39d68a53fd0a4a
║  80a95ed54538addfc436250e9bd09e94f732b372867f2ebf500e306f27eb56337a9eedabe004689d6d45f04a7a69b45b58e507ff603a198ae4035fad100019fd
║  ef0a9373871b1e5a91e2f5ac40bddbb79b08088c1ee1e99c0e2fe52a0737a18f0ce9b8b133a5b1a31828d53b956ffeb429ef7bb4a491a1ea7359da4eb428f191
║  520ac0bda7ecd31bf8b49e6af20c53702be8e6173c2a5024a1c7b562619926124ec3314c5e747d06b4071ae81338e0e5b96919212375f9624095c635553194c9
║  c9854f141d3d92ffc37b39935b9f591d66f660f63b0fc7a30a06aa2cd8764b1e3f8580934534a394c286d2b2fa60a594cf4e942c484844f8f41a3b8334913d52
║  a53a18da68d1645b3c6ab0a88a685255b37d25e3435b06d75c12a1ffc7e65449b0d6843c221c4009d680117531c84ab4efc184b7f43aa7a3e75400f592fbdd0a
║  12a0de199480afec7594b2cc0c4aa253587b2ffa5db4e2ed434e451d4ee403c5a2381fcee1d11b3eeee5eb0b98e39f74db054746b06fc898a79214bf43934b64
║  72f2c33869e6c7a3bc9ae18ae9a0e2ed2c73846858e2a1f3133808ac33d40c491ea92915203226b83732e62e4008886032d4cbb40b5fd5d0208d2acedcba2b81
║  cf8acabbe40cd844170102c48bb6fe1ec8c2c906b69172464d04a06e0f256be9c1429065b1c4715a91f48f9f01c7603253522d0ca111500b0ecd99705b848aaf
║  d2b8c4f7fe03cae96ca129507133064cea16fd6d90420a3bc881f2a492a447aaefdf11fcaef007cd8e6c031fc67fb9ea3ecc005ed5de5c453a0c95b0cc252e44
║  232f163aa051d9f1dc4cc8b6e61f7b155d09ab68c309228b14b792bb5c2c2992afa31c6922cd331534006349ebcbc5423cc737379ced23370f5ace334f62a94e
║  bfc1bf005a0254f2325138e95dc62862554f9e744be1cfe4cbbc6af2ea2b16049717ea89aa4f10d35d64e00a951cfabdacee00e0e5bded8557fbd66c374a9efa
║  9a6e2155a198e7b4c618cc3cca3d6212684b7ab9172cc901173f428805d2a32049f387454887d27f8946cd6d1319d228aa426db3986883f85fc3f41456d38fed
║  c9a7dc0a6f6083b9d47664f5e2ffa170ad94b33a7f7ddee108e127e0560baa89d342336cdc91478cca8daf1b6466679ed1940f6cc355290017c508ba04cd8726
║  98b43f41c379e350f232b80ddb0c83aedb655935e13164ff3a3e5165d441b317106150b092d4425da1566ec26bef2ac500b7b5bb999c8256d4256c41e85414e5
║  02ec9a7b19c658bc1dd4300969afb2fd5fee8b00c9628130dab788264af9f230ae567657000160436a97901176ae2a06325054bad45bf9e3c98314913719eb67
║  2f704551befd83043f9cc3c16bd8aea0c58726251368f8b444720e686223c321f43fd19e5f6682af809295c7d21d69f361ad092bea00189aa2ae3c6f05148a9f
║  204ca1a38bf06dcd3159d413e9ebb1e72964ab47dccfbb3b3da568c1b0835b542cf325b118288a06ee07c0da5c77fdb8f1658c64beeca548b15b0c98c294814c
║  b55653230e09ac03590719e2162937fbae4983eb51996096c07cfe13289670ada9d2ae9d5e274fc13cc696850289469026f15820743b790855583846914ab96e
║  20fed4952295056bc15632bd92cdc62754158df3b9f6b556542386e65686c711738729f7f0fa662c06a6b692cb8ee6e7c5a162229da754f19f49312a9bf51b5c
║  9c43b6057d6ef151f8a87516478423522098c9af358a351fcf74ac6e81b6a43f368b9a61f1060c86bd6bd40a7dad4bc31531b04d6b6c0f99c9a1f5a21f0cadd2
║  f9f44f734324b1917e8a68f4a903938454e51ed20899ab7efa0b25a4e80a5a1b17c0e332c4e596717b57d422302b5f313942845e1fb9fa16fa4b8a573c41d042
║  c962216156c77e884b78f0289c7cd8937d483160bb8966948ab64af5216f4b3f1ec34f992991bfe39194d3f858ae9df25f9bcfd5dc8f919a17afa38229e41a60
║  f2e3510f61f0cf61cd3ab67b3d83dbec10d080a8e3c991567a7c58ed3b661f4bac152ca2c35d40a2d5f5cc78384e99869995811a0cdf72383c4a916e993f0318
║  c295fc62b15c066dc0949ac0bf72e8827d4527dbe6aaba5f7155085e38ba6b19256f928ac52a20f0055894063c76ef521f208f81197e9b0522ffcce16ee1b48f
║  86904c5b9b47f444aff599ecbcdaf996121798f80bd7c64d1dadf42899edb555e0423c7d66c3c0cc3de24b801edfb87f577b137290997f710f56de50e3c8ecef
║  b8ee000736d34da1b4d67b49a49c8b2593109a6305c0ec5f78393d929a224b5e29dea43065c810875d54b0d58dff38be043fbdf2ee796c4ad84488f81247274c
║  9c474c7543d564cdc89a7ed7290b9b78169a871be9327f18be7876319a437dc62b964efe4be6d90ce1ca20eb51d28224dca96d7ef28b96dced76afb13210b7d9
║  f296a8717701558d17707e3000352d3cd02884b52221d898f0f204ea49776875f1f9b0413cbb99513ebdfb682bee10b5e200a4e3c609a159438e937b422dd3c8
║  a21be89476972ffcc847703d67505736d7c603816cf3504cba22e655b81d697014a329ac544066ce865047cb86f1a9ec9cfcaa95d03546f91ecc4caeacc9bc4c
║  3c1c1b8ab01218327d62c2c8971a8855def0c920d54bde07be1535021b25175f295116cc37376ca8eca70182ac17d796953e4ada98769f5b0095a192fb3d0a9f
║  f8163cee34767b5e132f562109dbcc7e1d8fb7363e36b7513df80708497424ee3e6f2f2c5475de6510e5ca91a7bb579cc0ceb3afab7131666b4e4fc8f1417479
║  06809be5af89731e0ba2c8e354b5f31e5f1096cfcc32809a567535ea297984e88ea79749ed623ba7919722e0ab3d1e6d60a144bca7e4bbcc1b163e971f31f19c
║  4d6571241c68697ad1e39a5de69d6787811aef3e2271186e3e8bbc03b5e6892fc054a655f14f005230d7d4b403d456c053ed1066a82aaa4ae9d261283322adff
║  a48450400321fe2ff9422e3cb5c701e4e965ba5d31cab9ece1c41a66cae5730be18ff7c5f4b21a5b6b4dc0dab8bc582114697b650d176dc6e054966ec2142bda
║  45d546572a11ab79999e4e6aa9afbf43aa6661e1c5668e17bbd23a0272af760386542d66cdddcebebf0c912d2c4caaf1d4de1f747032e78358a88e9b714781a3
║  0028760dd52bc07584b7c47430b0af92e4d8565c617a1eab6687507371e9c5bcf255cbe97eecfd4fa161aef58983204b18db73a0cf0708b501e0267db719a77f
║  f5fdec18638e3b3404df2559d455c4a2efc16c8530af3fbbe627f8c6caee7671bb47830ea5d3cb62cdaae492cb8463f39dda35f7aa38b16cf79fac81b73edb48
║  b75a765dd293d9cce941b57ba2cc9ad63e62d453fba476cff4144ee7e9ba94f7b603451fe0ed22052e8d18580d3a5da3e49b2e866f7b06abce8377f405520019
║  0e22477a85892c49586569bac9f75f8db4b5c0424b5c5f6f7fb6bfc0c32533696cb2db16486b7fd10716487d8fbae20f88b2c3ce000000000000000000000000
║  0000000000000000000000060e131d23282f34
╚═══ 1 ═══╝
*)
