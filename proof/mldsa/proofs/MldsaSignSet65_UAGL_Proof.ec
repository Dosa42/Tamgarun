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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a8259d68c107f77fbe8f5309fa5eb6950ba873f020a98b75d74f65cc1838b731b5267ae2db37d1a3ea26779c8ef41e5926701c77502dc26caeea5a8dec025c0c
║
║  dbeec2b18bc5f45d53985726e127e8ab2ee403c37a33ba6e1ac52c3c7d8cacb3771c2f70aa7006c6570c8da38023feda6b39c3d2a934e548f8681db7ec9cb6bf
║  5a3a82b2546dd736a5145bfb1c19123044b806c15cb9be9b10598a469ded01ca32fcbd8069c83c9715313b4d67d63158753a44f869049df3f50f33b9688d9953
║  a6054f9747d3a9c7587db8f6031c685a0ac4ceb9a74c696708031b70b1eec56886c7c9cb4b9b62444497933f17c56c83c99a8b03ab537513d34e6b7f48cd3b49
║  08a55649486a626dc59e883839c270ca8ba0add346bc8cf6903c1385cb5b1050f784af913f0b35d98219b775fbc35221e168973c6e4f91eda5fe8e7a0c9dcdb2
║  c5fba6d9722d567883377952bbcbe4648c317ef1ea750e98f04f441234dd452dee64baebdedba9a989cd30273d7c9db627953c5e503231a9680415ad3cc6af7d
║  a0c7384cc13dcfe17842cd94b44a138c38db91ea5785a8c806b73eb999c5afad87b9975788f3b43b254eb9ba3b853fe9c35acb58f1db27442c7eb6c6e88acead
║  d10fee0c3c9e0a797597851e845baedf71579da1c08975d00700a13a3a1e26c1b4b0c013ca9512487aa7114f97ac4212f8427a73127698c13dbd41d6f5a85023
║  52fd87fd3385fe775c579ba4cd01d4db9ac378793ce41a1f917a3f3aaa383d49243a5d25d0477d558e0a4e7f3eae5ea418d48280545cc9cfec429ed100752097
║  8f8f7c1363e820abe1e47b35ab1a9345cdb70058dcf13874a6f9b20c220133bc68af4c21c3afaad204a55df6147e10f6169e419c585cb0efa671c819882f3265
║  ec1c595621929a9cb515e075927be9fe098b37b198a028bc635302ebcea4887556ff13cc7247fa17b29d1d10ae4ef944f256a4de340b5eda17638b7f0b803513
║  0b25041726ba90347c614585b58e21b76cef05a8117dad342d8be36452627f0e64a6ae3616707ed94be6b2acf819769203452bcc47c338dc9779a09b7b02ac8e
║  b83ba60095c8c7cbbafb56eed42c45e39596a0df266bcb382ebccb5d0fa1cdf009bd0ae9a9f79b1421fbd1edaf3d09eb965f7fd26c2cc7d85d0f4c26fe9589c5
║  3bddc8c12baef274cf7da67df71f90afe82b952af59aae9accf926e9dd68212c3c11e70f6816c6c6b43543d01aa0cbe5d00d940e32c5b59bf57390e30ae327ca
║  cded55cba9875c82d20798d1eadbc73f74598ceff281bbf6d5cc096075a3d419be7e80fd642ffe276a06698f973e78062d0148db691a80f59d76460c2f55846a
║  eab462740a57f3a97f0a8a06122ecf934af9a416a2c50df2c8be4f6c355a88277f62090bd4406d447190b4d48de3b9aecf70363602e1fe799463fe70759f8827
║  cff60b3c83e06602a2fda0044b6b954c1f17ec0a8885421a232149162c0efd8f45e6e053eeb7effb811c566085c0e44e4285fd7e5d0e74283dd76ee515462a7c
║  e1cc6643ae5f0bd9a6eb1aa2b3d4ee392a29dc3466b8e238c4699d8f102eaad90f1239740a1c3926bc57b26ab0ea657b58443f88c6bdb20639e07ee9d15b5c53
║  e73a2b2b7278c2ad103f6729a21e6c83d021bc3d9e3bb17a6b87131650343e51a0eb9d01a1b6d889da8e4e859222d81dc7738be22a189bd34c7b61acb7afa6c0
║  d12bc7bcaf160e41745010651edc56bd416b88e6392713e824671c03a8e1e30532a783572cd71e03c86919fdd01c28508aa67cb5e0e1edd744d457ad47b69247
║  56bfb0f9f5b35d9fd04a60f7f030679e65a5f01b37f8a9236413a470a0a1304f366f827fd786e86f790f1e26abf67ab738574ac983fb2b2ef1be524bd2634a25
║  5988edd0f2f564e6013b6059acde0a9a32f6841e7566d79a9036505192bf8228e471116c56f355448d389b6955c0b3764b9d3ce67d9312ea2e5948e9d65210e7
║  fe141b987b9292e5688f4e4c55337e524535570313f5ff8a84452c0d64ec23d07307f4b97c9bb4033e12972e76f786b10dc0cf653ca3ab8018b0fc8f47f2a64e
║  32bb8b3fb6e639a89538b333eebff2ce2ee3426165e350dcfae1616ec1bf8e6700575c10d8ca17200ce4663c54ff068be60c34d82e528cce452b72257bd37f8f
║  1de0f7acb9c96e60bdc4d3bba82434bb079de443bb9dec13c3b97fa81ce21faae5e334e8c4ddb3230ca686ee2b308682b0e48bafb48cab5f1d28a243961a30db
║  ce040ab07b157c33b17a0295da911324210172a2cc66d38254ac714dbbf016661de87b8d5d8d1e169e444718991728e8bc49039fa876c906387c2fadde31d660
║  4f9609caf623f341da3a32ca334f3ec622aa57800c445ce9c5d2a80781fbd93df3d563ddeddae60a693473776b21be9880039fa89b0e279413c65daf285d9b66
║  f22c1363b5430d7b01f917dcba929cb489cc0ac0280d645ab4696d27d8b8295be9c456a77b71f68c7b43b7ca6cba705d9869d05f9ac41429046425102070367b
║  8d5eb48754ff6bf8914bad99fcdfadc7fd67b1457fe05ff9c21fd6a7893eacc430284186d84afdc485618df5529e2d0337b73fc33a826acc4a461ac2416ecfa7
║  d688370340b290e013c1d51fec533d61a39d6aba2e1de3d3ee8a71842a058a33e498dbf49d87182a4e8e4617342a1fb913e90a234cd72b2cc4de7078ad8cf4a9
║  4d85bd91d3f5243077492f8df5a8cabcccc148b6a31f10a5bddb2fc07912cbefcedc61a7f717a8a17f36cad9fd17587a76dbf827f7d1cac68ac55feba46b6e72
║  37f2abea324917bfaa0a0274534a8787c84338cfdbd86c15f85c1762c02116a4a70b2c7b62a7ef58e2e418075f1eaa0f2758f29f28d6002623e962aa1a5ad6a5
║  da606abc363f5083c9b643cb25fd8876f67e9eec7a960373cad9743c65dff0b835eea2344e4c6e5a24061b3634d90c4337e0fcd7e71196480944e5c2ce3c1999
║  d38c5dcbb1051b0806eb487ce2260ff6058dde884734b476838a165b03f6d54984a52819a4ee07680b3f4b5d9d554ca6fb142bc5120f6b4dd090b087ed2ad0eb
║  d09c76769b496e9a289ec2b234712be7e6c2bc4b437a0027bba43d535b004beff8abb6ad96073933b5bf31b39565747a455d8a7a7bf714fe2f6199a30dce3417
║  341b423f2a0185360720fab2911b638864f1e9bd34be824f7818870d038411a3c10e4613f3e6642463659631f7d3588013a78319ad8e930e447a722b78ce7720
║  9e549746f26d5617f6db913cc3f1af08257382e26dd7b6897512fb3ba2a8e0dfecd81f8131eb40277b52e462cc7486100f8a91c2412a117722665d9e3882b0e4
║  0387b13f2e1d114aa6d9b41f33f8c5464dd42ff2aea23e6b65b8b0b78d100a11dd80ef386e0e540dc217125b2fe90c4bfd122db7a4b901af63597dfd48ea84ed
║  5a9a0fad52dd6f3977e05ec46f528d205bf103607c8e0e2b3a48eb1ef1323825d76c0a3eadbf0f41921a763f5e79e31b11a5993b3bab953e9dd13f60590ce4f9
║  9a1c8b99699bdeb8b51582273245aeb3f64c98d9d0e3104e4ee08d26f4ba3734f7c515e0b08d5d8b63e4964d1b31b6b024bc68550a78296c99e2267374cd5d5e
║  c18f2a6341ac798b5d1cfeb40a7019739cad6bf2bb3d192c6dd8bf5b6dcff173f5175e38166b25bb25d4ac7025205b29f2b2a2009b60d420c422a75e38bab241
║  5da6d5d704eb24b70e882c32b74cd6e195abc937c7d4d7b91e5e66c68d407efd54f6fcc4b24f9b4cd2bbdcfc7dbfc2c8057f7c7b028ce331d08a055900a2bafd
║  6f3b74d587335d25c6af3926c09a08077957e831f3fe674ad5a8239d97f3d95eccf49425eb855354f21929fa174680ba0ac5541d19a5c723563df2e1c1a36f50
║  110ce10f4f761f0641996739bbe6b2a2a1d7d8867aaa9b287e442f436f918cb29f140af141d223852ae63bfb7fe82b87de4f2ca54b03452970f6a6b56175ca09
║  4ea059c6ddfd4b655fb2bf5f0a9e62ff6fa6fa23e7b31d9a2071b317dda764796c9882b701b8222db3e645c5c11225c6fb0b14b0d0683c531241970f0e185941
║  976cf62dbcad3a72c114d047e74408cc8c02e345d2f81b60b71782e3a05e600e6b61df5e3d6b17173531e5ba177cc798b162b4a5c005d0d369dbc7d70d5daadc
║  6514885b42f87995595280ff8bac4c30106e1203e9a875d11af463efaf91fa6acc0914a7374a42bbf8a5f3b3d5aca6789963198b601792a1c532b341794aa491
║  b13be2a174846cba4fdc69d0b819bb837a7eac633315e4f86c42308f6045e3575cfc1a9134549f809053c3260ba5920c715544f6b79c510deaa18d95146b28e4
║  ddb238e68c40555ffadd50814bfd9d441ec0dafd44d837355b6badf17f60d9d91b5e281ae03f97d581056d76e6158f09f9dda5bd0e3675b17102683d796953c3
║  442cc3e1d08bed75244255c6453402dfca1fd0b30c7373c3b2997c6ac89101184f195a7d0d44aa674dcaa84e45b69ae905bfd1ad56c33af1cc6de37b57d08586
║  b57509f54641fb2e275d307d4a59d7f835f77fb38e416cf6f97a9d5c1a4993f822999910ceba7d752d16ebb811d98f265357327223fe7f8f52518d3a547ecbbf
║  425fce9234e84311b23dfed641ee6e240ad2ac213f8b356fec5ca1b6f7e4204d1724a18c2e185d947b17abdcbc912617fa780580dfd7277a859d6865c18712c8
║  0a4528c7ef42528a66951e7c1be81e3c5f3a38cd45106539b88b4e0e2c753e3b7c7f042587ee5718194dc426786dc6e39064649588c08bf53d450989cb8023d0
║  75764bdb40347bc8ba1735ab1da75cde8963f052f294c9b6e356c587f4b7b1bdd9c9868d80d4ea7a89b091d69e5f55c0cf1dfe311a333577ea0e4543165ca18c
║  a006ef1a207a01cd93afba523467a89604c55e59e7e5840abc5fc798ae249fa235c985293c9d2090fc2cdcb902f745d90ef364b07e2e5ea3077671e7a80bbe67
║  a6773f6a3ad49fd82cd317c26821346a30f73fc4a0145b6cb43dc4124fd1b2922b82d5ad35915ceb5200ec3b8181212eff7da19640b66758bed060d4eb8ec14a
║  07cfc58ca3205cebd1ba70a6cbfe57bf614827691a62e1bcbf6b4a249801c5f9b223db90ed1192ffaba53cae6c1e10a74f7c0daf67971afb6929a9673f2aa9fc
║  4e00492b4610d2b34423d2af74d9ad8bac2994a9562f9c34e171aa54cb810d69d3a0e7b2282be45424acda6b1d72489934e77e426e46e683c3c9ac9cc57feea1
║  d5fc1cead47b78971417a1fffd36a44f0f736c9e32045ab9a3374ca7a7eb626151b361903288cc8eaac0410d908e71e6b19d86f440b94a96a21381d162fecd42
║  8d5c6920f7b836af512a729588a9259ebb9aafcd9788f1126146532124fe10299a4677e7e9bbf612e3b7388531c5b521587e8eea6cabf1ab515236f6346e3a60
║  d5f0d881e235d5f23159939b94d583aee84d1ae4d3f1181a8b8d3816e01f05fa4b18c20bffdcf2aa7258fb1371ed1f9962451c617053ae9fa52b2742e3e7862a
║  9d07e97113ce01dfc00fa0bd86641fe369bb72867327172b5dd4302716b46375130d60ac79a9e7ac65aa8c36d80c98b67a3cbbe47bc5c92193f7eb62f210ce6c
║  f77dd0778418879f3094a2f12d5f607cc41d765ad680f2d8acb3de3b0b77b99ec9dbd0f1226fd4a21697e51a6370f94fbb1320db6ae20161893348bd137fea56
║  f27aac4e60cb4953607d469f6845a58df2a6220735ce110d2977346f827561c1cb844ddccd8440ca97336c1939c6460d006f6c9b0dcd840c471619e9f94b47a2
║  2dad9f81c87a3edc1802ce2bce6ab73a43915c8bbeb108a3625585680b51e33700d85ce68a31fd8196e1e41e54d8e73e5bb463f2d0eeeefbf2eb24f75df62fd4
║  e73c294cc37ad1e462fb1205a5563f3aa6b594eaea60226f07ec422196b68ffa152ff8e5abf722618abeea4c860b44a7e7b434a9d847f4e37f34e9f602b96638
║  9b8059490e1295dbbe337cab806dc418a500963c9351cd287960e07e7fa6b18b752daa82c7d69ee636e7bb50b5b89fdee0f98ea33fbc8c367a9cb0b51b7717a8
║  21f2b142d10cc117a4c294eebf77ac9e7f21065a57c15b71b0adf36fbc6db3ef39c62d72d46873b55ea089d7b005668b7d0a6a5f3af2ded317154237a6cf9366
║  59b311d55ae957f883aad390895e9ca1c3b955f0d566edf75071f247eeaa01fc3c77e8d52ea46c1a520e7daf25047f7b31104535c578a6f0bc587b9a372f8396
║  6917bcf8fcad468bb72b3e68e0301a64e64d7d3faa536c5654553557f8a9814e39aa5a2bfdb57cf6790cd6d6881077e990c9e3531a4c3eefbe7bcd210d1954f6
║  fe655d31dfbaa27e80f7f8790bbcb05a840cff812a536ee01f67ca40842b9a77b77620b19ac3cd2391cb79bb1e8fff6ed5a302f6d4005accce53583534fb0e97
║  0552bb69c49fc3550f8a08e65f6ac1d8e76ce807f9429411c2516821161ce507225d9dd021e4377021f7efeead26952fcd4d8376f702ecceb9664c402f908c19
║  0d32409fe8f50325abf10819333743659dd6e6e9f9081a23355a6a839dce1c3e657384b20e419bc7041d2343494e869194acadb6ca46516276c4000000000000
║  0000000000000000000000060a151e2428353a
╚═══ 1 ═══╝
*)
