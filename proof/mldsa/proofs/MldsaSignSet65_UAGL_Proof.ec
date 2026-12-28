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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  cfdb2a8cc46c8b6a1a29b693d721597015f1dbf0796b8bf2e610fa6d62845f11fea4e84885282214d0dd3fcdfaccb2ded47e2513b0552eea57b915459d369d01
║
║  b7006b298578f146588cadf53351835c05e1348a248f77f66b9a1f598414aba83d769d76a1268654b1609ea08e045554cd252c4a82ddaa134eabd993efda0c03
║  7cfa66e8f585e94f7d75df067f39bbae808fb41c00aa7d9f8ff96cf734347a5021c90e3aa1cb619aa818af9f813dc5a22d5f7c5073b96504a5fa0a414b98f47b
║  5ec7217c76b0418c97986c27ba93bb43bd0fd1d9e371593e62ea4e6a340ce9e763ea7e9e26ffa5fb9a19953ed8a746e642ac3f01bcdcf9e200661294603e6c1b
║  f391eabfefc156e4bb1612f66dfae2da5be2b31f2e078def67c9b6d2446d5ba67e157c987f71dfa9cca86c135920d92df2f7650f1eec41378270a6a764154537
║  9c7dc1d0d235260ca53c60b7124ffd68a8604f9911bcf15c5c69b296760e146a30861dab967008566642e48e5f3a45fd8f23766d7c2bf0915f6902afe819df3f
║  f4e483db51126db396890510f6df45644abe116a8ca65cf7aba0f88d36d3fbea0af22f4378b978119427564526fb3f36af25c5c98a20531cbc3a1e9e749673e4
║  553e337202e7a4f2c5037bea5472ad0fc255e6acc6f8586cd83040d3e05b3df4a18cdcd0ca2684ac1f94123a20899232247c579cee60e03314921d66fa6c3454
║  05cda5cc69cb907c2028c78c985a1602a445c4606e04e4c156d12fc4654f8139f4d9d2c4265934e0a83ff330bbfb3adf47a58745ab12cee4054cde65cb997dc8
║  9da762f0d8912243fa950dfebb1a826d9f5b7dd917148671a12a042213eaa2879132aa575472679ac94bdd2b7afbcf55da700a566e6326d0a1b6a3c689bc953b
║  397dbc56fe630bd0ecc010c5eba5f01904a2de6c5772f04c3bbec3d62fb44105b64325d99c9b1c27df22dbbd4df3465b0682559bef607e7ade6f0180f951de4c
║  3876cefd05a602e48a6601d7c4068f31695638ff9fbb2b4530da861e52d463f35a9627cfed5a59382837b8d4420cba8e88bd3376adde39715442ff3cb8263b10
║  16f7d87cdeb000d049c5957e9e42aeec3a479e6a117b9f529ba8a2551a6d03093641184ebcd390a4e911d5a93d352736d039b87c0b40fe081ff7beeb0b06530e
║  fec3c3244dc2965cd77f3728770c2c0a693a5f1ab652ba93f09144b6c7ca007e2debf86f312859285c03b8449d67522b3db2f7892ec6ed67eda82168708668a1
║  a1dd041df292ed7adcbd8424580a7569579f1e89691a2fa4e40c9987e669186383d6c2673ff23227fbf75959f985bbbcf1f8ee9cd8b364375c52d2e818df4e92
║  429447f545d6ffe59a35267c2b963573673e5ee03ddb31a0668995ddeb236d414d57fa61938f78a74c3e9380b47c6e8428bfd8720a0efd4c5318f950ef20d9f3
║  b5931f6e4b097f53530342bafe34753df50eb81e81e6cdadf73cb701f9b05d38d674ec33270c19bc92c30a831a29838d3dfffe878fb75776af550f054f1eb5b7
║  0ebb40c04a218bace18db41ca3b76bcb570e59345efcd2940305660d40d2f72bb7a6868255744250b3fee9cdced0bb7bc904f9c43666c372b78e15de59825670
║  a8e70fb51c889ddb574f4e93db7b4c5af3555a48ca817d0af1cea698a9d1ff2acf3d43a3c2625341d187e01caf030aaf9954a614a2f3e2a11bd0504f78e1aedb
║  8e81b0d1cfd8425bd4a122fa713906b3c7189205f9cbbe38f86723010e9e329fb79dceb1afbf4793ec8ebddbcf2ad33452a962e888e169697a8a84cf61baad7f
║  2a58cc0ffa40f6cb966d00f4d4a2fdee9e87e99b1ff56bc240280fe4099c405257a47a89ebc3ba29c33fda653c326563c5e5d9553a54622142e98a652bace315
║  1fa1b15d26afdb717aec7a110debc154799c1576fd5cc71b25c5649ebe9da465c9e503806d055ee79504750e3472d03418c31fcfb790be12d0a1e529494dd3f1
║  7573689280edfc2f1c2557d75bfe1943f8affbfc61c223a73681fd23f3aa1f97650bea35b3037a725427fc3159a885f89bc27020ebe6c4bc1ac4ad1d27175393
║  9bafb8f13ad24bab1fe74ef69de008f4e7ffb78977cc566239164daf35007aa644097b047e1a4a2d566ec12ac915cf267270cb18b4a0add41059abb7943a1997
║  2d967bea56076b381eafdb785b0e5f000d065999b49525116be0f52ac2b3bddfe0a08a3c00f785acc6938ef75886d83978773c45c6b317d0c23f9d2a18573135
║  e480f219283113e79e9f25fabecc4790e51e1fc4b5c1cbaacd6e14818371dab4eabcb96a99c312486d30fdb98192d3394b31e6b2aa484e803d9b5047c31c514d
║  f26aabb451deeaabbc64b20f5bfb344351a9f907318a98b43c20fb1b61f8531e7b2ed8115cfd2b62864a009d7a2d78b9cd95f4539abaf8072b56f668167aba13
║  4a75eb82532acad652791b39d112f813cf77b773ea85d507b0437c14d35e9ac8d4299b2779fbd00118f6950c018f5cfc3ccc9f5866fa2bcfcfc0c7602dfc1f46
║  bf127ff31a8ac559f0dc5e292c64e79d8a90e7b2e9dda746383cbb84b13c271363dea5c92fe96138df89974963a053bbdd3f3dd01a2a1e30d518f66e6b06b06b
║  4d9fee4f3abde6a888f94f59ffd8b042e97cd42d2da64cc19a753b95f4f8e487213438d2262706dd6a5bd8f9896784e00663f374871a071378b808ba2183b6a5
║  88155f1af9363c3829399d22380729e7b158edafc695094e5ec3c4d54be97ac0d4d2a4384e6fad185580cde51ca66a1c4cad42f8a5a97d38df2c331f019a1329
║  68a579d28c56b72c5cdd97a9387f767966765030d8a17fff291e39fe7af95ee653cc6a6a4670e661ed47184fecffc68948d6d2dc3e828e28a9d07f4aa4a54810
║  01ce56b4346aad87a5198d8e52aeef72fbbcdb6115d453c8d05783800db6c70d7c13bfee4255d59d8ef03b8595b04efa3a644d4b5f6c4bebca8f2b697fb8b7d1
║  129b2de407337ee25497f0fc0c375653d5f12861eea3957595b9825d472f948899e847438eb336810f87aa1f7f6af56c72f53565d0f9a8df4c414f5e2f65f70e
║  7507080190dfb6e81408d5fb3cc81464a9c3911fb85072fdd1ed57f201f8a3f8b73f47ec55ec6c7fdd60746b550d9eea6f3208357cc19417934251d96cb9faaa
║  92bc495063b121454e263bbee9a0bf2bc1ea547d59889d40286b78f1347f0f8c30007b2b7f42f1b8e076cc2178290bb56d86913276c7e9c03710a6771a25f408
║  1a2558042bd9a988acdd77e042a4ff58c1400fb8d3b4e4fba3903bbe355a99f4589918f954a49d83ed15f9dca9b9b0364bd9f9b53eb7f5ba5b1ad0ebfd53071a
║  15487610a3d730a17558c8aeb881d16f252df9c010ed771d609a23a3505bb4943f3eca3a7bcde256e2dd6ac080f628a9d0dc939af3e2d61bf496901cb9706ca5
║  16a1929d65fdb314a03386350922616c8a4a4385797c43144fbcbb1a10566cc35529f3e3f6699a52c221c547ad7cb8d45438f05f5b8971f26f0eb99ae9836239
║  ee34c0ce44edcf72ff79eb5c5efc549eb7e471f164359465a9eedfcc414f676bf31802ca516c57580dbadf3dab7b7cb2761ad0b25d27bf98a3e37d6ba92c577c
║  455383657a27a97c43b1064003956d6ed92e4cb7624e1abcdf32038309dbe927e08e725531d22d80cd466664cc0b3c1d50b8032367f99792912127f7ed7a819e
║  a96954b8c0b35d124c360f79aed4aadb8f35e79b0e6e22d7930ca1d4bee73b5fca32af92ceb5456a71b21e30caa3efa12652ed5fd209168c7dbb87fb34b574ad
║  d3d4e2684c0dfdf1268e1fe96393dc2516f0d6c17686f1eb9380f408de1516a8d2cb9e07f75cdac2acd5684172ea6b996ae800e84a12c902b0b377c72071f319
║  ab62855a3b9c8e330c820c3aa26205e29a56b70145e664aa52ea6b982d11993a01e6f4f46d4603d72ffd3bf2cd2bfdca16ef023d9b9f0575dadd926ae78c7f9f
║  11b58c0e30eb5a36a30abd3c809d001aa5c8cdf20f160e66e2e318b7945b92a3dfc834f7d1499ccf295363a070cd174bd6c810dcbe89fce56c943adb26eaa334
║  ea65a9b73ddb6864c6cb3416e922ea9f5f8114edafd5962a21faf58e1a9299c356cdb800ba26ff94b7d2476af30fa59ffef2aa33411dd94e7e4260afa4f84049
║  12f77df274eb28066643c790816dc95d49bbb05cc85fd410040c5c936f9d97ac3376ff33ed8cb8c6949d4e82921d732151805d8392db7f12ea79c4c93a8ede72
║  bb91cc4af2e6ac4eba876cdc0a7b779649f8035031838cf4044141b4ca25ec521a2f451612545113cf194dea44952498712d1e806959be970a99068cba0b608e
║  e6d201722e930a3e76c7c7bb13f106bea85f14615e230f1dd54e0c6f92fc6768c65c92b944e1df3b3f286df1823d0e0e7c5d9281e41b7356f860f539ad5bec8b
║  d4cfe4e4e96b09d648970a593ff3c700bffe8f1546f0a9bc7aebe1d68b9f3a05a8eaa9781653b77aea151f6316ffd109cb980a0b65a93375ccef2a984c8085a2
║  2e24ebb9e8ba1eb2f4f3e0ae341ab26a9313c9cccd367f04c0b038ccebc3a31d82e583f2a48e8fb79ca3893f986b4f61c92efd370e70dc29302eaa5f6ecdc7c0
║  e51c3562534e6b52435b743bf8ab0ac8eb0f2fa889c5f8d4ab39469ba4bb50e28aed6c612f9ae5a38a70620ebde4664c9310820b6a5aefeee88ea2ab9a38aba5
║  015576fdf8e6c9613aa68a332669c5b8bb7e07c1261232ce8deb688e732cf0bbbcb32fdad97de2abe7def5500f250f96803bec6aaa41073ee777939f56d5747c
║  d9ac7e89285dc0459a58d562945a9a9ecb0fb65bc4d2d609ee2a4803261d055a9fcd52c852b4bebd0821840446c77128222ce1db723a192848a4efb564b8fa90
║  bda01cbf312fb12bd2d08cab28d01b4082a5e5418997a5fc6390baf3710b034c8b7a58274c318138a581114f170a78ec9cc000d949a09bd734f38609cd666c92
║  11a7a2a0310c21dde6f215639c7f8cdfa634f20e99aa5b0d3169d0bc3834207c0601faf7f8185dfb4944289b62ccda45fbe03cd6f1a40a79e7b83249864969e8
║  bc131d86854dc95471be14495d0626263fa4a6e11a4e9e1b38dde94f16f44548f6edf00c8772402eea885ca22169ad16e57025c0ed2938774c6fafe22c85fe0c
║  9db389c19fa28fd01bd47f3e9d92a1882363f20a4d7dc5ef86ebe1009973d1367a3f50e45abb5ff168e0f39cf2f64da4549fb88513f8d8b6a613905057968ccb
║  fd7a2a8b3cf7f05a9cd2233e6e9d06c2edd352b9db70fbe89cda144eb53a49b1a7707b5cfb6ad0ccc88ec2243ff2ba4261a66abe21663d98434c0dc75d59a3ee
║  61bd56eef11e3ec2559937346aa97cf53904dabc3f53c28987478b882a34f88615c17371b29adaf312b2a5b688996d7d1ba65171cf4b2075c4a1fa70a462c32f
║  abef9b8844e67259dad6236d7803abd547bb4a724bf645c18cb012f8bf564908aed8ccd2a41079154909a943f5699192635346a7b48d495f424a5ea9a0a44403
║  d39e13c8acae3610786e3a03ffe5d04b380df26132abf0ef217b0bb5d92efb09228551c03d890f5beeb970ebbeeb447d594573f572b55c5e9229eaa552eb7d88
║  93bbc30d325616707137b803c0c56a46b2e74fde5f25ba3df6dfe684c3b69f4e5155075bffd7ce0e2575ae831276ebcd4dbf2803da00d65d1f259d0031c341ca
║  030c77bb66929bb011bd218158c60f3ad8ddb1274d9a68bae47de119da47208313d374c3210b6b52431a4c6af88ff5daffaf00a0df867320191b04f1407cda9a
║  464c5180b94971d2a6ced8bff2ffe46386c447152acf89b93b7de0f1be0ad362f93633e4713f075fa66f43ed6055c4e530326df61d51371764c5d8ebd3654ce0
║  70c6810149607ed45779c119bb50a9cce71f293a208ca63a3b80a09d190bddf4856dbadd69f566872d505cb6fab8a714ed6ad51cfae85420d2481c256788677f
║  7a34006321958749e5baacf9b2c27df61eb204df929b453ec048626838534140f54c1d11b8be19c249b4a7d1f3c4ab139a5491cf9382b1de038983cb4b17c1e9
║  77a5f44edfd9047b548c0edaf671289cad317636ccf62822f62faf70e9acbaeb764271dd1ac7e6dd9a48d41b418a549ebb965488d8217e3b1d28fc8d92db35e1
║  73712a241298306fb9013e5ebf9fab08cd6e14cb08889502dd8bb122bbae98bfd306384948eb3ec9e079e007ea2e95581c4e3626617fa5510307ee055b771395
║  72eaf55c8fdbdae872df0b4974c63635c34b51a24fced57828fc9ef9ed32b5c7788dec8057ff42b5b3ded429ee30f7849874d5cfb3ce3569159bf386631cce0f
║  171c5fe339bd582ae69e82eefd0e7e093195a4bd72d052b2be830435050d550bd4577777e4214b8301df1a6a954826ca9769e228251be42cb02f793ffddecdc5
║  5956d22b8a2de780bced19794954eea28cf2e824e7897b0b19676c073f24972d66fff526d562327c725147d0309b27d892028ffb81d51d9d71a9be95e8d47a02
║  1c6191c1c90747020d1527383d6e708e9a9dcee70b547aa1327c9fb5db01273b4b4c52bebfd4e3e5eb19324b578296a3afc1c95b62777c9b0000000000000000
║  0000000000000000000000050714181d293338
╚═══ 1 ═══╝
*)
