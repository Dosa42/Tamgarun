(*
UAGL ─ MldsaSignSet87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The signing function of ML-DSA-87 up to the first attempt.                 *)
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof Mldsa87Sign_UAGL.

(* ------------------------------------------------------------------------- *)
(* s1, s2 and t0 of the key, in the NTT domain                                *)

equiv setA_87 (_sig _sk _rn fp _sp : W64.t) (k : MLDSA87.BytesSK.t) (m0 : global_mem_t) :
  S87.setA ~ Skip.f :
    S87.v_sk{1} = _sk /\ UStack.v_sp{1} = _sp /\ fp = u_sub _sp (W64.of_int 96) /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k
    ==>
    S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB).
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_s1 := at_s1_87 g1.
have e_s2 := at_s2_87 g1.
have e_t0 := at_t0_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(bA_87 + 57344, 23552)] (bA_87 + 57344) 23552 by move=> y hy; rewrite /outs /= /#.
proc.
seq 9 0 : (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k).
+ by auto => &1 &2 [#] -> -> -> -> hs _ hk /=; rewrite hs hk.
seq 2 0 : (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (lv_87 (gS1_87 k)) (-5) 5).
+ while{1} (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
      to_uint S87.v_i{1} <= 7 /\
          vr Glob.mem{1} (bA_87 + 57344) (to_uint S87.v_i{1}) (lv_87 (gS1_87 k)) (-5) 5) (7 - to_uint S87.v_i{1});
          last first.
  + auto => &1 &2 [#] -> -> -> hs hL h_sk /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sk.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_sk hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (ueta_w_87 (bA_87 + 57344 + 1024 * to_uint i0) (to_uint _sk + (128 + 96 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> -> hs hL h_sk hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S87.v_i{hr} 128 96 _ _ _; 1..3: smt().
  have hx := lea_ix _sk S87.v_i{hr} 128 96 4896 _ _ _ _ _; 1..5: smt().
  have ha := hv a__sign_s1 S87.v_i{hr} 57344 7 e_s1 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sk); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (us1_87 Glob.mem{hr} (to_uint _sk) k (to_uint S87.v_i{hr}) h_sk) 1:/# =>
      hh; apply (reps_w _ _ _ _ _ _ hh)].
seq 2 0 : (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (lv_87 (gS1_87 k)) (-5) 5 /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (kv_87 (gS2_87 k)) (-5) 5).
+ while{1} (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (lv_87 (gS1_87 k)) (-5) 5 /\
      to_uint S87.v_i{1} <= 8 /\
          vr Glob.mem{1} (bA_87 + 64512) (to_uint S87.v_i{1}) (kv_87 (gS2_87 k)) (-5) 5) (8 - to_uint S87.v_i{1});
          last first.
  + auto => &1 &2 [#] -> -> -> hs hL h_sk h_r1 /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sk.
      split; first by apply h_r1.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_sk g_r1 hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (ueta_w_87 (bA_87 + 64512 + 1024 * to_uint i0) (to_uint _sk + (800 + 96 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> -> hs hL h_sk h_r1 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S87.v_i{hr} 800 96 _ _ _; 1..3: smt().
  have hx := lea_ix _sk S87.v_i{hr} 800 96 4896 _ _ _ _ _; 1..5: smt().
  have ha := hv a__sign_s2 S87.v_i{hr} 64512 8 e_s2 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sk); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r1); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (us2_87 Glob.mem{hr} (to_uint _sk) k (to_uint S87.v_i{hr}) h_sk) 1:/# =>
      hh; apply (reps_w _ _ _ _ _ _ hh)].
seq 2 0 : (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (lv_87 (gS1_87 k)) (-5) 5 /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (kv_87 (gS2_87 k)) (-5) 5 /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (kv_87 (gT0_87 k)) (-4096) 4096).
+ while{1} (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (lv_87 (gS1_87 k)) (-5) 5 /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (kv_87 (gS2_87 k)) (-5) 5 /\
      to_uint S87.v_i{1} <= 8 /\
          vr Glob.mem{1} (bA_87 + 72704) (to_uint S87.v_i{1}) (kv_87 (gT0_87 k)) (-4096) 4096) (8 - to_uint S87.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> hs hL h_sk h_r1 h_r2 /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sk.
      split; first by apply h_r1.
      split; first by apply h_r2.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_sk g_r1 g_r2 hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (ut0_w_87 (bA_87 + 72704 + 1024 * to_uint i0) (to_uint _sk + (1568 + 416 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> -> hs hL h_sk h_r1 h_r2 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S87.v_i{hr} 1568 416 _ _ _; 1..3: smt().
  have hx := lea_ix _sk S87.v_i{hr} 1568 416 4896 _ _ _ _ _; 1..5: smt().
  have ha := hv a__sign_t0 S87.v_i{hr} 72704 8 e_t0 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sk); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r2); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (ut0_87 Glob.mem{hr} (to_uint _sk) k (to_uint S87.v_i{hr}) h_sk) 1:/# =>
      hh; apply (reps_w _ _ _ _ _ _ hh)].
seq 1 0 : (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (kv_87 (gS2_87 k)) (-5) 5 /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (kv_87 (gT0_87 k)) (-4096) 4096).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttl_w_87 (bA_87 + 57344) (lv_87 (gS1_87 k)) 5 m1).
  auto => &1 &2 [#] <- -> -> -> hs hL h_r1 h_r2 h_r3 /=.
  rewrite e_s1 hs ?h_r1 ?h_r2 ?h_r3 /=; split; first by do ! split; try apply h_r1; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply h.
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r2); smt().
  by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r3); smt().
seq 1 0 : (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (kv_87 (gT0_87 k)) (-4096) 4096).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttk_w_87 (bA_87 + 64512) (kv_87 (gS2_87 k)) 5 m1).
  auto => &1 &2 [#] <- -> -> -> hs hL h_h1 h_r2 h_r3 /=.
  rewrite e_s2 hs ?h_h1 ?h_r2 ?h_r3 /=; split; first by do ! split; try apply h_r2; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h1); smt().
  split; first by apply h.
  by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r3); smt().
seq 1 0 : (S87.v_sk{1} = _sk /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 57344, 23552)] /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttk_w_87 (bA_87 + 72704) (kv_87 (gT0_87 k)) 4096 m1).
  auto => &1 &2 [#] <- -> -> -> hs hL h_h1 h_h2 h_r3 /=.
  rewrite e_t0 hs ?h_h1 ?h_h2 ?h_r3 /=; split; first by do ! split; try apply h_r3; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h2); smt().
  by apply h.
by skip => &1 &2 [#] *; do ! split => //.
qed.

(* ------------------------------------------------------------------------- *)
(* the matrix                                                                 *)

equiv setB_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (m0 : global_mem_t) :
  S87.setB ~ Skip.f :
    S87.v_sk{1} = _sk /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k
    ==>
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87, 57344); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} bA_87 56 (vA_s_87 k) 0 8380416.
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(bA_87, 57344); (to_uint fp - 1360, 1360)] bA_87 57344 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_87, 57344); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S87.v_sk{1} = _sk /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87, 57344); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 32 = MLDSA87.Bytes32.to_list (skD_87 k).`1 /\ S87.v_r{1} = W64.zero).
+ by auto => &1 &2 [#] -> -> -> hs hk /=; rewrite hs (rho_87 _ _ _ hk).
while{1} (S87.v_sk{1} = _sk /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87, 57344); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 32 = MLDSA87.Bytes32.to_list (skD_87 k).`1 /\
    to_uint S87.v_r{1} <= 8 /\
        vr Glob.mem{1} bA_87 (to_uint S87.v_r{1} * 7) (vA_s_87 k) 0 8380416) (8 - to_uint S87.v_r{1}); last first.
+ auto => &1 &2 [#] -> -> hs hL h_rh -> /=; rewrite hs /=; split.
  + split; first by apply hL.
    split; first by apply h_rh.
    by apply vr0.
  move=> mem r safe sp'; split; first by move=> hh h; rewrite ltc // /#.
  move=> hn [#] -> -> gL g_rh hi hvr; have e : to_uint r = 8 by move: hn; rewrite ltc // /#.
  by move: hvr; rewrite e /= => hvr; do ! split.
move=> _ z; wp; while (S87.v_sk = _sk /\ UStack.v_sp = fp /\ UGhost.safe /\
    frL m0 Glob.mem [(bA_87, 57344); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem (to_uint _sk) 32 = MLDSA87.Bytes32.to_list (skD_87 k).`1 /\
    to_uint S87.v_r < 8 /\ 8 - to_uint S87.v_r = z /\ to_uint S87.v_i <= 7 /\
    vr Glob.mem bA_87 (to_uint S87.v_r * 7 + to_uint S87.v_i) (vA_s_87 k) 0 8380416) (7 - to_uint S87.v_i); last first.
+ auto => &hr [#] -> -> hs hL h_rh hr hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_r{hr}; have hr' : to_uint S87.v_r{hr} < 8 by move: hlt; rewrite ltc // /#.
  have er : to_uint (u_add S87.v_r{hr} W64.one) = to_uint S87.v_r{hr} + 1 by rewrite uaddc // /#.
  rewrite hs hr' hz /=; split.
  + split; first by apply hL.
    by split; [apply h_rh | apply hvr].
  move=> mem c safe sp'; split; first by move=> hh h; rewrite ltc // /#.
  move=> hn [#] -> -> gL g_rh hc hvc; have e : to_uint c = 7 by move: hn; rewrite ltc // /#.
  rewrite er; move: hvc; rewrite e (_ : (to_uint S87.v_r{hr} + 1) * 7 = to_uint S87.v_r{hr} * 7 + 7) 1:/# => hvc.
  by do ! split => //; smt().
move=> z2; wp; exists* Glob.mem, S87.v_r, S87.v_i; elim* => m1 r0 i0.
call (unis_w_87 (bA_87 + 1024 * (to_uint r0 * 7 + to_uint i0)) (to_uint _sk) (to_uint r0) (to_uint i0) k fp m1).
auto => &hr [#] -> -> -> -> -> hs hL h_rh hr hz hc hvr hlt hz2 /=.
have h0 := W64.to_uint_cmp S87.v_r{hr}; have h1 := W64.to_uint_cmp S87.v_i{hr}.
have hc' : to_uint S87.v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
have [i1 [i2 i3]] := idx_rc S87.v_r{hr} S87.v_i{hr} 7 _ _ _; 1..3: smt().
have ha := hv a__sign_A (u_add (u_mul S87.v_r{hr} (W64.of_int 7)) S87.v_i{hr}) 0 56 _ _ _ _ _; 1..5: smt().
rewrite ?i3 nonce_rc 1,2:/# ha i1 lea80 //= hs h_rh /disjN /=; split; first by smt().
move=> _ mem safe sp' [#] hr1 hf -> -> /=.
have ec : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
rewrite ec hz; split; last by smt().
split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cS);
    smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rh); smt().
do 3! (split; first by smt()).
rewrite addzA; apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf) => //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* rho'' and the counters                                                     *)

equiv setC_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  S87.setC ~ Skip.f :
    S87.v_sk{1} = _sk /\ S87.v_rnd{1} = _rn /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
    bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\ bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u
    ==>
    S87.v_kappa{1} = W64.zero /\ S87.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_87 + 160832, 64); (bA_87 + 163008, 128); (bA_87 + 163840, 48);
        (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    bytes Glob.mem{1} (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r).
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_mu := at_mu_87 g1.
have e_rp := at_rp_87 g1.
have e_kr := at_kr_87 g1.
have e_n1 := at_n1_87 g1.
have e_n2 := at_n2_87 g1.
have e_n3 := at_n3_87 g1.
have e_n4 := at_n4_87 g1.
have e_n5 := at_n5_87 g1.
have e_n6 := at_n6_87 g1.
have cR : cov [(bA_87 + 160832, 64); (bA_87 + 163008, 128); (bA_87 + 163840, 48);
    (to_uint fp - 1360, 1360)] (bA_87 + 160832) 64 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_87 + 160832, 64); (bA_87 + 163008, 128); (bA_87 + 163840, 48);
    (to_uint fp - 1360, 1360)] (bA_87 + 163840) 48 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_87 + 160832, 64); (bA_87 + 163008, 128); (bA_87 + 163840, 48);
    (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
have l1 : to_uint (u_lea8 a__sign_K_rnd_mu (W64.of_int 32)) = bA_87 + 163008 + 32 by rewrite lea8_at ?e_kr //= /#.
have l2 : to_uint (u_lea8 a__sign_K_rnd_mu (W64.of_int 64)) = bA_87 + 163008 + 64 by rewrite lea8_at ?e_kr //= /#.
have l3 : to_uint (u_lea8 _sk (W64.of_int 32)) = to_uint _sk + 32 by rewrite lea8_at //= /#.
proc.
seq 8 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 160832, 64); (bA_87 + 163008, 128);
    (bA_87 + 163840, 48); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 163008) 128 = MLDSA87.Bytes32.to_list (skD_87 k).`2 ++ MLDSA87.Bytes32.to_list r ++
        MLDSA87.Bytes64.to_list u /\
    bytes Glob.mem{1} (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u).
+ auto => &1 &2 [#] -> -> -> -> hs hk hr hu /=.
  rewrite hs !lea80 l1 l2 l3 e_kr /=.
  have := cat3 m0 (bA_87 + 163008) (to_uint _sk + 32) (to_uint _rn) (to_uint a__sign_mu) 32 32 64 _ _ _ _ _ _ => //=;
    1..3: by rewrite ?e_mu /disjN /#.
  move=> [e hf]; split; first by apply (frL_F _ m0 _ _ _ _ (frL0 m0 _) hf) => y hy; rewrite /outs /= /#.
  split; first by rewrite e (kk_87 _ _ _ hk) hr e_mu hu.
  by rewrite (bytes_frame m0 _ _ _ _ _ hf) // /disjN /#.
seq 3 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 160832, 64); (bA_87 + 163008, 128);
    (bA_87 + 163840, 48); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    bytes Glob.mem{1} (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r)).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 a__sign_rho_pp W64.zero) (u_lea8 a__sign_K_rnd_mu W64.zero) fp 64 128 m1).
  auto => &1 &2 [#] <- -> hs hL h_kr h_mu /=.
  rewrite hs !lea80 e_rp e_kr /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cR);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_mu); smt().
  rewrite /gR_87 /MLDSA87.H_rhopp /MLDSA87.rnd_to_list -h_kr MLDSA87.Bytes64.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
auto => &1 &2 [#] -> hs hL h_mu h_rp /=; rewrite hs e_n1 e_n2 e_n3 e_n4 e_n5 e_n6 /=.
have [mm [em hf]] : exists m', m' =
    storeW64 (storeW64 (storeW64 (storeW64 (storeW64 (storeW64 Glob.mem{1} (bA_87 + 163840) W64.zero) (bA_87 + 163848) W64.zero)
      (bA_87 + 163856) W64.zero) (bA_87 + 163864) W64.zero) (bA_87 + 163872) W64.zero) (bA_87 + 163880) W64.zero /\
    frameN Glob.mem{1} m' (bA_87 + 163840) 48.
+ exists (
    storeW64 (storeW64 (storeW64 (storeW64 (storeW64 (storeW64 Glob.mem{1} (bA_87 + 163840) W64.zero) (bA_87 + 163848) W64.zero)
      (bA_87 + 163856) W64.zero) (bA_87 + 163864) W64.zero) (bA_87 + 163872) W64.zero) (bA_87 + 163880) W64.zero);
          split => //.
  by do 6! (apply fr_store64; [smt() | smt() | ]); apply fr_refl.
rewrite -em; split; first by apply (frL_F _ Glob.mem{1} mm _ _ _ hL hf cN).
split; first by apply (by_out Glob.mem{1} mm _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_mu); smt().
by apply (by_out Glob.mem{1} mm _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rp); smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignSet87_UAGL_Proof.ec ◇
║  kapsam ─ 24080 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ff58e76078ceffddafb75b5e0bf0973b2bccb062a9d5306f469db95999d1a68130e1201ea18b29081a0a98a912b93e27e1b7fe92ffa4f9ac0ce51f163819e001
║
║  572a9013abff35a65c605982dec7afe57be77f29bff579d5215944846a08f65e57853713e0684011fa633acd4c04869237e78ba406050a4af93952d8577268b6
║  4f52f6adb3926f14b57d686b06593286b3af5a6015a459ee8a3465666becdcfc10ddda540706e9af79936d4c333ac4cef03334aba97903544e35c04751ad64c1
║  9b3ce0cd8cf9027aeaf0dbaafc9fc3ffd80c1cdd2db7a4955fd6c0d4a113e0c87faf1c94c859ce4d0689904306a51805be3441e0cda58845333ae32afba39818
║  76922ca72e7867e85514fd5e48840fb295794d827d9e01a91d19b577a1a2c0bc2b66c2a42d61fc3d2a8b96a326503a9ce5c1c896be99599475cb4ca2d3850c11
║  49d04d733be0a84b0ad35efd0a0dfc4476ab29e4b8716e9adff5211c00a27e4451db8a3ed89930d07bd6bd280bfb267d16f7e037709e90f57c98480fc7e62407
║  366d533f1c3549a68747549073531a019184fd3535b052dc0ee214d58a53b332955cf68a32c4f2c34314fcfba03548083917674a0d961041acad4830bd60fa4c
║  81536cb399577fe8c0e9a38ad1ecb39e7b48f6a02ec4a07393c429b64a6b8a0a880bede7dad70472872f984c7738814c71d44a8751d9914f35d647ac95ff403e
║  9d8d8076ef0350a1144cfa98a489c201538bbf2d2c562a7d9307852aaf6a13a45aa31982c099df2d05b27504372f85c3cdc7dff99bf3b988ebfa2285666a73a1
║  73807613baa813c6d4b989dc3e0b6247d5da8c6c7e09506cfdcef5bbee69976010b59a68e96bce9fa0c45e0ab60b6332555446cf13b56a4987cca0b2403e00a0
║  596569e495b5883ef2526a56ad0bcb2195ce6f088be3b758888f677c86ca723e7e2c97ade7d54d21064cd398f391e755d6eb27d657d7007a546f122e17c42993
║  5cd9743dc607940eb631a3e627490dc3523e760aa450e453194ee939acb998c2cdbbde69a4b0abc84f6b4545401ed348ca057d213c76c8d0254eeec0bf90624f
║  6cf0dbe41b195c4178f06fe52e52c0de2b157ee3afa3be0f2bb7695b0ab1ec0aa075800cea300979ed896d77b113c7b3de0797588747470d83c476e39764fb48
║  f99e6c35bc660d8159c69819affff73408177b86a0e517d1d1fcae56e8c15f3dd37a1e2408f9aade0de7f4f1441019f69e0453f5953357322467beaceb3db412
║  918e545a8d266a9edd7d6b8d9800b07415d345151cfa078f3260bff06d79b10547d5a4daae9f7045b76d0ae8535fe15edee31c18672fa4304b2e0ae92bc4078f
║  86807249e3a37d196e964b62730500fbf964cc8b8940aca02e108e84301ea689955bb0dd11e2dc2fa572bb181a7fc22bd0491f47b9870d21c92d12aa5a442b82
║  907f2509c5a0a33cbded6a1f2cbe03ce1156c51f6915882f065f8103071fd7a23951e26808711af3fe884bca0b0989d72b26a55e87bb8192d6ef1bd4780ed6a3
║  8c57699a91b1d5aa770f48f2ca023d348e215a91260ed2e1879302e32e10b6ec7685b552468165b2a7a27f253492558ab14e2dac940b7ac969e4a0996320562a
║  d4ec51a41cadb0c051037bb9c4dcc32b2a97083f43d3d43e18b89cf471591a45aa2174a3cf9cd6e2af474a8f42b51e5f1b2586c35cc3cf5f148349ac13384d68
║  e4f9fd9c62831a312e4deecd6309710b0790b087bf97677a6246376ba575c97489729ee42748103b570d4cbe66627406a8e6459e6b2ed7cf4f2d6f4ef3ea6ef0
║  546f04ebf3219737ccf070e7775cb1906477106b106dbb9b83290b99071e629b29bfad233209be0e496afd4648ae397085ed27c2726864fccaab78db60ad5ef1
║  d233f1e72a0a1ad5086b42e2de6df1bad5695031577c70ee34db123e4b8d8093e56141a6eb1d4f19f13245fafa89930929c8cdaff486ee013cc7a719a5ed0df9
║  d6b26369196db79c3092485ee84e77b92271e79b14404bf63b29d249da75a0e65e6c647cee46048b1f8ee1cf465ae0b0c650dc667db27853bcbe4c8ae4ed0b2a
║  98d30b62c2b9d24cbcfc467506bad5dcb18001f12657110ffceb03ab0f36306a1bc2a33cbbdf639140f66d7fa2d74dd73fca607239b7a70f607a4437f1e9d0f8
║  2308b4afbd3e45f0eb1605c1ac6a46ef35fc15fd4b001c3c5cbf0bcefefaa23d8bae595e33831abf41fd1fb5dfc7e74c218104dcea4a954305b3d81b6d3991a3
║  b73dd9226308b7ed35f1dd8f54a78564a52d31c24b93100ea88835a3ad0bd0af80031741d583e2d2c8709b943de1ab24ef43c53ce08b9c3707c674c3d6577da7
║  e026baa00ba34e5a450f8417d1a4a6e05b77130617b0bc2b8346a0522609c7c5b3bdd911f122148d6e6b21edfbdc580b904dcf99ecc00e7963b4de5298cf9434
║  d6053ce9fcdb2b173ed5a33184bb45c9cc46b35ece694161e9d448fd85bd43844c0c528f4059f82854e40501d75a50188c908c0beda07850d172baaf2d68e313
║  f73b94197138ce56137414d705cfb785ff00395f542aca033130f0383fe0c27e54eaf029536237f921c9e55a4c0e3c7a21627b8ed1a9c0a7992a3428898393c0
║  9dd2de6331de508a1984d82b117279620100cb4403dc82bf40c5389b84d28a86869786381eb91e022c6ddf7130146d7deaee1e48f40f6fb123095db686f75ee1
║  1687a8eceb5ee04506aebbc7b0273cd67160adbf05a4ec5a067e5e660c562813ea5747d6047b3d8e164ad5450023b48d6e890db7612840fefb5ceadbfc7163e6
║  fef7dafb7bcfbfc59b6988701ff6ea23dc060fb3ad87a19e7d16f0842d16dc3c24e8b64c941c66150e7d9d00441d7c13bcfbab9c768d7b94efcc415b3c604b0c
║  16c1f44555983bf11ccd4b9461cf09e7da9ad5f427b06d7547546cf712f5510e43820d5b8170b72688ae5fec1e31956a25dd6962ecf6f50498f767f497ea3974
║  2ed0517990b8e037c752a01c4bd8203109f6232a1b4b019471c575a85625ce8f303a7778605336f00c7bd31b6eacef536e418393494e1a6d15c97352e9e963b4
║  e33014b0874fec9e19c2937eef9c2554b3b1d6e004c20a2144ea098275ece0121fd1284fdb0f8ff6c13362e0ca21cb07ebe1534c17de70646d22cd9a218ee589
║  1bfb4af7769a000afca9ec1e7c17d4ea18c86a629081d55d29f9a08c23d7e9d0efe28db03c966b17fb15c887a9eb503d71baa17748614d130931a51a9b1a5cd3
║  fe6c44c58c9c7f8bac8118cbc96cb006fad3bf5017e52bdbe307dac745b855dbeaf1dca007ad699f6964cf42326098067dc7263c358e38b90c32cda3dd8d8f63
║  748d60a7243d8194b1c3a75a6979dcac0e5d26bc18bb8bc32de38c83b17daa7af161d01c155328574136f3528688c61607c7db7415703ccdf83b8c1b65770ba5
║  d5b79d77d83ae358ddbf32f93e11fbaa2ea7c85f5ad1db093c607cc55f5f452fd7e50b6266ac2aa6f610f3ad24af86d3d743a6aaa3d44b0f7da66652338de288
║  c0ff1dcf2caaa1e7e076bca723ed008cb8d7decc31704cb2a8f1cf7de76aa5edb623966b7fe99f55bd201ba210c54cdc8aa0059003770f6363c745dd61bd9f8f
║  2d772ae83eba0bbc98a60ab444e7383d0594f7bfb2fbb73cb7c6b6d08946e0fe4bb8e79b960ad81e07e04dbd3c04ec8bf143b2eeb3ff47d9e0c64c741ee47193
║  394d831c403ce1e48e79b34f961d4d8fbd66cabd2275d9eeb7c4ae40a12afedbca292c4489a0f8fd05b46569a198fdcc33da3f53e868278191e921b01d00ae60
║  1c4b7c2ee2f2ab8d6ead4965785b1963da9a3a56b22c1d491cee2847f4908efb14449cb795deceb13856d7d8ac7f067e8ef043a25844d51437082da9e6aa9cea
║  e088698c897b66d3bf7f24fcfa7f9d648218d07f9c5a4e8909e4c472290cb60b605d61dfba4337d2b8c3c226a541598e8c773a270d7098125db8d9fc10a85423
║  463fc475fbdfb26dbced6a5a74375659868745c9ade0c5d6dbbf82bc14d7d85c6af5132bd604029a75308b8ebf40dbdd66dffca2e6de4052960e369857c55abf
║  a3601556643b0cdf6990a360c5e2ebf79349d23c2821a2d973c5a329c138bb289be33f6bffd3957a31212399478bd8eda9ba8c3a83009e834b1cb4c17e586282
║  67246f205dcbf58ec8448c59e6d50a81de67430229caa9cae9b404c7bede62873fa1b2dc1b76b47e04991676c1381180c671e13f45891250ff79f3bc0bb5b134
║  417988c419d289267983c4d45d05d4eef2978c283a6d38d4402c9132ef79aaf11f19171c2ee797eaf8c2e68f8c9e49328592f8869482f12901d735d0cb97736f
║  71b576a0f9456aac58f69155fb34864fc4a93d05436e2283df07169709f23c6b3e43c4685dadaa7acedf6f62cb19e5809c15c692d93a14810eec84794bc83fed
║  724221789e41c44ead361bb28d6348f026f460c7caa9d303ce2d64cf8a63a51a0468d0d3b6ab802a92036bede67a73c972953f158c3f877644cd3903121aad9a
║  5c1ebeb267386ee41257dd8b3ce0ac0e16edf6182fe52ff5d5c8e5ae6b501dfc40077c85d185b859b0d10c8d367da6df962580d9b2ee482a5f36c51937fffb47
║  e72e489e653f527fb4148272931a5fe3677de2103513cda738d8ef54d262bc676297a71556e0e3af58a1b7fecd7b09cbc760f88b0567e91341d2c1facc936cb2
║  3181e7d7bd8b667c45c79368ef94934946eb7b10a738a82d21446a3643265d5e5be25324d60871cd8cc3806104487c21fd33824b8ca0a18defa984166aee4f22
║  7fafa056fb41106b953bd7fe0141edcdb4f6cd5ea5fc9b0b950a426e3be76ae45cb774e16db3a9255ee3e71b39a23e7a9cd9480b143b3fcd1a95dedbed0533e6
║  e46eb19f85c9603a8b2f8c6aa752c4d16f38509ad847a8497f08106ba0a6474a32279859c0a0c73be6fd05ae052778ea662beaaed8d9a1d1d3fe5a8e3c91e502
║  b8273142cfdeb0e90058894bf7b7378f67e0fa13b75184480eea45fa8ac76be8aefca3925693a19f58088718960a2235783b0105c26a43ba1204cdc9d4fc3cef
║  e5a888b8e70588b7314ed1a16da2e75fbdd9bcc8a53b02688f2280cdfca43ccd234864e66d008ea59e84fff7f9ebeca236bb0d201bbe8950125e6335d5233b2c
║  d2b285b2a460ec54fec5b7807581e73cdf440673a7c16b541a2ce541b9b3b611107262cfd4f58625403c3110dfd0e44afacb9648b17caad9f1442469587b638b
║  0d10be5806de9e9711cdd3b5328e7bb3a6e9d65e3f602ba0f1b343c497bc319a4906432ed8da3f6ed6ad6c846383de347588501c2f963a2cb574a073aac992cb
║  2b581d5145b2f2c037f367b0ffc575243a7a20f6c5e83084646e68022cf87d8c3fd1845c6432004e9675014a52a5349615e999232958d668184bd0665a42545f
║  676538a94c6c1ac2cd495cc9d10226f5c312faf8670fd055ff79d5e8607653beef9a0b5a6b357add67b617c8b31d5c660ab116294a9f2e3454a4dfd9d721bbcd
║  64b7491692afda15beaa35409f47d554915311a36969fdc919f333bd35b5e2f2ebf77b23a822c0ac25f8bb5a7ebd041d6c1dd9fea3b545b4ed937a127226adc6
║  d3e3f742b505a9324485980a79375f62e761f03a7481c3e1c2360300d295f077729cc4e8c52b9010efde11dc2f6404d598b2dc1df9c2faf690def55f93a92f20
║  bdfb270fb3db8da794cc1e9ae07f343632f47025016f86bc69359a682c7a62c6f0e9f01a4a855ac00b8ccd38bdb70b3208fb8331db5e4d1229ad0fe72af11321
║  6af2cabdfd1184566601419e75a8dc3e4b5f4a99483b4d6e7009a86ce81928b9eb5626fa456849137378d9fce992ad16095c574302335db6b09faff2955a1353
║  2ba24e42db9357b5d23438a918eb8e5e973b4fa4ed4e49eee885b42ab38a87dcfe89225c4a4aef7c6e92dba84d874eaa72975ebe1fb616128c3ce880a947ded2
║  082ba09a3156a9188386255b18a821bc76281fd991b1aa417bd6a2e1812f588e207daa596a4cf274a39b1c7fcbb8c6e4108361b6f33e3ffd6b11ae7243d64a92
║  ef29f26b55b0cc699385a7a20916171d8d993528856b05711b144e0b3b3b3ffcb295b5df717e01c715bf3dd51cabb8d8cfe2ffcfc06a25c2dab1cfb376082611
║  319f24d106100c07fbd73006ae1d6ad3d94a4f0cffeaa5e67bff21a5b427ceb129a8e50da5c44aa45359870f99439f2145de7873dd2ccc4f0b1942bbf9f7ba50
║  db9310cc8b580458ab89ca4bfd3f6bc558a232b479ca5f71fd6e4de89c1e4722c349dacb70a1987c43141d49900c0f60c1be5bf6cb849eb2594e7e3fd705f171
║  2bfaef16290d363ee8bfc75ad0e101347ceb2c11d961c58fa0c33d1159a660b89a7f09367b674ac223af57435b1857818104d9ae72351d0009d0e847a54e7abd
║  d736ba354d6a405e2e9d8021496dee3c05a86c8549b57b7b571fe1214cbb6c8600380cb3bbf7caf3fcbeb2d90fa698da4026163cd87aac875526c0fc2dc4c243
║  39609eb3003f4b87b2c2cdd2d8e026b4bbd6d80809193e80e62b6676a6d1fa042139c8ec668592934d575e98a6dbfd0000000000000000000000000000000000
║  0000000000000000000000040e13191f24282f
╚═══ 1 ═══╝
*)
