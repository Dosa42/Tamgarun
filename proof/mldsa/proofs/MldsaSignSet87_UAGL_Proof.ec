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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e17d4d8652f137729e3d096c6e80546daa0b10c8305adf38de450653a058a92e9108f70b5e77a2dd1dd7cf1d1f3bc443314e390e89d81172e489fda5061dfe05
║
║  080ff82308a89ad5a07aa2d4a7f36481d3408f7f98952600f4718ad06050e26bd932e8b3433bf2ba111f5703dd07e0ba7e4cf1be515d2a0b3a46817d41087ea2
║  f50b78c3d4cee96b94d2531cc83e54ae3d560acd43e8b32b1162ef1152a8090573c8508be74ec0fc3bcf8fab4d71c4c5ddcdef81c6c14bfea57fb4b3569ef92b
║  3d48fe675831645d19c2ea0cea3685e70263993f1683b8c34500ea5e0d4b35bf27df2133bd0140b624f61be19beb49a3db12d851428d460164571f514b98fb32
║  8caf349f85bfc85a1746134aad63795ab9e4aca17cef4409c1f0a5737bb0b7ac2045531065422375930f116d22a863ce557b20e22b991e901402b13c023d36b1
║  5d0533a31f3d9bc68accd3ebef30358991a8770a8013fe8b38ffb2abd162d1444d59a38f3a278f8a433aefb6a04b7f237d7aac508c2bdc4a57bc0257fab7f8c1
║  52477d442a2ac0407363464247ac106f663885d8dc2f1709a4ab594535dab80045809ffd552a3e8bb0e52c40f9b08cf61922c42565cee9a4fc9f8b4c8725332f
║  05db40229d7ba0f78ed2018b38cd280f8db5bb12bcb409845323eeb8018e79c697102d45cfc6d5fc2d799d84b2a1ca968ad70abb28662b209a14620a1d81f586
║  2f3310f4fed702eb24a9fc7aa9ea036e4bfb573c14583837b8c081e9c46c06bef4d070d1d7a696c903c13ea56df18e510999c4cf5a1787818f6e6d812b2e69ba
║  69b0d4e3243155425904f76d3c9e22b636da4fe974d1d56216e5a6325258548987847aa3bfcdec5269d4d5c59ac423997c881a0b3eff746111c1106d921505f1
║  9f2c96c2526e44ac2975b431957feedd70c8db725a3a82f228324891e7c5f6554cfd0062192efa8712d839ec976676437f1f797fff7e85b095fe563c16e33520
║  88400dc3299ea1bef4736b8d3277ca363569eea2c6e434db053c2de38d61be2f098348874a1665be90552b803c647499d15b7bdcfe64eed263b2d565d6b524f8
║  593a476f6613cee850c6b898293bf5ee3c17f7358b915b4dc44dbd5b98cac21199bae4243d139c0e0b5f864b80a410382f871f376c989cf53d2a5fa5718063c6
║  c71c5af2b7bb8f8d21dc332a12261a5950ac29cc0a80b3331eadf3e10a142585d40a954371495e0e79fabe174a3617b792a4de18867557eba90e37dfd699398e
║  8b666052aae8a41b638bfdc56525de934598c04ad062980576d08593f3e2fe2fb3b85abe19d7d4760d272eedf242762fb80dfe9f654ebe073297fa969e55c91f
║  2f13f287ed47c42143debe66c3200527a733ca4f0d312f8f5266ab4ae74952aeba06b3cb5d485051b5b2803d3f843d133fd8b408ab4fca13e7364be201dbca9b
║  78f81861f35c848127462ae3c3437f5dc76c642fda9a1a2d1568deabd3363714ed147afe6c2cdf7b3f60177e10d5e8efa4094374930cc69e641c95c98e98b991
║  c04ca3a8d758d71a1eaa84984ee25e390e09244d7de65ddd0a8d2abb63e75e325b06ba9f5666e95e10f0f56293e8c609c1f610e934b6429882f9b2ea7444f87a
║  36d44806f9fbcf13ee7aed844b04393f87b77f68e213297237e120e0ac968b377d4a0c7a25764d2392c241375678cc0ef19bb21d623498c7f5f3e646d542d150
║  ae9694f9744c293faf34b4b5a79e7beea273b596ee002ce0f924ec8b2f1a1294f5229ca950c838797372e41e0da1c23d9b1696b48212fa3840747f4664af0002
║  23d31133d16c5a96ceb465a0af80d8837dedb4e2040bf5dac05858d77cca5827c210011a996ec7f7dce807a3ed6bc7457ca3dde09b38b6cbdb3e808839314879
║  d9ca31b5dc12ae6c8a0d9a4868806037e967df3c1ba74806d28d9cf6ea2a25fb0cc31fe190e167816d90c79e8028d79e9216c04019e3b654cd8f671b5e508bc7
║  61c378495aac5c6899b5bb17eb63ddd4c6ded99d8127a2d8d59c9c097b2c91035bb038b6b41637af5de25e8d8d5352da1fab2f4077457cd2c5573af608240ede
║  e1de70d30628306f6c25a846daba11a6cc68f1871e07d19e57ac63843ee84cddb407a0d29be971bed7e68fba81fc63aa80880da9124ad287159364c444edd5d4
║  31d4315f3be29ca71830eb2cafd97b65a35ab43c10ca9bb5928af3d81dfa7730c1022bfb98bbfcdd9f90c18b2ef4cd26af35593b457037285e1aa365679e945b
║  91f04b3266bd017e39f0d332af7fdf6271af7ebb215bcb0fcff6ae46d6f713db2c1610fa8f3a93f9627057f3fa411aabc9e880be2905560782540f022d310376
║  f4473da3b3f65691f6281b56f70d0cb5e7a00c4c507129c65a104af956004168d400a9050289ea36ef46afbea9694a31b13dc70f8440e7871f77bdf7de64e76f
║  4d1fb08893fb0d25fa462b6a27e2b53e4322d7ce5a7235a77e49cb352c2c0415ac31eaf27459480f1fd91d95b012a7e2bad3e59adb0c6cf5222663c8c1f4304e
║  269b0eb436c6ec5e04033cb091751f7a94523713744d5d9a036b46eeea6c93aa260ee12c8602855cdbf16d09bde18711d00dc3f3c9a49448563cfb6fccb6d3a1
║  14ba9ca8b8f5d51791c56470bfcd42661b5ecbe20b00ce02fdb26178dd4be50fc08016023e0838445fb177300cf27f1ee9f963f1d6a5cc7140d7ecc1a197aabc
║  83ec898140c1c1ea59aabb68571b964a2a54e127ff2a87b21ae607dfde073c46dd90bf43c6663500c52d9bf86d8a491fdde6be9b5c5e45e7a8a3e8cc5aab0a3d
║  9cec5c576878ea47fc83f71f68ce95bb1433fd3696586d4d82b7135639738ba71f0238d43d49ea6ae8bdac8f632e9e659883bf7efcc0f2163e7339f73d031c55
║  47550f8b8213daa33a1a7f8376c330a3f8b860c89a814153d817d632b4ec57d4a7e37ef48adebce96e3b15f1f0584391eb1233d8780fb5fe6bac24f9f740d2ab
║  2c9bd1441b6e38dacdf6e88becec8a3a1dd132459f9afc090044d7be3697d3f7d88c328320ab736abbf2fd4e41b9b830312d8347043ced81702a1590b0b4fcbb
║  3c78651043cfafbd3ee59cb6412b2300e40c10cd3419381df5118b7f7d8be3621c625e4e8bba554190bbc4788276b71943bcbeb25fa9f72453936b6853f4294f
║  0229a7123b23e7601dd6d8d464dd90630d91bbf5c0df61388c6deb7a8274370573a11116a232447a13f8f546d1b00c3c471dfff3bd7557a3408e8a00bfedb50c
║  97c15d873f1af7919fafb381f66276031817759e4a09516d25d94bc55bfebb0574aaad4abde0f894570c751b97925c6fb41a683676ff8510e576195e712e412b
║  9787fe2bfe7d7c4dd9eb454ece02b8e6c9fa7b45b88a173e68fa07c6dca66bd753e1c542957a1d73829a296e6f6707a7e77aaa55f15825d5a898bfb9cfd3726e
║  8b8ab81f5445dddd3312bb98c07a9fe471dfcb7812ee7b7d6b078cb6fbe8057d0965a8794fd48299e6261eb5c6c5760a87347983df877883fa713f3e65700f27
║  1dd7b660974cf5bbd2756667d44ad962af580195f2d45ebaa0bba03e5a8fd59c4520cbe18f96645c8423c760077e65614ccf9cd4692c0daaf5f52462be7f6e33
║  653fcdcf21c42ab532cca20cf64726ecd5e46750801feee810629223106572f6ecc819f457443d5bdb0c226a75cdd18bed0d93f26e6fe3a0c83d319d91f2bb37
║  0cf74f5b050c8295c385fb31a19920f1a43c094007c95889bccd3a5459951bd6bfd63140d5a5dc5a0d6f4244e2ed61f2b260e8b3063b1c5dfa8c92eb1d0e961e
║  4bc928147de83b1d75126ce32a385bfe4982869bdbeef72154ddaed09aba9ef0f395adc4458adc52a069e2213c9c5be6aae8c2ca5b590c67acbd8f393b3c0d46
║  218572a14490d92abcd8e8391026f8042440e6039bed45a651fde89cb7bae969cde5110ab7d7f57f2fd4e759b3953a5e05a424c4367526f74927a2fd820d7aaa
║  4306e4bd7ee048f6f7869b298aa6668edd4877dbf9cce36a13fe9a5732d81fe58371c126cb1514e58d84ab5480d2b7f9b3afb2fb2ee96a36ef3e586c442ea2e5
║  d52f4dfdffa46dad438e075491aa76093d91d86951ad59bd1b46587bd2cc0943984da84ad87794036ef8a36334d3e762908bc3204470d205b65ba0944f51c35c
║  6739d93e954ea1a72da0726bda0da7895c9d2977253466d56e891749bbcf487db6685458c4a4a32b46e0b598b4bee1e475c3096074c78401be57c8f8a5c8903c
║  cb26c16f78879cb11e2c6cd4c5cc15fedad0fa552fcf70d29838aaae26dc89d257ce263f35bfcd8559979d40b3d7fe5bcd4c6364ecaeac07f29d5a711307af52
║  afbcd3b2b753aa5ba60431be0c1323fe1592c35247a52bbe9d28ded2191e1406b2aedc34098c0bcf0e579b6b367e0fc6e182166fc987c6950726d4b7a6b506ee
║  fd54615f1c2e0afafbf24b53ee7481be61c4614577198f188acad08c1df8249fb685afebccd9f48f29078b951b96149e0d8fd075541c81bf719c3878bb8b48c6
║  8f188ef74f343a0083caa2eee780a6464d800dcfda470a5ad19345b80f6043578e180f2289dc5bbca8bfaba77264d1f95d528f6fa9c3d7869d5de93620bb6e82
║  d82d087b4963e1fedd29eb7d79ab73de4e1e199e2eac807db6a05f9e8e3eb572c436f7f96e852cd4d54dda17a0092113fabb37939427814a275abaf40db35379
║  554d42f03012d58b1392918848927ae97058759112b6ce1fe6f1dcb057670715bcf7d87978ee7b343b4c251bc8dee59ce324a5f067ba34586355624208854e68
║  d52c92c4ee62da4caba9b26b3a0aba6c9767938d19ba9adc4a7ffa0f9bfe4dccb0223f29dc4ca4a819706ee886844a7bf8ee73ce63a964013b6a444cf51c379b
║  04e72fdaa2a4dcdc3e3872f2fdc89dc55d03a1d2fcd1406aa6b8a0876d0f093707d9d0bdf02f5f91ed57f9b299bf3d37c7abd1141321ce7b1738a27101b9c933
║  eef78cbeee7dc01a1b14aa01aebe75be7ed1d3704bf3db26f7897e0c5beca19e6dcc70900fd2ca720668df1ec5d0fe77b0b7b0ef403f087691c4a5ea0bb3e300
║  e12dc270147b8ed83fb8bc9e70b30ea67ca5ea43cef28251a9afe2c19b33018e222d0ffc335970d9b037a7a5d65b042aba9282ed985c683af35c63341da5d3f9
║  4d3c2e642611ec00b9da56e5c965524c6d39ad2fa25f7e0d769d47872547c14a7896b32430f2cf5c0bc44cc99e9ef1baad471d42ab4c901649ab4749288eefa5
║  b8f96ee6e390e11ce8238446214344a03b7a8590ee37b4931e2a6277073926928bd7a80a2a3e8b6ac0e2e6a88c33b2d58ff264e78b8008b60814b56c0cb3fa0d
║  b1d9a2bbd08d69d5047f8ccfa144d488b71cac33109c6dbfc10449ae4cc07b25e11b4c6f6eb3595d58e9f82d547989a828690fa4476caaef99293f2667c2a82a
║  c7d5f2d9488df60223980817a3e78c60b442089c69265db50266df77af08d4209acbe755ea5205cb243960010a77386c5717084658cab02b57f72d957a41c1be
║  cb9f7df5e3470bb1e5be117a3e7160029283f1f69a92c4d5e874e9f192816170390c1091e04b930c34f8cbafbfd2d8fa50b8d1f46b8be8f46b98f06d71cf04e5
║  8da792fcf810ff9cde555b24abd7c49cc0733d7b4b10a7a72cc1d4990da7916f25dd942b7d290283561f9a05c3309d84ed106d9efc06eb84f4102f5883b460fe
║  bf43cb2f7335c825d55e707aceba3e4d61e6b4ee9efb6a7760ef98caeab661af235fb90eb7b91ee1c3bbc2d8a07ea58ff5a333872c519dfb4bf9868dffb05252
║  417d1c26ce77585d9058f9f7673a7fcf6e11773b269d12f2c4dd68889ee7390eea0ba693c4964fb8f3391e1c342b6d620e9378930feb35c356e2528766dd833d
║  edcbbdfbf832094246d1e321ecb21d858d21c0d7139b4f87aefa1d8d03985008380617050f64f650fcdef1bb6900cf4b53e0373b58042d69aba7a8a55d71bd86
║  e57f3b315d7564b34a9f51cb1b868a9b7b67bb86098d1262889ffd5de8085b55705407e3466f7356e480d4aeab86fdcf385f42d7a2fe1499d45784b01a328415
║  e416c32cca9ca875155c1eefb56ad2607b5822e8c524dc353ed87620e808ed3342a4b797e8e53698b85148a22c0c51ef4aae97f1bcc2b3fb990b11d411bceed3
║  727608b14be4c8de00f7b9a3004de9fde00c2c2e7aa684ce3a727cc196d813cd3410fe82d92aacc1ca77d818df9b9709d9a30667c11cafc3c16d0dbaf719830d
║  c83b1ba8b6cfa5d7cb1864b6fa74597f12acaea82a1705f0bd1278aa7d35919477de4955d261fdf85aff4831ca40fb3016d62d5549b1a20e16c3b534d59a7c96
║  fdd7b990927471c440797e216722a77be5c0ca5d47dd31bb94a533534350bd2c8b21fc4c4c6d882166581398aa690f597c7579a168b32e381c924e814951a064
║  b5370a3497c4dc80fb4abcf63abd3f4c215e24025f39dc03aaa530c04058659e01892b398192a0dfa0c73283cf8d0f17279a45ae91182c6cd87145ad508fa5a0
║  07505b5f99b8fe091147496c97a3b9bede172c4a7391a1a5bdc8cb075468959fb3e9f3fe132c4f7c8a940850adbfdc1b496569949cbcf0f83f517c98afbcc5fc
║  fe0000000000000000000007111b242a2f3841
╚═══ 1 ═══╝
*)
