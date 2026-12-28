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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ff405c81350d86dbea7d660c88a1ede087e5f01d36e033206651e91abeb97f3296c5b5cc8409fe9648e1b3d6fcd3c9d6a366f1d92fd0deb558996aa51245a802
║
║  68a4dac4d47abbac00b31e12c31da0bff86aef1bc2cf64f0366f75532effe3e1a9e88ea476a6d289d28ea4339509a9bab566545e6f33b0e22de056971a07485e
║  fc0eddba3486714625cdd7c9781e13b3b4dda8576a9fd5b1a5e0ec957a253066c5405cd57abe08d57a356f4c3bff795006c81590d48c9a89ba009864da510d1b
║  07f0db94414853f8ac15eb805f51c069948fb42666df2a452b1d4177f5e56cdf1d85c5f07863c9697f33e63b718097f7eb0f4cbeac549ed27a5afe6febc1a4b8
║  8da4b71c801e5cb84ae0c5daa269fd130740f37abc17b204a29be7423d94beea782c6f7165465295076e4d9ed4f05911326fcafb65610227812c573486aea37f
║  2b3864019f5365cbe9f32ffa2d61c6b0fd3fad3b77a8275400618a9a6e6ae95d098ba25ef849a1181f695cd3020bf76dfe3d7e19f50112206aff47a62f339ba3
║  d364143eb3fe1a78f772ce69f8f9304dbba5f3cc8291ea60d3f29222f06aafe2acde7c38220f27716ad55defd21ba98b0c5a506ab56092ee348e62a6c7630a0b
║  48c5a7a31bcb5c4a7fdec69e504f175027c3c1e928c12d29b2a6e94de8474cf430bc917e83316eb8bb7757fde17cad0a78e1b06fdb52a4ad8b1e10478adf5286
║  42a995b8da0b820507069ad96d6792c5a47b70b5cf35a11edfd09e4bb1a34017b3a312648d05bb3665b9baa2686d96319e67dd7c9a40d9df4d96f3319883b3ed
║  1b9319f64adc4b42699dc73a44ddd51233548870d928b99fba1258430818ab20aade5827b99097a1a458f291869f245b91fce9e552ab43da993276f3080e2a96
║  37ea80a013ce269217a115231c4025aa3f4d055cd13e23cacaeafa07a5b601a6edf34db08596b8a6e1604559ce87f62678c0a159fd48184c3a48ad745edc1d8c
║  995213f49dbd1a81c1e7aee0d6c9c249da4da6b62a7a84c67457864a61e4de377ac4694312ab2950db2a5f93be853ed6101fc59969d75cc4f98a61787c36fc31
║  4c55cf7a65849a3b4b7a3f641752fb8524c179dbb35f4112dc7b93de98049ad2aeab8dc9212880a6a0c68b615c03187aa75e2253eaa43cd5df369dcde4eec364
║  492568a802cafe25c5d79555f57c31d3dd8a20c370ea8fd3bfd78e0e43de46b565827a0076db6bdcc706e5f280e5279df4954529de91c6da86896042d83513cd
║  9b0ea687625a1a2f44a821972982da681643f8b81e9897b2d6602dd790269c22e828010e4292836236a509750472cd85d1d91ab2f0f21947c34bfdf7e67d9814
║  ca621c500c96c860416f68c5dc2b62970684b886e58a0a8bf05fd819a80ecb3caef429d35a7f8e2268bc2873b3b46a3f1e4f88eb8bf1118817c644a8563686db
║  c90882913726f7e360d35310af769dd19093c3f5d3b371e7f286d0a0671344137268136c5fbf0c7e10d523ab158fba82fa2f576fc1a2b24bd91e5138d8fa049a
║  f89250c77a7c80cbcea25cb5a3ae8303880cec6db99ed1eef07e81bc622d7990b9405e318199391b401b254acb8dbd94ad5d1963c860db13497781d48e0b2980
║  4f4724acc74ccc627ee864557bc755af37cc409bcb26361471383260db466c42f4373f9284c02c5bb99f622fd1d05a1a7dc5973f542a75d474ccb7167f4d533e
║  c717c3a478c771dd5b526f13ab57a2c79f9ad323ad5ba35ba8a973e97b41a53ef882d9997c007fc369aeda72498bfbeaac8143c9228e2d1bea2bea4507e699f4
║  25bb4a9c13f2e811369d4c1a244e2c6c1a49be741d1a1e7074f4307bc7e72f1b92c0822677f73af1b8455737d008d30f652e56d657f47a74f3b214e9a7d972d9
║  6525a13bfa879828b3684efeddfbc9abce20beddee92b799d677d1bd25046322c8cdddd35be7ae4509162358c7a2853db3baee4991f96ad248019cc8a4cdc54b
║  3db518d878d9eae1eaf9bf93b4fc9bc732692e7bd99fdb87f8f9f19ce223b1de03eb01fb8b365540104294d2c928c119936fd1a31166cf045a0dfde540ff09ce
║  72eb327ec841d891446be6885501373ba728743eac984b96608bd61852a0e4b72e6deaf4eebde5ab42d2f55f07277babe7e760cfe60e86ef03063fafcec0af68
║  c547fa61bfc2d69152cb17d09ad725c4cd8192c8f5aecea3059b6345e2e963e8751f48bccc74c7c4c17421071096bff5c0fb02e0bfe66ecbea3523c96593b38a
║  7b75a209ad2aed4388f237a820d5a72e1a3ada6ff71b88d31bf005b23fa4f151a7e7e894d384ce0f3bd6789585e2edeb15c58e26f480c0c15e09c70114e0a04c
║  77781d39852d9455645ddb838465d7ed3b6dcb87ea075f5c797e9d6a8a8d65661f2dc0e74cd7d297d3d4cd54fbc6a6c36e3220c7b7b56327fa919d148fba247d
║  7947905372cac8806c89e9b9a886c07237555435bd41c7a7f3c2dc2db547b1853fc537373dd1d9a050d73fc2dd41bfd5b3cb072476e7099083ae9ad80a4692dc
║  2f644f7f777d706999f1bcf13ed05c0e975e79842c03dd51abaf0b91fb00648dcf58381c12ac4f16b610d2009dc25db7b02a4d340599c549e78b3d66c89fb1de
║  f840c1c63ecf85d9479d615f3dcc16dbdc20ef88422774861ba8ccf4c61872d9ebd08fe3aabd46a981864bc63a7a1e662c1aac65550bc703bdd03093e65920af
║  54ec14455a67989dacfa1cb56c6c23b5c362b6d38541129155f967ff25a83942764bb78cf51f0331558fdfa4b90a5526ebf80e90f8f62ca0b5b9f226812ec242
║  fe05772d59156f553f9027c2968f715ba3539db49dd33a21b00e621b9eeedcf7e34f5147359e5525a939d907e38519129a7aa6a78c53d33a5817606ecae748d1
║  61fefc61652f47efde9909dab07c7ad6a30407474e6bf7b400ef59cc828b08be505079d2871d7c705f7c46083c6a573b0366992902c33d90f3760c4277aa35fd
║  d38877a71121be076b760efef32dc37438d573273434841f8762b61b90aaaa8f911ed5afff01a800bbbd86a55404be690df1112d868a27489ce69775572517c7
║  216675ec14f2650f4185162ff3b8e462a47d209f353138f3358fe43f307dcdf3f53d133a4e84e333103734a4f8028287e89d7b29e736b134c6df00fb8e12d62b
║  c0c8c890c36be0f7cea53ec40a29390985bdb205f415831387f3e632f8c440a378de1685988b50a81c3d168c9262feee19621fded827d322b8887dea8eac5db3
║  234a25077ef364f63a0f30060b8578be01e7a40f0967043088999d14529e3cb0c18874021d18ad9ac9be930a51eeb63da953897569203241eab62f3fc7bb7265
║  f8a91ef69d47d074b53cc8c131a5673d6f4055df2234a4b780de8738111c882e733a0621f5a23ca380f6888a2de0e9ea5df52121d85fced61ff9b0d745fd18fb
║  0ef0a0e4b7e13f275312b0050ad9c30666d4c75debaa0c86c210b20f6767e0f80fbe2a5c0f910581ef6371f03f59707a37a15e13035ecbb6c2db541571a0a094
║  ff58c981cad34f3edba9910aa9a70e71e589b2650f08178c865b1a55054dc29d07fbed1a7a2dcc8be2382e45fe97f24b4a084aabaa03b219a5ba2ed72de334c3
║  80483b72953c828c6100a771e49bcf708c82d8641c6bb8b7f2d40137f4ba59cfb171b44e79807014fcea00409c7da7a58b1d58a7b0aef5f33ce11fd93aef2a1c
║  98f5c854624bd7534b40e79918684e8dafdb2ff016c57ca4997299e1a232a4af688bbe33109eeb475225738dbec4a4b076af963a3f623282be427aa81ac59759
║  72b11f14f9c4ba5269df2999069461d501b7ad442e85243b0eaf78f180ad1dd5e50900ee1d05dca35bde5d3e7126b999a38c328e0adc3dff5cde61ac2f775d89
║  3773f04a40c414c5f824d7a4f7e2fc7b2070c8ee9fd1ac55b76634c8517f5b0915c78d10ccc07020f764362aca836d915bb605ff6699ee1c3a152a05a0fa5b5f
║  81f5ad5cbd3480c170cf678f9e9c7eb7f5a7240a16f3b9fd04790094f9364e89095f7394f9c924fbf7f9773f05b0c81090fd8c57fd11dd7a9a3b1bd8451f6e71
║  3b216a1881e67d17f01867007c475abe5e1f49575fc557ca4442617e100035cf904cf0fc38d394cc5aaa5386d9ddb53e2e2ccda6423f5b550c5bb3011dd412f4
║  babf27447c9ca0182b1dae003228642e1c1ef315d0f15a2f03408357fe52971ed110b1978c1c36e3e52615d5aabf6dfbeaa5ff7bcf5f57046936e42ce189dfc2
║  280e9cb376dfb16810ace291db297a150c79467345a165e5e6141af844fc4899778a1a997689b88218da3f800d04b871c60ad44d65fa89c825c487c23e9e844c
║  7ea9e8c5a093f53a6a8cf954fa2ab45ee2ac0e51fa9129e73acc79c54c553239f3c7da8393dfa01b13b975df29f835dd8ac676ddad818496bdb97b62a10fe30e
║  48d232924bad128f78cdd212285c80023cd8b44850bf7a0d2e442919f9bb164a9ebe3d43d88e55c0b9d315d465143208d21d76ca2c0c2a564cd0b412737e5e12
║  7a9097216fb3f02ad2156e341c24fa92e6a56ff375a00458a2ffecf771cad10fc7fe89f75293acecd504dc6118e65da3eefc7eae73e22053b911c1563697c589
║  68499701377a3243ba583fc6ce3cbbab1433db398a1c22f062829b40164f8cb17f3d89262d245fbb43043830d307f03e2d111f261f6c2b990b02de8ae430c574
║  c209f15e6f61105bd4e6eabbaf860eb5133e05843e84f4b35b025cf619a5dbeb1b3f49f019f9c574a6383dccea6ed4229b23e63c57f4212e35ef591cf86001a8
║  a18578c07f6ac221efeabc9c63d88d9c507ef72c7b2a091eed12e1d069f20f53ed71f02b751590c88aec9591abf6b12461e5c5d611772eed33c828e52f8286ec
║  facb80e8d2e9462a180d7c602887c8f346f2713bdaf3da70f8526744822f59f49092215e9e160a7e4c8cc23b611901a1a3f90af1444ee6a658758ee93112e621
║  f2bb8fb11315da1001e2784ae0e1e100cee837829a095d3e71ed34a235152efb229c6f89ada9b0a9444732d3feaf474dfe40c4da4c79633bb2263186b50f5f71
║  73bb0942beb0276c96d112edd835b7bac643c76fffb054f1ebeff3d374229f5d4870c4ad751ce6d214b374d8663a8443d1d134e1ea0524713212a48dd9953ae9
║  ea9c3bfa1fa17caed64514fed54743908408acf01940c9abcebccc719ade9645d0cbeca7cb39d67ea18651b4de5bb89798f9ca60475fee490ba851c0ebff52e5
║  050400ea1ec58374a0ac818090619846bd14146156ad3e650a4f74fd12e740a423b03192b9556c432acd219b62e8c8bc6ba5c2e0d3115a5599c104f56b6ea752
║  9c87f46170e1faa08878a2b3a8d9f78e4e07f38e1b6425b5f2d65c0c2559829468ef79598df08378126ea88745b51c747209ada3153a73fa10d7f501d98c5fb1
║  33901fe13698f1bfcae345f0dc5ddbdb3099de0aa7998d7c32f66052f99746efc39af4c5ffbb372d67fff7082892490a175231ab1fed853d9cc87e13ce1f816e
║  58e835aef3a92898368731f93df86455ca02092f301694b790e6518466c57ab84f9b0d1691c73ee61a17c997e36665204d84705116d745626337ee2ee0b3e31e
║  7a0ce511c9eb8b7edfc317d2f5ba23c1266e1ed7a15f506c41a7d878e7aa113e0cf2d8c8d3cbc9b48393e6a8267864811fa93be5e20acd5bcf2aa302146a06dd
║  3b57a90802f9ddf43b89185c69fad42b4f72c7cf85c860a9ae66137f43d88a5b79a1413a5863f94911e44add5fdfb9703316fabc3939ffd41039396e34b85ae5
║  8b56441ea3c606b742e26a81281786ed5f54bbdbe6db0adda10676b38f918b94238b926ab868f1996ef80aa68ed76ff881e8a6a6058e1548a9a646edc04ec372
║  2fa69c7453fe8405e6f09f5c56096c8723a74a812721098729443c980d0c9b0b477aa7ffd712e9c4144656a7ab84bda1124140d640e65e8886ae25da0f83b9fa
║  addcfafa377ffab4a8aedc1bcc740296fe1eb656960438f3a7b2cf53345c3f46458e1eca6f5b1aaeda9a7175c7e592b62c3f5f3e137484a35e1a58cd39fce34a
║  e0eebc7f3ff1e17fba5ef216058c279e2cfe272359b33dcf9bcc495e800e60cb9f30256d8f7e9747b0decbc9d7052f72209c5488984e230a27f20428bc88d5c2
║  a5dd78cd1ed16bad0a3984ba0f63d9cb2c4645179951b9c5d3323583a66ffcf7ee5b6a0e82b8cc0a276814e1e2fe286fb2c63647588e69b709a86c8a0b13c696
║  694037076d2fbc07e0ef190083312cf1cb5cd845d04cc48688f402e57b378e4c5d4de57e985e87c0130239c90f3ca1ba02a255ab70a2a775c3b66b287e6921e8
║  40e5b13c8c61d71c8964c991598c07163e405308b007923c573967a75e38f8fb0f2762cf2769fe9a2ec5625a6453ec4f1f63c139b1f1abecb11db1ae9203b7d3
║  213b9d73f2158862237682883da885b27d7713cb18a14e3d4722cc55bd6504eea1380739e77d507251f3ff3b3f99dc8e25af6187d9d3022f7060d67168743236
║  2f80858c92d3eaf1f5262e6c799fe071768eb7eef615164c61898d9ca3a6bbcfe4e6f50617293d65a6b2be08162f5a6e768488ecf6f84c717e9ebec2d5e11544
║  5a5eb80000000000000000090f15232b363e43
╚═══ 1 ═══╝
*)
