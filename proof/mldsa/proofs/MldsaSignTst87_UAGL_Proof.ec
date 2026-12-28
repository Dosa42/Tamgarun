(*
UAGL ─ MldsaSignTst87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* One attempt of the signing function of ML-DSA-87, second part: z, w - c s2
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa87Sign_UAGL.
from CryptoSpecs require import Keccak1600_Spec.

(* ------------------------------------------------------------------------- *)
(* z = y + c s1 and its test                                                 *)

equiv i4_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.i4 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    reps (coefs_at m0 (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr m0 (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288
    ==>
    S87.v_norm_flag{1} = W64.of_int (b2i (! g1_87 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009.
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_z := at_z_87 g1.
have e_c := at_c_87 g1.
have e_s1 := at_s1_87 g1.
have e_yb := at_yb_87 g1.
have e_n2 := at_n2_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cZ : cov [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] (bA_87 + 112640) 7168 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] (bA_87 + 163848) 8 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288).
+ by auto => &1 &2 [#] -> -> hs h_ch h_s1 h_yb /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vm Glob.mem{1} (bA_87 + 112640) 7 (eZ_87 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
      to_uint S87.v_i{1} <= 7 /\
          vm Glob.mem{1} (bA_87 + 112640) (to_uint S87.v_i{1}) (eZ_87 k u r n) (q - 1)) (7 - to_uint S87.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_s1 h_yb /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_s1.
      split; first by apply h_yb.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_s1 g_yb hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (pw_w_87 (bA_87 + 112640 + 1024 * to_uint i0) (bA_87 + 152576) (bA_87 + 57344 + 1024 * to_uint i0) (ntt (gc_87 k u r n)) (ntt (lv_87 (gS1_87 k) (to_uint i0))) (1 + qB) (5 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_s1 h_yb hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a__sign_z S87.v_i{hr} 112640 7 e_z _ _ _ _; 1..4: smt().
  have hb := hv a__sign_s1 S87.v_i{hr} 57344 7 e_s1 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S87.v_i{hr}) h_s1 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (fun j => invntt (eZ_87 k u r n j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invl_w_87 (bA_87 + 112640) (eZ_87 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_yb h_zd /=.
  rewrite e_z hs ?h_yb ?h_zd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-(4211197 + 524288)) (4211197 + 524288)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (addl_w_87 (bA_87 + 112640) (bA_87 + 153600) 4211197 524288 (fun j =>
    invntt (eZ_87 k u r n j)) (lv_87 (gy_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_yb h_zi /=.
  rewrite e_z e_yb /disjN hs ?h_yb ?h_zi /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  by apply (vr_eq _ _ _ (fun j => lv_87 (gy_87 k u r n) j &+ (fun j0 => invntt (eZ_87 k u r n j0)) j)) =>
      // j hj /=; apply gz_e_87.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (rdcl_w_87 (bA_87 + 112640) (-(4211197 + 524288)) (4211197 + 524288) (lv_87 (gz_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_za /=.
  rewrite e_z hs ?h_za /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  by apply h.
seq 1 0 : (S87.v_norm_flag{1} = W64.of_int (b2i (! g1_87 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chkl_w_87 (bA_87 + 112640) 524168 6283009 (lv_87 (gz_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_z /=.
  rewrite e_z hs ?h_z /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g1_e_87.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_z _ /=; rewrite hs e_n2 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_87 + 163848) 8 (bA_87 + 163848)
  (u_add (loadW64 Glob.mem{1} (bA_87 + 163848)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* w - c s2 and the test of its low part                                     *)

equiv i5_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.i5 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    reps (coefs_at m0 (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr m0 (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416
    ==>
    S87.v_norm_flag{1} = W64.of_int (b2i (! g2_87 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192);
        (bA_87 + 104448, 8192); (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416.
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_cs2 := at_cs2_87 g1.
have e_c := at_c_87 g1.
have e_s2 := at_s2_87 g1.
have e_w := at_w_87 g1.
have e_wm := at_wm_87 g1.
have e_w1 := at_w1_87 g1.
have e_w0 := at_w0_87 g1.
have e_n3 := at_n3_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192);
    (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] (bA_87 + 119808) 8192 by move=> y hy; rewrite /outs /= /#.
have cM : cov [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192);
    (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] (bA_87 + 144384) 8192 by move=> y hy; rewrite /outs /= /#.
have cX : cov [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192);
    (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] (bA_87 + 96256) 8192 by move=> y hy; rewrite /outs /= /#.
have cY : cov [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192);
    (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] (bA_87 + 104448) 8192 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192);
    (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] (bA_87 + 163856) 8 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192);
    (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416).
+ by auto => &1 &2 [#] -> -> hs h_ch h_s2 h_w /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    vm Glob.mem{1} (bA_87 + 119808) 8 (eR_87 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
      to_uint S87.v_i{1} <= 8 /\
          vm Glob.mem{1} (bA_87 + 119808) (to_uint S87.v_i{1}) (eR_87 k u r n) (q - 1)) (8 - to_uint S87.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_s2 h_w /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_s2.
      split; first by apply h_w.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_s2 g_w hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (pw_w_87 (bA_87 + 119808 + 1024 * to_uint i0) (bA_87 + 152576) (bA_87 + 64512 + 1024 * to_uint i0) (ntt (gc_87 k u r n)) (ntt (kv_87 (gS2_87 k) (to_uint i0))) (1 + qB) (5 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_s2 h_w hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a__sign_cs2 S87.v_i{hr} 119808 8 e_cs2 _ _ _ _; 1..4: smt().
  have hb := hv a__sign_s2 S87.v_i{hr} 64512 8 e_s2 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S87.v_i{hr}) h_s2 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_87 + 119808) 8 (fun j => invntt (eR_87 k u r n j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_87 (bA_87 + 119808) (eR_87 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_w h_rd /=.
  rewrite e_cs2 hs ?h_w ?h_rd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) (-(8380416 + 4211197)) (8380416 + 4211197)).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (subk_w_87 (bA_87 + 144384) (bA_87 + 88064) (bA_87 + 119808) 8380416 4211197 (kv_87 (gw_87 k u r n)) (fun j => invntt (eR_87 k u r n j)) m1).
  auto => &1 &2 [#] <- -> hs hL h_w h_ri /=.
  have h_w' := vr_w _ _ _ _ _ _ (-8380416) 8380416 h_w _ _ => //.
  rewrite e_wm e_w e_cs2 /disjN hs ?h_w ?h_ri /=; split; first by rewrite h_w' /=; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply (vr_eq _ _ _ (fun j => kv_87 (gw_87 k u r n) j &+ (&-) ((fun j0 => invntt (eR_87 k u r n j0)) j))) =>
      // j hj /=; apply gr_e_87.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (rdck_w_87 (bA_87 + 144384) (-(8380416 + 4211197)) (8380416 + 4211197) (kv_87 (gr_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_ra /=.
  rewrite e_wm hs ?h_ra /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_87 (bA_87 + 144384) 6283009 (kv_87 (gr_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_rr /=.
  rewrite e_wm hs ?h_rr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 119808, 8192);
    (bA_87 + 144384, 8192); (bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 163856, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_87 + 104448) 8 (kv_87 (MLDSA87.PolyKVec.polykvec_LowBits (gr_87 k u r n))) (-261888) 261888).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (dec_w_87 (bA_87 + 96256) (bA_87 + 104448) (bA_87 + 144384) (gr_87 k u r n) fp m1).
  auto => &1 &2 [#] <- -> hs hL h_r /=.
  rewrite e_wm e_w1 e_w0 /disjN hs ?h_r /=; split; first by smt().
  move=> _ mem safe sp' [#] h h' hf -> -> /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_r) => y hy; rewrite /outs /= /#.
  by apply h'.
seq 1 0 : (S87.v_norm_flag{1} = W64.of_int (b2i (! g2_87 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192);
    (bA_87 + 104448, 8192); (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (chkk_w_87 (bA_87 + 104448) 261768 261888 (kv_87 (MLDSA87.PolyKVec.polykvec_LowBits (gr_87 k u r n))) m1).
  auto => &1 &2 [#] <- -> hs hL h_r h_r0 /=.
  rewrite e_w0 hs ?h_r ?h_r0 /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g2_e_87.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_r _ /=; rewrite hs e_n3 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_87 + 163856) 8 (bA_87 + 163856)
  (u_add (loadW64 Glob.mem{1} (bA_87 + 163856)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* c t0 and its test                                                         *)

equiv i6_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.i6 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    reps (coefs_at m0 (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB)
    ==>
    S87.v_norm_flag{1} = W64.of_int (b2i (! g3_87 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-6283009) 6283009.
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_ct0 := at_ct0_87 g1.
have e_c := at_c_87 g1.
have e_t0 := at_t0_87 g1.
have e_n4 := at_n4_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cT : cov [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] (bA_87 + 128000) 8192 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] (bA_87 + 163864) 8 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB)).
+ by auto => &1 &2 [#] -> -> hs h_ch h_t0 /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    vm Glob.mem{1} (bA_87 + 128000) 8 (eT_87 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB) /\
      to_uint S87.v_i{1} <= 8 /\
          vm Glob.mem{1} (bA_87 + 128000) (to_uint S87.v_i{1}) (eT_87 k u r n) (q - 1)) (8 - to_uint S87.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_t0 /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_t0.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_t0 hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (pw_w_87 (bA_87 + 128000 + 1024 * to_uint i0) (bA_87 + 152576) (bA_87 + 72704 + 1024 * to_uint i0) (ntt (gc_87 k u r n)) (ntt (kv_87 (gT0_87 k) (to_uint i0))) (1 + qB) (4096 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_t0 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a__sign_ct0 S87.v_i{hr} 128000 8 e_ct0 _ _ _ _; 1..4: smt().
  have hb := hv a__sign_t0 S87.v_i{hr} 72704 8 e_t0 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S87.v_i{hr}) h_t0 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t0); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_87 (bA_87 + 128000) (eT_87 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_td /=.
  rewrite e_ct0 hs ?h_td /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  by apply (vr_eq _ _ _ (fun j => invntt (eT_87 k u r n j))) => // j hj /=; apply gt_e_87.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (rdck_w_87 (bA_87 + 128000) (-4211197) 4211197 (kv_87 (gt_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_ti /=.
  rewrite e_ct0 hs ?h_ti /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  by apply h.
seq 1 0 : (S87.v_norm_flag{1} = W64.of_int (b2i (! g3_87 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chkk_w_87 (bA_87 + 128000) 261888 6283009 (kv_87 (gt_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_t /=.
  rewrite e_ct0 hs ?h_t /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g3_e_87.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_t _ /=; rewrite hs e_n4 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_87 + 163864) 8 (bA_87 + 163864)
  (u_add (loadW64 Glob.mem{1} (bA_87 + 163864)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t); smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignTst87_UAGL_Proof.ec ◇
║  kapsam ─ 28160 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f5c15c03377b61ada25a6da872dce8aafdc0ed1faf8f48005ada1d17cf910fc7484e1c57056ec7049dbc440d2008ee98f5c1f01b289f95eaf114e4e16d0bee04
║
║  b08d56b99a2b74f46ab46c24d96d2f726ff5b36d1d710045f02eee194a5c4c1d8b2864f8096d2516d896fa2315bd631e98adb1616a1f2589f2c2ab1c9951c0d0
║  25bf15b10a4297ed728f7f681f0e9716b3700da691ee57095ebbae7dc035b15897769edfd17240c3265deeebbce6ef484c39a56919e3650ccc769def300e0f3e
║  d707750b5863b8f905de679ff12c642ecb61f4e1424c5991ac7299a539b27409cf1a630665ce437fec9ff10af65ca92e6b9751e52870bcd4a48449461bd69c53
║  710e06a8a92ea8b6df9c6ff4673e5dba758f6da2b5acb5a5012ee8a0071406a785a8a8dbf9675d8270cd46e448f027bef37d8252f48405a61a4474d8355de608
║  2b0ff09f40aea8f0c517e561224aa5340b6a61153ee97c5342dcd027f64805d69142e08902d5fe467139b5da6986669c81fc928080c185516b50deb5bdc1ee0d
║  ad0d1df4354adb9f01dcca3f7d3db2ec2b1195e8818e01026afd8e9c8896747b327b206d951606923c9cc91f722a96aa04a439f26588ec6229b33b109e1c20c9
║  6e54e78f7d40e6086eb959dc2a900585de8ef4b41c4c31e89a7cc66a528fcd35862bf3f2d2490ff07070413804a39fc9f85c40d0f8eb0cee58003f4f262cf727
║  552be686ab737f5f5523f12db986b72d0b3e622209f644c17bf1f62b351e59b45bd7de4586e3253de1fcf95da441a4fec537ce17571f699b1e86f0ebda028fb0
║  8fdf5aba851b6182f257fc5c2930918606c4b340bd1fcb86abdafd9b96389315997dec193db049fb9d992ddf0080b1ce62cd6e199dae0577d7a9193dfd62f48a
║  07be3dc3738e83280c5413f4c01531de52296cf27af9aeac0bdbc5a3c73a5cdd280e465b04b46d1400cc5c986ee2cb45db3d547c17661f3cfa8d7312d578f499
║  7683589a7ba715533a1cb184d32b7eb42a96f0f2593b7cd2741cb26004a9e3ad56cdefcfffaf3de5256dc963ce9631b5227bd78b022092c40cec04ae290e37d3
║  5833d1c8e9e0686998262a47b7e65e4d529a500a695b82c5b858d855c5f3061a77d63ffa95d389d1142934750bee9b32d155828a871d82c7511a5f7e6c6f79d1
║  0b780191a885210f745b181729aed329d1bc5571f43b643e88254dfa8b05930879f4fe3bbaf23cbcfcf70265cbb190294c8a72f4e7390460f768aedaea767596
║  b19574fa4c086c7ea638979a06c323a12856db47cbaad7642fb3d3f25d5b590ed1d5034ed9eed4b9a85ea49b5f84e3630c1140d5ba6feca7d6c956a2b5b4a692
║  6b911d952012f10353701b6f6e981c21ee35eeee13e6cf9583af513599aaf76505fec72c2aaeb98a0a8213c19caa48c9aa164402c410ff9ff5dd2b2e4b7a7e6d
║  742f943c607e888eec90333e916acf42966c506b75a732415162f1820cf66b9eedf9951e014d737990343a7c6db155443f908145c1505282c756ef58edb6a560
║  3032b6779928c9c33ed978520d1cfc25f26e6907644210d2fec7e6ccdf443ca7c0356b2f0321a8c1af844d2fd6146c965f40112157ec388b59634d314809093e
║  d549b75bef4d43f8cb4a016a37c1db5fda4b30a5990c13429abdaf72d969ea6d4d5eb1d005b12a5899fee81ec7aca0c2a6c34339fb690d0803ec239503ec99bb
║  691e656fe23a8a2a95d6909bdbc993cdf67b692085e7f3c431a8a5cc31622e2cd0026e5b644b36dcf695f0af4a33d18bc961037646d633e0999aae3d662357b7
║  b0c3a4d7aaacc66600f0a7c4e9050d5cd0d466054184839c6a8587e5e90a1a8b37454dfc9d58b3c4ccbfd42a75446040b75efec9b55a1f649bf79a98b5d4f60c
║  9a5aac93f95864f541514575358b0ab029375e42ac83fe8914c3122839eb33a8b25eb6f5e964c5b4b07c74396791ea1d8a8db64e91409c2b23ec7bbeea69186f
║  cffa65902d1cbfc50e4d5dc99407ed6802b59984078555bebe353346df82072e53e9599808125a11fa83dedd83219da0fb258bb1e8435287beb523b0b6157bf6
║  8d181ec7fce82a998d889a55f4e4acfa329def62722a03ea881dc66ade8702ef1fcacb91237dae5a8150a5479c173d56e7095502292933bfb3434eb8c3435639
║  422c44eec1397cd8abb876e5be4ea40122af87b9093d7c5531be1e4e62b3fb7a15c2abf5968d41a811208fccf8b009461a085325086cd63ec1e24920c60d750c
║  a6bdf05912f9965d275931d1dfa15fc12347d394880b51b2f068c16bc91eb2516ce5b32b4dbe37d361fa229ab0c3854a4424f19b95608cc451638035fd516428
║  70e544354d758a9765b38768e6313b8094c82b9b66a1d87ae0b89bc32c09ddc715dbf76a484e35c39a73547828d36d3c0d33acf40797b1eadfe3340f55c15d36
║  75b35a7f4c16cfc66f906a72b3f1b408ff3698abd004a151b3c8384b7ba2957f37642b85d4f841ac482e505265bcbbf817db9b09197eb15f3913c37a12310697
║  46cc7b8f34c48cb02f7f69b8193660d8a52c79a6c4d5db392d1d167932eec44e1d58ad387aaa4ad21fe1a720f06da0b446c9ee8ad8db3de6db9f6ccb7001dbe8
║  fdd4ff3ee15fa4bc1af24b524bc18b7b78427a68d2a8142b6b0e350d84edb4d9736728dfa90d6f8aa64108be9f0ef4cb2d626c9145ed8fa1c59ec7dddb63b319
║  18704899801f19718850df4352869078b499e60a142853022baa9d6f73fdf831fdc126e36ecebb7813a565b4ae3e7c6c840833a14d41a641be7d98a175404cd8
║  cff63b41e682a787dec824e3bf55fe1f53cb32ee2ae3194fefb2cb6c6b5786581bc71f2f34f40b3def2058bd78171a09020a02779a5c8edf05eef95ce1398291
║  d7eb0e14f5c739acd8a3737c070bdd2ca226f5c1677d11a5df88408e8106f249681bdafa8bc9222dbe38cc6dee423a2c8e47eef0cac65e4dfc1480a167d1171e
║  d7f4202d9e39cf5ca2835786d4041e4b61733aa5af15e9937f0d57949526dad24b5b9a2e1a14ac1b1cfd1cbbfdae916ada3d26761879176befd4072bd9225bda
║  e56b4c365215753ad053b8653ac498c2e54c9c733cc481cd1d4f95ce94b66a5feab9bcd98e293531989c1b795e336dca74010da6e5eab639beaeb1547b79e6b3
║  46707b247a0471869404d679a7ee2c292a6b46808b1e1c9c406355278a9ae47e3d44f97c8d58e08e5c6dede5f221b59f968a3919f0bfaacef7b1d386b753476c
║  52d604bfa92d19e2b31c26476eedcdda30550cfefeb3bf56045b7f5f7c0e8eb5f7ce038a35c9af19c29b4c9bee0766b5dccabbac2519ae3571dcda1b00ff27a3
║  012be34a649025b234a6044a09e3d61129d4edb5401e8a30c19a098d2ff8e40dd35fe8d589584fb86e7ddf8e76e13e0f153f7689e2ad62c6aa06b8e42074d3f3
║  96c2c7fd1301229dcb97005fee3535783e143ed9d7eb621a782b026e8061815b0460c4ac88151bb6633695684a1252a38401a1f69f483dfebf7dd8f0f3e2afb1
║  c7c7d6068f6dfab99168dc136a632d4a68ba9d734ebe43a7ea01e94bdf8168768dc3a3fdad5cd3059b40a33ba5169dba87f7dcb1221ceb948463779efb99c748
║  df1c9281c58b36099fa06f8cc1fde959f4084e9d693efa3042f64ef8d99457a41a1bef369e23ca69201e775937de2fa527942404afbd8e116e01a7822bd490c4
║  1dd66c7eee1cb0cdd9d62b196a8c62dcb8bbd13016879d059a62f60a4e9ad0c58b4188c21f36276ef5a1893608b44e3e92d70e4ac46818b019d68d7c5f119519
║  b963978b95d82dcd0fe35dee4d6fd9e03bb30c8c9bc10bf3302ab9e970b9eaa90134b0ff77e5e5d26c62dab41daf92410db469ed80d3e26367c5719f98df70a0
║  a7d34e3aaa1ef7f345deadd3412c36ab47f1dbf66c2ed4624e42b38c4c1b2af7bc0df9313bb42b3570b331f9aed0f3f412147168ab3902237b978e409484ad2d
║  fc882216a3d28e77bb07f18f89a0a58e68ca637a17fbe65c90800d3b68b3b46662d0ade6aa0ae25c2580b4310e537b66d5cbd966d5975548733560040d93c2c6
║  3fd7922b3a31f432fd14068a21d2b0ab18e82409a6cabbcac887f4700e5f7f469bfe70a9a49d083696ef86dc6d5878b7cc19db239e29a94177ec7aa108e0b919
║  0be69fbc1eeff0ec68fb7292ce6080d055e0af97e804f4ab462603b735e57558a9ad7dfdf14cce7c18dbb758bf25350f532071e4cbcab0e0534401862ef5cad7
║  fc6a8305cfefa85c6c271bf7bad6278d92f9fa03e9664bca18fe4c64a39f16d1b3ded3bcee6c95050f1f7cac3475f052968fa02c05c5592d99dcb0cdf6e99d1d
║  322d76a0ec566f11d6193ed0afbb87d100f95e7c37f98432f103d2f8f980b1553d682262db478ba2a9a75e41905ba3467fab3fa730c63c478598e517f9bec088
║  fe15a047beb882ee09ef35bb4ac0dba393e70fdaeed92a325b6e1bf73543c16f5b2abfa53ac1c458e1c9d8b6b6992098de9ee3ee3b900e54365945b01b7ed121
║  1bf1453079a7ee531a2eaa01aaa8ab15eeaaff2f6b46a0bc89412f9ecf85cd944c55fcc15984f414a1698691aef28828d753a42101c110014fbddad278c2e2eb
║  6795b9a18aba5930abe2845c52d11768b5383805e746c878d6eb63d7769dff13d346aefc7865cfa03683307e32b429d3969e112a5f8ea016fa819da70223f688
║  a9116d486b2d24822c5106e75095828ec69727a23711db02ab1458f95885a66e5dc7923cc5f42a96086fa90453ec5e7c48a42a41f976f25a179e8af2cb254414
║  5a061ed197d861a6734d63f35c876458cb6a9f9a43fb2d0c3f6e8982125be170ce1a20bf719a9c57969d8be744bee6786439791784fe74b9a4233e1768440fcd
║  2fd48ac6b33f47ad5d6c07613c820fd6f0a1bce9072c2b1b7e447e14bf24f435d3cc40cc13f458c775cec0bcc68134a5fc8bec46a10ef4f8ac277e83f58fd9d0
║  fbe156916b83900d28c82b4d6e1173c33e0af1abdefdbb6e30489316d4cc99ec1f527cc6236e33cc64e8e2c124b1958e8f5cba3005673be326a8d108501267b8
║  6794df888b74a1368e22cf3cf4bb47512813085e594edbb2b69fab3152aec3342751cec38acd34a585912ec9fc287d55e31489aafa73c7e2cac2e9e48be294f0
║  0f8b5f49f340b3d64cf1fb7311aabff3b779c53fc8c085e0f2deb8408fd4df8e8be4620b684cf3f7ee4433c83eb7cc0414c22e40618985633577ce564c51ee64
║  280ce7e3ab5bd6a9421d3d086898b849332cc05f9c24e8d17a7fe60599c5b5f1cda470d8ce68f5248626fed0a29c6ce08a8cb2b1bfce251c891b3fe043529c7c
║  510d3c687aa016320358e542496b37021a7bc6d23a3c3d723bf4ac94b1f9245d46de1b47cd1a6de5850f330afc41c5aaedf30c6acf29e43aa75d193626e8a504
║  b15698eae9b6c51220211e151fe19f3bf18032c1e662b64a82b250d049beaff3af1c87f8a278d090a779e4ca24461291f96ccce070196bdd5132d6a3cb1f5d6e
║  25ebb8efd82e8170c4f11d57a7a2b91fd1dd276b08b11c9df48125a1b7ea868ca92d9bc47913f2e1b263a60f263b694aeb8059bd1f567324051fca14aeb4aae4
║  e3f256b6b54c0fce926297c38f1a89da12ec9c545f2bbaac8b8d02ac9479b1548473c30dc35486991dc2f2a4958648667e972d2a04567deabb3bc63c58388c19
║  0f9eeca83e7519317c996975b0433c5f46b8ed828b71aac7564286b97303e429c837b5c0067bf3bf3394b66d0c917cccede655ece587ba5730b76bef250dec7f
║  dc26bab56f69aa5877f425d56bf86ed22dc7b031a7421eb5d30a9571d54cb5048609058a94ae0b75e5a446208296c82c74c23fae2fe0de8c596119ae58f0bef8
║  87f6cfd2e3d2dc4c16a9215f2d416376a822f91c731992b92bd23528f1d85aee0bb1263b356b4526cae164e74a1ea5e60ec1d67667c03a9694cdcff1039d03e5
║  3868a54a2d37056c74e1ec1f3fc9d8dd6d56d44a112ded0d2be5eb1839b0a0e9fba64db473b178381b527b589c2168c1cabb3bc44ad7d8e4c8dbe41a58055c40
║  c8aa23053d9b0f579d748fc3a7f99389dddeccb63cb5b4b1925223c40061f476f1096bd31ae72767c761e8930812a563f8ad95cc09a39eb5c1a2d1eaa413b69f
║  a78baac89bd996000398a3b063ab35274e634b3dc4ed38e95a7b8e8f7d330cb708a19feb28128b9a1c91072bff253017df6367a387e90889c1f8e0023641d05e
║  dec9bdff5b69a6b1f81dd77a91741400d4f0a799efaf2ccd2bc32e86a4125f384faf5d9917406d9100fd107691aec1d9fbc5f5fc9c4562f1eccdbb4f8731b238
║  e35ff086e5d5de8dda7264d71ee5e637455a010f76f4d081b06c366537f5ddc7ec2f7cec9b119ea760dac59aed1df32b1f1cfebd3df7a35de039a5324137450c
║  dfc610b75d9b257c2ea7e079094e5d113499cd36c3580803c9a02f29c61e5c4d878f00fa550bff15d0e1bbb08329589e6b69794b619c442b6de38095e010975d
║  1d5a9eaab21b233f7c9fc1cbccd2266e9ca1d3dedf04232f75808e9da4fa02478a9a9fa2aa1da0ae156b738be61f353791af0000000000000000000000000000
║  0000000000000000000000050e151e25282d32
╚═══ 1 ═══╝
*)
