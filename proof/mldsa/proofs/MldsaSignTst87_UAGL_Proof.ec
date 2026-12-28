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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  437d7b5072365d9c9526aa944f18f13dd5477a2105d4eb18396b1753ec5c9fdfac8b9beffbbe228a2b9aa984fe3b446a7b520b4e4391aacf95dbd38036abf706
║
║  11533318b74147057a53d3fcf158f8ba6de64fe54bb7644d2ed286f82d646bc239d70bf749b677f8f8d7923906f98d39ed15e6272f2cd18d21281df57aa25439
║  c58131c75c001261927dff7ba5a2d4307c2b682b97902e1689b8cd913aa9ef63020ce638dbede0b6b44aa5426532eeaaa179a05808b453cea1d7db8b409bcc0d
║  ad4e22ad9c58e154d2291e906f6038c4ed92124a6d1faceb186e588def34d6a7b2a05af05c83f7ecc7284165f35e576b3bac8fe5d55db396c6c2892f4f647fdf
║  96ccb48ab903620fa9885f44dd3bdf0dda5131ec9a9f1eb4acac1d374df4d9424d7eb39f44527ecee90089eee326f8cb3bb40a876cb4b03a7b7eb76722ab6eb5
║  8c92c79b9b444090c5344013ce1a3ffbecbfe0ac7ee2bb224defb61334110176341f59ab34e3f36f42940318fa60542122f26fed3cac86286dd88224f56006a8
║  48625887dd820a98d4fed72107caed693c8a0ddbd74758000d11779664f41b713d8b51ee78b780f9d9a2d5ca074d9fedaa7e67eb17aad7b4824d16d121189068
║  722e15392e6c2f17bec8af85ecf8192f80a8ff5211f4b834091dea127b6c2a59139cae69f14ac15f75e668fe2bb0696aa78a009b7c9a927a0928ab303cd83880
║  614a33bc00ad9a1555aefb6c85bf42c455742f7e0fe69140978df25b7d58cef25a143215650bb761fb1e19ae6bb6d0a16ae09abb718cc1ae3de3b9d504af22cb
║  a540f10df3d65c20766cda3aba12620c3b4eac23fe54a78fdf873d07ea88e58326b1257ef5c9660a4aef7762533bd57e482e96135473eb995933edbced301b4c
║  fb4504bd44be8579bfb89d5a5feb8e14eb1ec12d46b616299f0cd0f2f627002d29a3a5f9fbc77cd076e6acd5f70bcae8294724b9fc3fc872a379be137adb0ce1
║  5ef1972d93e3bf2b1d80df082ed238521d26110ed412a5cdaa853cb741abfc573e1b2b88f7760f9641ce176e3d7c3cd4d23aa347eb0ff435ed412fc05978e8b4
║  8fc4c49f9e38adec73ece4856c693b086553a0210acbba0182b59a1438ebd96b0175a6ab3dbfd1d7f0149fc8af868c3e9582b1d94c06302709b460aa4c0065e9
║  32a1cc2bf44a669ef151cf795bda5b16e64337e08261be2c321a58fc24435d10a8d1eadd58590f7689c8fa05fe4b69a89d06775beea3537163eca2d48017f3cb
║  29461b7d7a5f2eb84c9dc26168767853d71d6e2259c92ca6fa0f0f7232901a43a444a7cc63be287980e6146c6ee2f31fac6bfbc6498800ddb11c472b87b58c40
║  4cfe8163791567aa4870b7959cf267f5c2e6231beda2e7926b11375037caeeb56fefaad55dd9b268cb8cd48ff4e55449a35bdcd873fbbe8cd32e68bdf83e7912
║  04f85f743fbba55d95def6804db75c6d00c829cd256bf33d2c82d2920ea05dede5cb67d44a916d101bb8b3038f5a474c99c8410bfd833d12389bc680f40a12da
║  307f89d4d1b9520cba40b0673cfa59b5af4341cf0c0fd3fae7673d8ac5c5bbd1a19d205b639479d1bebeb497b6cd91ba911392a23826e1964ca793d2a825bc09
║  8729f84c45a7820220eca1804a28e30d0f63e456086ad0bf6852b4ae6eb1626da785f399b43854893dda3c77b24706c611f52b0744a53733cdc26aa0c0ddab54
║  b79e3bd61d5a8ac011e55c7a322a1704c24c0341740e4c24d3b192d044128ea8f0ec7b9b5a81282e0205b777e108ec4324b15f02822776e12c62e5e2b99084dd
║  b9cc80c14181d4ce14505add845d1cb6e818a86770e8b638e115819c26e23dd16ed09d219b0db0fda8773e0e9aaf3e9527570f179ef72c28ec198b46a218db41
║  badb37b087390a4d9f465f5d0f8c566698fa054974b972305830a7e4315b03595596fa5c3adb2ba37c448d7f758ab8e2c278715a5f0514afc379d06d436d4cdb
║  b3cfd4694fc4cbd0965b9bc85d5879cf5cf420c00fb5056d63e1c4f8ad0c3353ba75be2649d8fe78730cd7ce8964c1356008604e045e97a1ebc5f5bf747470e2
║  d6ece89f6556b29624d1eab4f610eebfe850c88248bc6a18744345b0e6597a9f3e7fe3127b043a062a172703cb29da80a96f6900bc4043e1cd21e51e6b4dddde
║  0238bf8042476670aabebf04dcbce72ad426138d8b3582f08292989a4216763fd82edc2cc58431d18aba0b959fc231c95440ad79f3a07905e3803206b5ff2c6a
║  3334d4724e9b416b8de4c8d72433da80079f607389e4492f051a4cddeed28ae9579caa79f492bcc1c31f1dcfcd2073eedf817b6567eafbe19e8f1cfb839f528d
║  9b584e8c580a61631a9fd43b9605ed2e48806a96bf79a5e8587c165cd0bf48c2943d4956c37a3627d798e5a775e0a214f161fd6729baa6732084718439522627
║  a1575c59c41187a43b16bd0cb5044b84d98d53d2a2162bb84d540810b599c1d4a8e2522907e05fcf3268e122edad651418e286419e4ff4564c86b403bbdc85fa
║  a34b3f9166b3a82605746dbff46ff3c15b8d2e8f0eb8d460cd94275d53a80eaadf44d3e1ebed57ed06243bd54c8d663b04fffee292cb445b92c4c9f2bc678cf6
║  cfa9792bcc0732fa9d4834d2774d46f971aa9725eb2df20fd9a9468bf9b06a3ce6da87f51afa8d8fde536ad6c99ec45c69a1a2a9e752691e2a24244e1accb330
║  0596632a8c5e8f2a133906a61379222b497ece60c42de360da3be0c77fc3d1775bcb66b164e6fa3acedad7ff4d3b673c0b77fcc149dbb97d84c154882a652060
║  3b3677fc21b692bd93b0075b45fe9b85cea9381ffcbdabba0f43ca47e6210404587c66bac179460b91fc0dd8d39f4b13cc03d2c881056164d943decf37cd5221
║  084fe2873480c6c562840053d604f77817b4d0d6f1c1932027732169a10f5f55fd43f4bf4162810d18e166d7c9539afd3637dc9ebd76d711cc672d3830edd8fd
║  e8ae3d297b3abff63251c597b328aa5f01009d21b062de76444643f01f52f300615e423d66fe99bc5a78ec6c05433b7099400ef32c480d1096a3f9f4902f8a6e
║  e663012792295066a39a01a447c80a106ca78a42363d282472ce0fb2a94b6080f5594a8c62172c6d28210895d9517e6230582a77816a8773ae802cc42fbf5904
║  30790b0bc095d0ada40a90f6b5127aa8f63fe8f1fe00a5efa81e81faad0a44151b03d6774d0e229c4b38419bb11d535862cba4c2b2ab784fa21f3f9c9e4ba158
║  0fe596820be37f08d2798a76032e6ffa032f22044e916ceb6e53deacdb5293f73295307b1f97c8cf04e400877253edf500584ce33821ec7c5a39b28665f41a6e
║  cd459b2b2f31f1d07847ab1928aedcc717d5a3d9fb12060cfb7cd275c10e0a02c36fb21a9da289032ec40619c54f344e1f37246ff195b4950e028621ac55514d
║  b4e4102ff855a3e07f6701805b1218264170cc0b78dcc359d537304bea5a009c7fdb971ff4e3d246dade3c5b5e652db6d3d1ab70be0d321287130d3450fa34be
║  87cf892ac1fa17c06c29b39736c19efbe9c69d5b7e7bfc4243b898cc7dcdd2d6e1b060f9694325d9ff751cf78443a16e1145fae4f224acff558054aa6d8079d5
║  e4775b75a93b4f0caed242f957967b48a74b0b0ac876a48916cf8f340a6d25ff840f434c49c27710e3593b2af633ac3306941339062ed35c9b3bb7a2952e0f18
║  29e196ae1b272d5db3f276eb546427709112d50340ab9dedb9d86d92001375ee7ecf614220de9a4e926fb592b24f7e58f55710db16b39c8b5895e623decc70bf
║  7143da379ebff9382e0d30c9fdbf2985fae4134fc5168aae66f2113931d165412f10fdad1c0f3fe458732062371b69b34d5f67aca3ec20b4e878437feb19a695
║  54e6a2df0872a2695b331db3627882043ce3a0c40133112782c37c261df7eddac64f94d2ddcdb91528939e13b72d335dda0f6d8b16b32b3fd0a155218126a63a
║  0c2fc3378506b7f173b21918a3fd79465f91fd52334111bb4035a64f4999333307435882a71e613a32236e394fbd193dea9a13bc950a8e15ff7de53ddd917e15
║  ac3207251955d330b2204c9a8b98d059ddec189fe43d127860e4e3b52ad30b7faea5b1b12a7e21cd259d883dead0792b038262dc31fa0570238fe8f713e86a49
║  c94bccc79925d9a98b95357f3c3bac570c86f1660fc8ecd102813529ee57a3c7891d0e59112e534280cd1fdefdeb27dc4f28a37805c7d8005a2c27f104a8d560
║  945d8357b26ce693eff6a53fadcaf2e4c1e5be6a5d8db541ab665a83ca7d14ce81d750ae59b32adc562f714a73bae0b56b91bea1439cd31b169babe90546b416
║  65f42d0538ae0b6c4ab20e84826cd391423740905e324359a6f2359be328df3aabf630a6ce14bfa5860e67517f2651b9302c58b0bedd536cc7ec2e3b9269c067
║  2682343a704cc24f9785a77b325a9997a12a176a2a95731868e2a4e9708b8f426525703d60110a2b33c1cecffb03517213ecc5bcd913a7ba730b8468b7d1f1d2
║  246275a4eae725bd532aa5b78cb64ba3f91d0d9e2f3a185ba3d1c35df0ef2a97d212932260cc859c646189cd28f9aca7e2dae2227564d0da19f7fdf2447550f7
║  1c327f6036453a6c47fdc2e36e3a3ee8b4d6920ab312457938b9bb77bac1510fbd5ed96bcd57991f2b9d6b2f7aedc807e4e8586f2c8906dc6e244be280a0dbb9
║  ab9bde404971afe01e741b93f5654b8f7b4d2783d1caa6be426ca731ea3d97141f19fbc4433d6fe54bbb3e729a69584ed7ab2b7d5c52bca735bc9868a002d245
║  a8f5c798f6031265c3a8658ead4d7d5574a5a5dd55cdc9bdd1d6db71167b334debb08910118b2e686c5095b39e78ad9ab832838ef69f444d8390fae0e5aa12ad
║  8dd14f69d3b0db876841bf2ce3a0f5bde3afc6fedce501c9fa0be28d42318f0b07ba6de2c136a47724f7996bf4324b00a8c7f7ec6463c4e02cbec7d7166f151e
║  dfa9cc556a0deaea25dab62f3ea34ccb442fd646b41d9b8cedbeb0ffa27864cc2f0fbb6d4198e0ab283d5fb6a8b3761842e2e00272a9567f0bcc25ace1f97307
║  d6236ee98ebca384b3caa19e86bebcbfcae135b1a1411bfd046e92072ab789e9fc2373c65e8f5a2ce46d137ec2a3660a6a716459ad9d0c71b36b8afb26334a52
║  d912ccf2a1d3d82ef6c82cadc9e418a947e76da49990532fb5bb66d78f8f6e4906675a84bbd9865dd8e18f82f88653ec4426aaf4ec0fd100d196b49db71f7116
║  b22991c064f5da051acdaf13348ada4e913087b52a8bfbb5b8750d5b31f11cf73cccbe8839cf2293905f4f1bdbaa339860df39f2a59180b44bd57880e357dc62
║  0a94c6888283d1566a09ab04b0834216b582e35700a51e772987336bd7be70253a19559ab7df397a74cda6ca25368629c6395bdc14d95a78d7d843a3aed1de39
║  b73d6419ea2ce5c240fd40e4989ee6c3df79e1c7dc3130f350adcb04fa7f219bdcb6fe984bea6aa550d6a16a0f16b45e19309ed7194b2e00ef2d76499d5dbdf4
║  ccadc3866eafa5b99391ba8eab508ac3c426c537075a453763a232bf92a6c03d542eba2ebd154347687b4562149fd9608048508e9079039ce4bab2ca6261a5f2
║  e79b2b0781c367e2a6dfa044642f03967d49e4091f11f5bce01b27a5fdb775c38da8311c536cbed77fea3e65db4cac0d93657b31a07544ddbe7b7d53788d6e4c
║  d498a8cd65f18490b3c358aeb0cff392032b7e3b9f47afc520407791137414b31e10068f9a472f002f0a2570a3dc629e394192fe98525dc3e291e5d8e37d3d70
║  f344f244a3ed53d1c42d5ca51171a6dfeb7f12bd143dce45f155040deec3d8bf58075284e9acd5c0b19b21e98c51bdce6edab03316d5e554169e2edc639769b2
║  d2690846c450791c1970fd01cd7c8810826070126b70ffeee8e12eedd1c91fef2b1802f39e1f3014b284e4d018ab1c81f7358abd63b9cb44f068f3bc897c7149
║  42cad0e619e5bf1a726b2c4700d44e27baf787e075a787655bbf8af32f4151f6f9fa030b62515794bb606ddd5b07d54480d4d7f82ec9be5694bd3da07d5deda2
║  fdcd0a7e932ed415f4916e36832c81d2e886856a7853320a6cc90899c4ac8c594b2c0710b9b4495bc13305f34d7ba5e22f607ec3b49c2b04b42dd0e09459d9da
║  63ede076a166ba73d64f07dc8c69aabe3cbda7780cebfd8205af569f158d625f50d9f74fdfd4efec768def9ce00bc4feef0913a093a88439e861d473722691f5
║  b4b1c31eb91647ef4d0763785b87ee1dfa3d2a7922c826d55e34f2371f5b7c6a1f5137e64d82b1301fd9747cc6989c6eec6765e82cc35730c648517b9ab34b74
║  2f2a12991aa74b6419e003e5894bae683c0c730123b8fe6fb46d781c98b6d4a49cba43ce3724eee1cbce8dc37231553773d638b5c3396e15b22418dc74655a27
║  8adc5d185bd6c6d89565e730474a62ba62aa668dac520fc60514f147f612297b94097fa1a58bc012fac7832630004cdbeee85156d19c0668185908275083f668
║  0a3b5585919dfb024159666769769eb8040a465c7bcbcdde26485970729becf9fb090f999adae4f83b3c48566283868a03292d93bf3f85a1be00000000000000
║  00000000000000000000000710182128303539
╚═══ 1 ═══╝
*)
