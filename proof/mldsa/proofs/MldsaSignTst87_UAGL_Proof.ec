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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  48d34df98720e51d60de6658ed2c1e2751808d407a1aaf90f100cad992ac4726d6c5d281934a1df8e428a5273033651dd43da9389ea162c71ac074ae3649ea07
║
║  f4f63cb948e7360639ab3e5a075fd0ee34e7a392f1554aa55b1729303e46d1b36be5eecd5e8c7ad67e25f806400d6d5543820a7fa28711e6f89c28cd42458441
║  f8df1d6d8b7859ff2abb2e6a2ce66a411b7fa1313ede9c93ca56328c537d56a39aae1ccbc115b296623165bc485c6be3f06a9d4432de871e33f231551857c2ff
║  a3c59af82ae0cac7ec9fe3913a45ebabd51fcaf46137d1b3fef02b405170695672ae430bceabcc5efeeb6fa30315a855eb669b606a1c4be8cbe4c8f0fc06adb9
║  4eb49e8fe308f6a6bbb1e959d8fbb9f154db46a873bcb33d45c7c352150e07fa7807d3f103420aee888a93d9f06f6fac74264218aa426f54898d8dd1806a340b
║  0d70497a732eee42fb43d1f03e2e31c74399d24873165fe5dd212fb930acc43ba2e185925a7f8883920fa36c8c4a4c8bd62985f201dffc27608a77309f9e8185
║  e0045b742f38f18a4ef6cc2f9e6df101ad803c80360afad7540a0d72e4c9b5c8486d1ccbe4a23b46509f17c266e19916fd0518aed94164d0dda74c40ec64ca27
║  228361a341d16b80df25a466237edd18a788e0bfb34534ef87c5e4ab766435d8f28e915a529542968f21e9d61e93e4c45c9276871c8c6f83e304248cedaf4095
║  c3cb40107be97278256fd4964e494384ca212623d3a14ade985dfd07cb4e32dd2de9f95ecac7b78bb5648c8e70b97de7ce238d55d67d96682b90a84448afb3f1
║  d6476ad2fe9104cad06202de333ed304062a6ab970ed9121824329e5e1dbf699e54253a723efb7b4b09e623966dd71ba7fb7f02bf4f490a5c3213d9963b2a746
║  8062809d00aa0acbe31bf6839ac2281e24c067374ad0063cf074ac79d0ee8861cf3e37d4ae503f9d8ae2bbb7fb7059d5bc0d4a946f9ad02b9d475335d904dd2a
║  a47e33e8de1f4ca3285fb55b3695c97169dbe9da17ecd993940c31f992d6f76b26850b314ddac565a77edd838bdca0e9e4280e914df08d5b7a46f9ed86377433
║  ed44893a74ad333d12b7ac444a2425a1f27998957a740a477c296c0dd19286d2a91b0c6c7fc95f9f9430563c51c44576aba555eab31b57f4d29af4f0ab0c8879
║  3d0fc50ed1f72a6385d5e5a5230eeca8803e819005a60e46e4e11420a3d8d7acef2fa579983da9943670564949bd0890edd6471887f3e75591bb8e2555239cee
║  ea3949d352415620cef4d6bd31e2947b91e9c34bbbad12f9282f91db798531e3c113a31afee3875ce66057d9695959b221b5f1fa83c1a3e059fa014f2479af2e
║  4dd9a29d725e78cd33639a71027a6cce09d5b492506203f12d46160625c850460ee9653172f1eec96d916340b60197d51a482fa8dcb69751d3df9d124040ee18
║  0e7d0c91982dee7bab7b058d2f4ad554077e9284d6058effabe3074a3d59b7205af4c199a45af7ec2485cb1e2321e5a7a1786b7a40f8ecd675567f5028de05ea
║  00ce65f90b9908b03565be21dbf3fae7ec956926a6e536ece03de18a7536cd63c8f3f7a8f48092e7cfc8218bff337cb2b04d1212a6445120fa1a5ebf101af917
║  323e962d5ac46130e7ce8e79bff41292198c6c70b6f64a6ae1a21ced7ba1e2d9fd63c62fd745aad7933f0397f49f6b0c66c4e44d81695b42499e5ea808d2e9ed
║  ef61ebdc720fb9cfbc6c5a529d91d2515cefb9c18b8cf759e9fc3873fb13fe5a306afa2f32db47356f021e54d93fc370b66e03ef9998c873ec78b4ddf77d2b24
║  ff189564aa17ae06279e628edbfc0ba1d84008df2f9ae2aa5cafcbac5df32c0d7a30f664fc184ff7170e686c5c82faa5e64ca7a7d2d337a2da38f24ebf638941
║  15f73bbd61ae5ee713a3a701141a45ebc3553ee70a101ced20471824fd0588f4b0da5c9e948144d9680b28931dc994ad5efa5255ab702c2c8b0c5cdbda093052
║  2b33118e61d06138776475f4409f85aebf1fd7db1ffcbadd186836fe28fa208e1f1de5ef20d6ef40b1690425297750d732ab7c52b6faa63eb5b9471e7d9b2713
║  a47f0ab0a7e6db552eb4fd783f1c48985ceaf0bc79fbe12ba6e5802945b9cf9444c678499755eb0a0c27c6a7026a56287cc09a31661bde0779ed619107ece613
║  76fd677953ae44b4a9546faf6d6e4eca0e60e2d8adf40941bc878a8acfee397dc2ab653627a0bf64940d55ea75aa31b1d9795a8e54b07a91af7a06692db4df31
║  6480c2e1646258cad767cbe361fa4abde2fed4270cd8f329e4f301449c90497347da5cd342e8b4cdb67f3c8fcf974e133d9b041307a9c6c5c7c2e33117a9cd3c
║  fbe6554dda124a8fe89f6da5cec09f2b3bb82d10e0821a31c15de9c6240cd8da0a0cf3f8bfb6fde5666d64d74e2482d4bf696b64696d6b65faeccd9e5112a935
║  d46250cd53fd44101e9949f70b19a4c57f1b7a64dbc82d828551721e37cc7d6571e57766642eaa0b248a23dcd749de83089efee9b8793d93b8162946b5111e8c
║  acf1f008ba4b36a93af6f06f89e713b83c2f47568bd1656359cacda1b2dcba2d826ee85969c5fbedd916b86a83cbbb4f595cef698ea34a4adedca8fd5f40a85f
║  e1ad64b31daeaea03fd568786fdfd2fdc22c2d1bdedf8bb0048430f553368f52a339e3608edb89aa9a0449d5b447a74dfc3bc9682e6d4d56aced7cd85d32260d
║  daafcd4216d8cab7b6155b23c2cc7a255dc1bb1238b9ea3afd8bc78f5ed0a7af743daa0a1b49f3acdcc71db3ff0808a30cf34d4ef69b6fe574b6620d1b12b640
║  4cb853a266cac7acee1c3de2d9b549dd276798752a160686c3a12b5b42e730d04cfa57271079afe2695924420e832991011573cc4db479e0027702b0d0f8389b
║  34e789ff29bc6f386c2ae7475ae563ba42a2df9f019bb73252f3b52c1e9019aeaf992a91ad20a8cc251f4310e8133319b9fbe8b0e6c1c6d90e2ce42f64a8f26b
║  2576e3846b57438e23747c7f948dacb135abc5dad20cb51485994a3370ab8e41c16e662b95ff3150d2e7ea47d50dd54cac841c9654244952ed0378571d9c01a6
║  5d9d61685be32dde53829c155f45c973d04fcadd14c19434ef678e8872f309040629f485d8e9bc95d5248aae4f31b3b40430092a84fbe62d66576870ff4e3382
║  6d99f9e546b1b1e39624c02f5ed60506334433a722153f486e01dd794f9ec11928dcd831799d6358b8f71f851cead02d9c5d833287368f8bcc715f0bb4defcca
║  db95a6dc348d1919ac744a7561835b82c5b210e6a002f8bd16b93147e00d58b1beb7b8c41d84106c02595b27adf3b335d5696a5ad2f08d758d9b0d9adf7e5e45
║  3f2e75004b84a2b3bf8d87412f57443c305f0cb5325b43da1ad0c878cabdb4ad0ba2b9dcfd3f27dc42dc12e219b3a2ef039879d0a5c287ab76a9ccd3a392a5f4
║  f15e9213fc7e0d32d7c9a6a3d991c634d2e29dd63c4044d961bc27f5d70f09c203c0b371630c96f3ec134401e187d1177260bc81ca7cc07ecd2198f9fbf07a40
║  b26d18fac04b8f306c3764275a0f5b2bdd4dffd9fcecc3deea5dc46d2be63c813b9cc35c061a198ade7181c52321cac563bddfec6fb4239edcf478e899065d5f
║  5146a038d15d3670afb0b89f16f3eab69e298fea7f62b402e08d2f5536a7835809c9390ec6df6e0ac532ad6cc5a5f7d54cd1fa79fa468665bcbef89a36e8ef7d
║  e944997b659c34e26706f90b4643e23c564eff3508035cf7f4c8f1f0329b03584b99af10b1e377acc077ccb10a37f9c0978ad7ba6256165f467524466360abb3
║  732464b4cd17c36d127a8e8ddba4222c782edba8099b1f3f5d8d3cc233394e087a7041d35c855cbc2d716a154b3d9101dd7c4cabc5e02c5c3b75788657545cc1
║  f2c651e6085a2e4deea12867edcd64b03a45552ea415f45780f28fbf4c15ba3956ef62caf35a380b9fa94a42758bd63f5f461055337ebe986171fab3e5cdfcb6
║  4bb58a47565e9ae949589c483a319054e5f04a6a14c2a75267f6a4c3981e0f6ffed26738d9c5de9e45766f4ef3f46a67ad003092ea69ad0374e58ca02c5501a1
║  b51ca6e84586cd80a2712d6fb28b740e97ef20c9266feca80e1b9daa4c4506838e136ab44c92fc33db57dfc1986b2c49b138cbbada627821b08b0676bf3d111c
║  b8d884ccb828ef1fd32f65b12a8f3419e0d20c5cd968a4dcbd925ea78ddfc76f9d92688aab73f15172afe936fab5006fc65adb739a4568cb54288086d8382089
║  a9a3fd870773003cf868302b42ed445045d171e31ca146749defb2d1197f480bb244ba2244966ddd44d3f1293e1de1f5ece5c8ed07de2a07b0c348361f82f34c
║  a53ba1dea9d3afdbc9099d3a361485e62264173bd53fee5b2883e741370b2d0fccc8c317757320f826f13aed950a301bc65458fe0d23ea59d98ffa471320e15f
║  44f5dba1affdb6fdf15768416180f233bbc7dd043ebf54ad576381a6013015be08f9bfa45be36b5f1dcfc3107af90f9ddd065959961bbf1c43b6a2257d378929
║  1c0875bce9bb57be63a561d5445665800635d056bcbc72f505213923710dd708f5db28cd847b9dda9ea29ab01a970a9f295079f41a59ff52417ac8cd2601a7d8
║  e315122dc231e194fca3da883c687e2395595b76ec01e2f00944f2688cb33506237f8c922b904f46de4580324fc4aaa8209493645b3dd01226a1fdb08b450fff
║  e9baf895a1d08dc6ae0f3b770464dad4977d9f0d987e26e6f88a45296f8d5a72b132785cfe0dc09e24ee31df188d18a2942d9c42369ae6a602b76f43b14935b8
║  7417bf1012b9e9d867042b431d6fb8aa7c9c724818a60057be89b105ed4ab7543a51c4934b3b699045686878c0c99430577726bd7917e578bad597f1b892e6ca
║  1f9ca5f8f4d2ac1fb21ac3e72ca9990aa723116c09248a59e2456db9cc2a37c90786f18daf25e0bd4c0d2db5d0b0032dbb79205c82d092d9486d32f48e1bea8d
║  254d465e7baaa931cd3babcc3693338f9be9741d3243908aefcecd3ef31a208b85d7e98fbdbab1654e1181f0840e629c72d931b96e7256e6f5059335634ec927
║  f3a94e4d5a98acf506a5c080515dcc69cf90e220a503df863e5b9fb852d43617ee5bf19144359281001afe2e98d2198814d5d34f0898205a60658a56a02425c5
║  5a8a3323012dd813e6236946b0c3f9570bb47adce3cbb7ad41a2558c0089bb4983668348fc19816b92c5ca641987ade98eef7bc5765bf841b29929bb28da6a6d
║  9ac81678e6b4721a4e7c1fc2fcdfb3b03441d0bb02324f96e0aa08782bb466f0dfe56be8518a3f05281b8aba2afd07885bc716d6f42e3d45e8a6029fb884005f
║  3b2cac08d8e24be3da136929313a082d1b98fb48a301a5c8167394bbe0c3b9df259fc3d8ee531aaac4976a9ed10861e2c66d5e74c2310d84ccafff4dd3e90893
║  4ec3b46f537de3a65ca2402c20e20d8933795b7bfbd0bc1422d4d617d0007188360acee545c4ac05ce55c0b69ee34cde92cd2e0c37274ae72aff2206b27a6a1c
║  f83c3a65602edf95ff6ee4fbb58dfc328f6054680e0b9ebbdada8b5794776ae363e1315dc091ab6359784b30e433b49916c4281a07174d76950da68335ecf725
║  3058946367aa46208e8a10ef43205f72ce1e91567f8a8c06ec60b819c5060d089efc2b7b477ef5a0de353cdd385c725abd620fad1252065baf873ffe6ff83d2c
║  1863d22b6dff66211e3ce26e9884274d9f877bf13cc2fe1204a7f6f75fa2988b07cbe473a81e21ca9e46e8201a67df29c8e4b1726b6f24a05273719988012948
║  58ff7b895fd71a3267ecab0084dcd2977ceba135604e813cb0afbce096dade8e668203d5c52e6700f663c4c6fdbc11acba26e92198b53eb7f767f54c5f9bc801
║  1f1b0b9e049948d6e7c977bc0f7b53bf2acef19ad462bc14238fb38887d454a9db4e34e3a636e85723e61331a9483e80d3cdadb01e1acf95bb4723391b146046
║  2da3853b8b9aa9795f2aa9adce1173a5eb577dec491a11200e18238a325620c7479b1e7e3a6dddca07f081d20369e8bc69f3843ed57f69218e494fed4a61a9d0
║  4be8f97729afa7e6c38c69690a1a4358e67e32a338cb470d14023b62c1bc7ccd4295245671317eaae40996fc2c513bdf134ed7babd5acae82e5be40e4c199ba1
║  a9aed8015935da6b2f04db1de84537dc385c29c51476e0930502fb1dda33b44e6ee52ab06f090c9c33d6997ad4a3bf746636c00d0991c76b8896d019b855bcd5
║  89a9d5919679d64e544bad4ed12fbb43853d5c62ea2f43e637c4b49ae01464d170641928a4768d327800cb0050e825cac66b03e38621e5e2097a164a2c35c06e
║  043a41f48f13f3ab5e7605e8c98b370852edc054ba2d6fb23a0f0d5acec9955f8f04298908ea0bf10ded4e3bbcbcdf94fdc807c3d17f026e539c662165d061f1
║  102415be0d30a127d026fdd220d8a2a880ccbc6a0c3426a377700d976e64bd70f95b742b08d60e49c8d44ead05a7e96cdab5827d888a37ee94994ba99f5c671c
║  134d536e727a82adc2c42d6893a7acd2e7fc191e38e0e3fb18333f6b6d759fc9e1e6e607809094b3c0c2e70a0b1c3e67bddf586b748eb6cd0000000000000000
║  00000000000000000000000a121822232b3238
╚═══ 1 ═══╝
*)
