(*
UAGL ─ MldsaSignTst65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* One attempt of the signing function of ML-DSA-65, second part: z, w - c s2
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa65Sign_UAGL.
from CryptoSpecs require import Keccak1600_Spec.

(* ------------------------------------------------------------------------- *)
(* z = y + c s1 and its test                                                 *)

equiv i4_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i4 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr m0 (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288
    ==>
    S65.v_norm_flag{1} = W64.of_int (b2i (! g1_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_z := at_z_65 g1.
have e_c := at_c_65 g1.
have e_s1 := at_s1_65 g1.
have e_yb := at_yb_65 g1.
have e_n2 := at_n2_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cZ : cov [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] (bA_65 + 71680) 5120 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] (bA_65 + 109384) 8 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288).
+ by auto => &1 &2 [#] -> -> hs h_ch h_s1 h_yb /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vm Glob.mem{1} (bA_65 + 71680) 5 (eZ_65 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
      to_uint S65.v_i{1} <= 5 /\
          vm Glob.mem{1} (bA_65 + 71680) (to_uint S65.v_i{1}) (eZ_65 k u r n) (q - 1)) (5 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_s1 h_yb /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_s1.
      split; first by apply h_yb.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_s1 g_yb hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (pw_w_65 (bA_65 + 71680 + 1024 * to_uint i0) (bA_65 + 101376) (bA_65 + 30720 + 1024 * to_uint i0) (ntt (gc_65 k u r n)) (ntt (lv_65 (gS1_65 k) (to_uint i0))) (1 + qB) (11 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_s1 h_yb hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_z S65.v_i{hr} 71680 5 e_z _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__sign_s1 S65.v_i{hr} 30720 5 e_s1 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_s1 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (fun j => invntt (eZ_65 k u r n j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invl_w_65 (bA_65 + 71680) (eZ_65 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_yb h_zd /=.
  rewrite e_z hs ?h_yb ?h_zd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-(4211197 + 524288)) (4211197 + 524288)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (addl_w_65 (bA_65 + 71680) (bA_65 + 102400) 4211197 524288 (fun j =>
    invntt (eZ_65 k u r n j)) (lv_65 (gy_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_yb h_zi /=.
  rewrite e_z e_yb /disjN hs ?h_yb ?h_zi /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  by apply (vr_eq _ _ _ (fun j => lv_65 (gy_65 k u r n) j &+ (fun j0 => invntt (eZ_65 k u r n j0)) j)) =>
      // j hj /=; apply gz_e_65.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (rdcl_w_65 (bA_65 + 71680) (-(4211197 + 524288)) (4211197 + 524288) (lv_65 (gz_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_za /=.
  rewrite e_z hs ?h_za /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cZ); smt().
  by apply h.
seq 1 0 : (S65.v_norm_flag{1} = W64.of_int (b2i (! g1_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chkl_w_65 (bA_65 + 71680) 524092 6283009 (lv_65 (gz_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_z /=.
  rewrite e_z hs ?h_z /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g1_e_65.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_z _ /=; rewrite hs e_n2 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_65 + 109384) 8 (bA_65 + 109384)
  (u_add (loadW64 Glob.mem{1} (bA_65 + 109384)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* w - c s2 and the test of its low part                                     *)

equiv i5_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i5 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr m0 (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416
    ==>
    S65.v_norm_flag{1} = W64.of_int (b2i (! g2_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144);
        (bA_65 + 65536, 6144); (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_cs2 := at_cs2_65 g1.
have e_c := at_c_65 g1.
have e_s2 := at_s2_65 g1.
have e_w := at_w_65 g1.
have e_wm := at_wm_65 g1.
have e_w1 := at_w1_65 g1.
have e_w0 := at_w0_65 g1.
have e_n3 := at_n3_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 76800) 6144 by move=> y hy; rewrite /outs /= /#.
have cM : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 95232) 6144 by move=> y hy; rewrite /outs /= /#.
have cX : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 59392) 6144 by move=> y hy; rewrite /outs /= /#.
have cY : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 65536) 6144 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (bA_65 + 109392) 8 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416).
+ by auto => &1 &2 [#] -> -> hs h_ch h_s2 h_w /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    vm Glob.mem{1} (bA_65 + 76800) 6 (eR_65 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
      to_uint S65.v_i{1} <= 6 /\
          vm Glob.mem{1} (bA_65 + 76800) (to_uint S65.v_i{1}) (eR_65 k u r n) (q - 1)) (6 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_s2 h_w /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_s2.
      split; first by apply h_w.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_s2 g_w hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (pw_w_65 (bA_65 + 76800 + 1024 * to_uint i0) (bA_65 + 101376) (bA_65 + 35840 + 1024 * to_uint i0) (ntt (gc_65 k u r n)) (ntt (kv_65 (gS2_65 k) (to_uint i0))) (1 + qB) (11 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_s2 h_w hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_cs2 S65.v_i{hr} 76800 6 e_cs2 _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__sign_s2 S65.v_i{hr} 35840 6 e_s2 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_s2 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_s2); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 76800) 6 (fun j => invntt (eR_65 k u r n j)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_65 (bA_65 + 76800) (eR_65 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_w h_rd /=.
  rewrite e_cs2 hs ?h_w ?h_rd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) (-(8380416 + 4211197)) (8380416 + 4211197)).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (subk_w_65 (bA_65 + 95232) (bA_65 + 53248) (bA_65 + 76800) 8380416 4211197 (kv_65 (gw_65 k u r n)) (fun j => invntt (eR_65 k u r n j)) m1).
  auto => &1 &2 [#] <- -> hs hL h_w h_ri /=.
  have h_w' := vr_w _ _ _ _ _ _ (-8380416) 8380416 h_w _ _ => //.
  rewrite e_wm e_w e_cs2 /disjN hs ?h_w ?h_ri /=; split; first by rewrite h_w' /=; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply (vr_eq _ _ _ (fun j => kv_65 (gw_65 k u r n) j &+ (&-) ((fun j0 => invntt (eR_65 k u r n j0)) j))) =>
      // j hj /=; apply gr_e_65.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (rdck_w_65 (bA_65 + 95232) (-(8380416 + 4211197)) (8380416 + 4211197) (kv_65 (gr_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_ra /=.
  rewrite e_wm hs ?h_ra /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_65 (bA_65 + 95232) 6283009 (kv_65 (gr_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_rr /=.
  rewrite e_wm hs ?h_rr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cM); smt().
  by apply h.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 76800, 6144);
    (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 109392, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 65536) 6 (kv_65 (MLDSA65.PolyKVec.polykvec_LowBits (gr_65 k u r n))) (-261888) 261888).
+ exists* Glob.mem{1}; elim* => m1; call{1} (dec_w_65 (bA_65 + 59392) (bA_65 + 65536) (bA_65 + 95232) (gr_65 k u r n) fp m1).
  auto => &1 &2 [#] <- -> hs hL h_r /=.
  rewrite e_wm e_w1 e_w0 /disjN hs ?h_r /=; split; first by smt().
  move=> _ mem safe sp' [#] h h' hf -> -> /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_r) => y hy; rewrite /outs /= /#.
  by apply h'.
seq 1 0 : (S65.v_norm_flag{1} = W64.of_int (b2i (! g2_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144); (bA_65 + 65536, 6144);
    (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (chkk_w_65 (bA_65 + 65536) 261692 261888 (kv_65 (MLDSA65.PolyKVec.polykvec_LowBits (gr_65 k u r n))) m1).
  auto => &1 &2 [#] <- -> hs hL h_r h_r0 /=.
  rewrite e_w0 hs ?h_r ?h_r0 /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g2_e_65.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_r _ /=; rewrite hs e_n3 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_65 + 109392) 8 (bA_65 + 109392)
  (u_add (loadW64 Glob.mem{1} (bA_65 + 109392)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* c t0 and its test                                                         *)

equiv i6_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i6 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB)
    ==>
    S65.v_norm_flag{1} = W64.of_int (b2i (! g3_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_ct0 := at_ct0_65 g1.
have e_c := at_c_65 g1.
have e_t0 := at_t0_65 g1.
have e_n4 := at_n4_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cT : cov [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] (bA_65 + 82944) 6144 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] (bA_65 + 109400) 8 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB)).
+ by auto => &1 &2 [#] -> -> hs h_ch h_t0 /=; rewrite hs /=.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vm Glob.mem{1} (bA_65 + 82944) 6 (eT_65 k u r n) (q - 1)).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB) /\
      to_uint S65.v_i{1} <= 6 /\
          vm Glob.mem{1} (bA_65 + 82944) (to_uint S65.v_i{1}) (eT_65 k u r n) (q - 1)) (6 - to_uint S65.v_i{1});
          last first.
  + auto => &1 &2 [#] -> hs hL h_ch h_t0 /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_ch.
      split; first by apply h_t0.
      by apply vm0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_ch g_t0 hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (pw_w_65 (bA_65 + 82944 + 1024 * to_uint i0) (bA_65 + 101376) (bA_65 + 41984 + 1024 * to_uint i0) (ntt (gc_65 k u r n)) (ntt (kv_65 (gT0_65 k) (to_uint i0))) (1 + qB) (4096 + qB) m1).
  auto => &hr [#] -> -> -> hs hL h_ch h_t0 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__sign_ct0 S65.v_i{hr} 82944 6 e_ct0 _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__sign_t0 S65.v_i{hr} 41984 6 e_t0 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_t0 _; first by smt().
  rewrite ha hb e_c /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hr2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t0); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_65 (bA_65 + 82944) (eT_65 k u r n) (q - 1) m1).
  auto => &1 &2 [#] <- -> hs hL h_td /=.
  rewrite e_ct0 hs ?h_td /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  by apply (vr_eq _ _ _ (fun j => invntt (eT_65 k u r n j))) => // j hj /=; apply gt_e_65.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (rdck_w_65 (bA_65 + 82944) (-4211197) 4211197 (kv_65 (gt_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_ti /=.
  rewrite e_ct0 hs ?h_ti /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cT); smt().
  by apply h.
seq 1 0 : (S65.v_norm_flag{1} = W64.of_int (b2i (! g3_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chkk_w_65 (bA_65 + 82944) 261888 6283009 (kv_65 (gt_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_t /=.
  rewrite e_ct0 hs ?h_t /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr g3_e_65.
if{1}; last by skip => &1 &2 [#] *; do ! split => //.
auto => &1 &2 [#] -> -> hs hL h_t _ /=; rewrite hs e_n4 /=.
have hf := fr_store64 Glob.mem{1} Glob.mem{1} (bA_65 + 109400) 8 (bA_65 + 109400)
  (u_add (loadW64 Glob.mem{1} (bA_65 + 109400)) W64.one) _ _ (fr_refl _ _ _) => //.
split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf cN).
by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t); smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignTst65_UAGL_Proof.ec ◇
║  kapsam ─ 28282 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  bd72b7e54786e21396bbca78f0c9a423df189232d21e22611af6f405b5def7dc687742dd06f00c4df6a0985a98c61eae916e930380f21f83458b392a60a7ba0b
║
║  6155b62ece9df1b031ac81b20d4efd67756e005c2d472d7cec3927d1fbaefd5cb4d20c6b1f76217df8a5b72f97adc952b1ffbd4b4ca309fbd8815637823471bc
║  edb4b8f32f9dfac1fb81d8d617fb1361a299a3773f4fa48a6856f6ca42d8dc07feead840b83adc4b76bda255da0d3a896d9ba3a7b736f6e5ce4e51cc120c35ae
║  1f567b56a7fe108e6bc471109c7704961839fa2f795a1bbbc9f39a8f514afba35e6f79f569f3a5a6a8fbdcd80d7e207ca1aab7fd18a1e1597c05814c51ca359a
║  15443ff1636206133e333e00a8ea01a1efde9a6b02b53fe113d3a29c7b95f328b3a899f05066e906cf70092c292c88f46884cc775c62ebdd9d904efbe19a4ab3
║  58ff58565e6edc8633e9c5251405f655154d044c339ef2ddf4cbab4c2e9ac0ad7ce5d76a4be6b9cc586dac5702596510be1bfb8cc669f8200cb2761cc374c7ed
║  08d008359019157ee26430158dbc2299cd8cde9c855ee2a56ada4aae95d8b669261f428a0409863937e510ceccc574d96a1afcdd35fd30f19ae8a32c97ed316b
║  90c4f52608fe7d0400f9a4e7b70590388dbdae93a421db7ff19f754bfed988d0ae8cb8dad0f418a840936e91bea42e0475cfbfef4ae89448f11b25b9a6a7dd24
║  5d47e78a8fbb3ba1d543a519b2610f25e36b02fac64f07660e2316938016ed851b149a7423880341128749581b4067a1f5975bbbf84d9ec7e179012154ee9c04
║  3dd670baf274d8fef5dcc1dd92a0426da7dc1a98c974a30efb473927409e68efc8162795a211be717ea465f3a223d7692b187ebd04b80f2ce3af288be3a9eb19
║  c770fee6c7aea54c78d9c96e9d998c5d2805d67427d759fa27af50d407423eebf6940f1fdaf549e626a29071cebb772a618aea7cb4163ddc0d5d79d1cb1e7e5f
║  300cc240765d6de2a0db73f2d0e9d1e204338b4b52d8435b59a70fc95bb71f0ad745ee8d8c409db39171a2e78e383004878d321c04fee4e22e63211d961e2dcd
║  510a79b40c3c64fcb2948873d01e1d761b6c919365ed1705dafbec69062c9838ca7546f08ac93f4c11cc58c90fbab9ec106b0939a1664751854c88074eac310c
║  848512859a76a99a90493df39f68740bb79f8987b03fbc920dbdf3a6895cfb2611843602c353551717c0b4ddb224f2c67e41412f8b0c1effcfb0513c4f409f91
║  e3a85351a4c4fd4c90fbb44c5b2df1d5ea6e98c67f5b74293294843396246b3f6fd10e649a3a38dde1c658df1c48a9ce7d1d5e2d9a6242582fdc97ad8e966f77
║  e67a5aa5defb98f07bb9f77332c4cb8cfa4efea3fa3e85d81538f11f1c019b96a56f5cffaecc4c9ac89eb963df70ebd8b708be2a2eb9e3c4215c5ab3f8273b1f
║  5cfc85d5d788963bb7b8c80c9592cb0851b47fe7804ec383131cf6a49f2a63effbfcbe038ac3dade5f5a3146892f759971c50c46e63a7d2d7e2a51c4cb2e1fe4
║  889109df2a31e94d57709d066c4e5b838ff5db395d8796814d6d63c8420027d599fd7841d19fc06c00c92ea549359b2ee98c8ac36655a455f110c37b6b18ea29
║  d47fa31bfb72aefe29b390a66feaaad1225f3a371ac7d775899a69909d6d1b1569b85ca5d8fddabb8cf776020c42b93dcd086bfe087dba4ffd7be3d174b234f8
║  54ab18ee2c2674a67921c968106e5e05c7e7a8c7eae98afafbde0a717771bd9a7d48adcc2a27a5039049643be755c8cdb680636bf2d719c5414827f1aeef0fee
║  ee16511389ed599c59d6b00163a529b49aa2e6017c320a12bb0708cb74feddada418f050f16b4ec07cb48cbf078b5bf95141a37641455dba9bc45cf2e285fe27
║  eaf5a1bdadaec7bc806d3add59b3a824dfc1b1228a86dc206f12de171bf75342aebfb54a99097aed331844c117b9fd534318ffc792f0d9003bde342807d47559
║  885c61d67093bf89e6523bd2b7a080e0c2902c40a502cbe3a70ef804d4e8d1b4bfc03d5176a89d8fd50378e985bcb1079893463d9e7fbf3495df04244eb25146
║  f8741cfbaab77d429a2bbf2955dcc1563cfb60ef4fdac8947afcc6db4f88f1ec6ee472e38f770da2ef54dde282e3ee6a651fd54ee7146158704a8f08ec82fdd6
║  a2bd52030b27681d4f9a56287419908aba88814ef92558ac1b77b7796e515444d304ec40a87056b64305d3c1843ac0f9753fdee10382b14fdbfde3c1370a8ca4
║  06c38276548780f31169541acd339b028c6fc21ce39268390f276a97fa62ebd768025dc66fdbe660a557915a80c48de3e024ff196889ff4a3040ccd57e500da4
║  37fb02c39c83e13b6c7933a042056147baa235a9fb94c88a9ff36e1ad9fff470109197b26c260e8a9bf08d99f85f4c54ec2d1b89395e90d91f2948617d8a78eb
║  4024d3aaddfba48b16da58ab9628930ce641d30cfdae1bd55a05aa62ddc90aef9fa36403d30620c3c0e98fe87ded0d8f0ca6d6dfc7658c011d0d235101e7cbc7
║  f2afa90006041b29d611d6b5bff7b98e44341424495443968f48dc9b2ac3bc0831bf0d535bc04b9c3ee82ccf8f0bc4e4941f9c1a59364c9fa6fe64fb1eb8b42c
║  8b617c171893eca5e5dd7c8636a087eaab32350b857e1fafc1d3f547a7a4bb557972f2363f6568a5678fc9d640e6c3a1f295c0e6f1e72f9e51943902c7e285e3
║  e8d75a95cbab7839b4c984e2999cdee03372275a288fd02ddd6c79f27ea4e0c96cb6813b321ef9f795823b7cfd7ccf9d738973114766577311d58170282e9fd6
║  37372797c3a23b45226d6aeb570958a0900264758e7037f112bcb95ff877a62c4e7668d040437be93ba6956989f1ef0628838d0a24c1a402eb4448898ca7b54d
║  2899e89df1823332b79a4a471669c7a0849af32a9cd1125e5780f78cda71bee162fdcd95f29d6e4b5c13a6757719f9cad185cd6038251edbdbf16d67f10affc8
║  d354ec2254adc22ba6eb4472032de71e023326de6efefe4a977b91674c18b1c531f3d520d46febaf8a2ca1c9cd36f6cc104851b951f2ad4ff6f2f981f63d2cdd
║  e193fb8d46a47e94268566116470877fb902e8f239d5aaaa81185c74715be7ae4c697782441bb74d41c56722e5f91d9df8d09fca6f756e3ae8e55b247054d395
║  e4ae18c5fe72a38aa0a5332d4a6c70a376241d7189406bd5ca04598dab349a0bfc79615f4a6eb1f064196278f0ad97e95416c003f6494a66736090070a50b005
║  6bd24b1c58867688dfaae926d2102c856e25809bc386ec4c03b46050aab3ad398c03bfe8886561c2c439ea5a13d477af078e45d773145629f4fd7843879b179f
║  40b108da494b0e7af48d8674c057d1091485d762948029eac0c51775b6a54688e9b5832c9759c9ed7820b9b8f6d9aab642b5ee6766493876c9a586f22a3f2ee1
║  c687f4c24d578b8ad37295de1f2feec911925d0c069ce52f54f1d88ac7c34bd6397cccdc19fc3f4f36032f49871022ae0179c25df42f5536981721ca1b110d71
║  26531e0b7e8aeb0ca68bb4d3af534a73bde57b326cb6d9dc20240fa3acdf84d814b7d3fd811c8318128a644bfb279e075e74a16240b2eff35753c7e5c3401a75
║  5754ab4ca58e67e913b053069f63291b6c82881882ac088450733faa5af6edf1eed92263d2d48be058d9b9f0c8a1525707f368d8c579402939306be731323161
║  41627eb87bdf334e12345268295ea2551fa4469f4b9cd74e43559a72397811fea052f4b1c07ba0e68ca6ef6d3316f822428b0dba81b73da72ff5950c1998be9a
║  e9ec2ff75fa21d1ab32e11994160dc2908b427e0d6348e265838d0be2fde6308e10b565a5f8f86284d09477a5451f58a9cd122c6be56aa07014b99f27b33ceb3
║  a8f18c235e298dbf4721d2a69812f310e4ad01ddf05e8bd786aa950792f4e6ec633e4abb77717e2df7179dfc705d47a9cb30b343021195e512589d659948ab5c
║  42496d44c8ab913b7b48c0aed47eb9fc8e49c5e8fd997e58e7e53becb20a21367011f93221bab8c608ee2fce03276a66f071a80a12188c8f59effa6e53525637
║  73caa99a0daebe74cb8b7d21f8df2f6419bdf512e42ed9430fbbe6964f718dccc9747bc0cf282e18bb3244c9723bf4259b31df14a3456b321db82744fab624b6
║  42b5789df59eb8917e3ba1e89ee21520fef4261f509fe97f43fdccd021e5d1ec0f34b27cc9e8a4cbfb052b289a7a38665bd38f537003b1c611d970aa2a364232
║  7bdaa4af450ab3148566556da759175e10627ddfcc944f955ebc7a687bbd22cc5ca808bc36521622e96fd49c902429ba09490711aaede638649ad6fb7f55908c
║  cac16997b5840002f731db812132ebe1f5be93d1ef9fed3e7799c97a447fd3b5d4939330f033f1fbdeacaaff0f34db4bdb75fb8e8750350c8458f07e0fc1957e
║  cf69679f6d6119ced9c72c16235564a279cfa6098feb6779e62dfb1fdf89e82e254d3dcfbf58d16cf9f523ea79151f92cea8981d30fa6620d01c4682e9be2ada
║  dc06da11c88465397c8fd2abd2940652fa1140751e0e8fbeb7790628b83844c0d60c28b4fe4de7895d31bc2bf5d409b3f5ec312236ad3ecc2157aca5ba54ba46
║  61a052df3379cd5514804c3014ac71120ceab82be555fa04c3d3ed7962b7f60ced525cc979e34413e5662f1e5cfe9df6f2affa896535e2be97f74e64aa0fc4cc
║  1b24f7895dff9a93dfe14eecb0b75d77189280833b1025b124ac374698af9f9162cdbf6463c35f866dd446a858b5a1c5de35f170c41cdd8bdfc0febe711f3d2a
║  a609de82e0836034af8d10122ae2fc76b0acf4a793103b27fcef0a592d1030c40dbb4d42e5aac87bca33da18aa78ee80f3c835277828a72387c469f5367c7d24
║  7ac4f0ea3e3fd166abaf82fb2b4932715af12c8d12208c0409d6fe25011b500676708ac7cad2c0a6634fd5cb396deec2f72b66a355a3d803d52f5b5af1eb78e6
║  ab1cfe8b11076466fe39c904b5975c053ba964424e662f66d1e65d059f469b21eff8c48332191873589c558230e4e0b2b9d73ced8d1045c2603555571ebdb4bf
║  e1803d37c80422cf8b68d90d18c1e3cce064b84f4a79c58854e67d2994333fab2524e546fb6161a600d59de053b842f8f72d157a013cafe7d4f1f6fb47ea1526
║  22ffe5642742b8fd0aea74009afd38e565d6f052c9ea848cb3778e670cb677c6779408ef4213ba89131c08ca7cb38ed75bfc66aa3ab7dc824757e84541bc376a
║  dc2913b94dad6e9da93fa5fbe6c6cead8ffb2142b64a471f01a6c0f51c76f3b970bd9d56a2146bc679cb88be9792a922ce9686b16f897de772aaf860a0d38253
║  09168af6489ce6a6ef23e75f2a6832e7956404539b9260787c7e9107cbd69f50ef208ac5ebf79f41e03d86bfdde939ac015f43cf1156aaa02d21b33c80cbe915
║  50f893e661d4dd17b3d6902de7873d20a0f715fb418b7e3972b5d00a50a9f250b09a4c15f724c8fdb4b70194cc272f704bd8bece1d23e64f1f9cfaf21a2e2e3f
║  c05e7c477c02770e0520d9f71403c30584c23b6be6dca3b9a75c3d68670bb70c76a77ef13b0cf7429667884f9870559787da38b07cbd6d288ebbefab6574405a
║  ca9347683ebac3b83c16dc32c839dc456608be40cfa6a92d6ee0d2635f00c221c0f3c561a2328cb2e1fe3ede4ff0eacf3d5c211b15fcbbf3cec0b3a30edfa085
║  ad63fd6f598bd65de7c8bc2ab3fd1a6125eef1c2da89e537ce2e8abd4ebb821dff433bab2a1ac55b0fb9ffdd2914733744b75e9ec4e4275cb303a1022e8bcbd3
║  cc25cda996ca88cac7eec0fe8ecae862d9ec6c2eade0b616d9035c13f096a54b7a0a691eaa96d90533b5facf5b17ecfd434f1aef93e502763410eea59710e8a4
║  ccb8df5e76fa5a786ab28c99bf861593cf8bb624a2b59806c7cad4028fc79d4669889ea5605281a1c34382a094530481c98eb9636da1c1c7ab7ded361f669390
║  1ff641772dbdc188ef4f12e3c566620ec4787dafd2fb3b94f1cdb78a1c775116567579c22839700c43850ad88a833d7338a73564facf1c2fb808085e64abc260
║  c659bf2fef7c4bdb4846ff3c00d625c7bf5e97b0502c3d195cc72013db9326b670218e29c5472ce7bb1bcc365b31dcd21e091606525c901a1ee3751c8eda2af5
║  6f6fea83d182133911b9f0831d6e88f672f30d9b80b62e921114af231e752cd6f936f4da051a8f1f845f86630c5cfd431d7ee50eb176890e2ff0c911347ac5d2
║  e26596b8bf043617fba802a22ec396ea7e288cb6541bf617d9878999ea064e484572ae1b453e53f626afd0d47a0665fd94c25a9436e7ac829ac5c29c18ce9a50
║  ac4145150957687ec4a41e510cfcb05afe3ddd2fb183b3f9dc6753affd7b96c278de752f6c69d5fc2dd0468914bd5464f4f0a75c98f40a15e1f716e08613f283
║  f6a1a85b0b6367daf5a4fe035ffcb792dca44f3f526829cd665371788fe44c7795cd8aaa1c08bbdf84efe72d17757beaa408ba38091ef6e86919cfa481998686
║  092f4485a4d6079cabd0fd081920313e8fb5b7c7eb17538994b5c5cf0f69c22a3f595f7280afb0d7e1f02b343559fd2b31b8bac4e0f000000000000000000000
║  0000000000000000000000060b151c1f2a2f36
╚═══ 1 ═══╝
*)
