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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4f09d8e3e0c97f134de2ec86637ef96261b5045e5e4ad32024e696bb804fb496d167e79514dc764114181d3ffb40bf76d00aa620ebbaa36e19f9ade0d6a7c802
║
║  f78e9afaed9ad2330c1c80843087f87ec795e05416005ea17e60c76957c5f81e252296a767d9cf76e9f381a36bca3995cc2195d3bcb92ab9701a6832eb903cea
║  a9c3ffb09d3c4f2b5ad90ba02ad4aba909f4b27da24a601d7a5d367723dabac593fc8cd3b263c79d536edc60b6efd88620056d9314653e3fecaeaf02b9a19298
║  f375ae84e611e0056744ab5ee0b28ff0924d29a29b9e449ec02be46f8beb1d347bc1de501bc21c1a9883f20e49bd691d1a78a6c5a225f17546f7c74e87607325
║  fec7bee110eccf6ec679482aa964f9ab7d0e85edaecfa8ae99d44ed41d5270556bb2683c45630669e330adcc27d8edd25f496ce467698e61c3ebde80693776d4
║  63a1c67c867024884ec3a3427c79cab1084b75447a03dff5058f7e959224327931b13e7320072fefbc3843e0c7a51647b5719d936d2d9f379b85253e3a2867e1
║  b0714c584f1ccf940fcda9081aca37c1ba500030335e889a8c635d4111eaf9ba2d2f5126db133888eb1b81914b33680aaafbf62a048d69f90684ffdcb61b584b
║  4d96292f52a5e4f1c36bc3e10a2b51b1cffdf857848f15a08ff4f34ae6f0104f0d315030e71ea6adfc0916bf1558b59918c205b8cf55905707345296d3666b42
║  58adc331074af5fae8a18e0242e6be2332f87ad7a16d707573517bff068ecd8859c6b58689d7974f4f595783d9dfcd6e44174603598d362e5a52235d8e40d49c
║  f7173fa294acef40a2c71474d7c82a3bf5a80b46b88b5a62232d08b585798489991f87518767c6cf38794fcd251e09ccb0019c045b2a96a39c29641173530b33
║  4778fb0fd6bf9c78833437f50d06c91d68cfd17f5de6659328a80b63bf3f998cd25570a6240b4b14e46d30899b8424071e395c8ea73660265cf0668dbd3f4a6d
║  c06f3753f434f3d81bc4870efb93842b0c42a0192fef07d6f76861508bc069dae1adbb12334e25e19902ac4f22a3cb95a9554436ca73b8085998965b32267fbb
║  78d46cd7ba20de12031df5ac08ad123bb6da98c5e81e2d203a40e4e821f2ef7ea8fd8f73bb3ec22237b260fbd4caf8429d4fb3be7b3cd47a2f33af4c066da188
║  d6bdede7a606d0eae29be0889969f6720758c8c522942e0f55acd0163952af52faa5e60b3cae9fff4dd8788c4da790511d729a234eb2aa6363c92cca39165321
║  317bba3315c07d41528fd053d298cb9ae7f3142dab392507bdf8d957a0e948bcd10a07f1852218fc894947bdf7d24cd6bb3722e7f41ac9e3094256b26508aa9c
║  e9b9c82058fca1939f11c2bba29f4b3fe6d8ec81084675164b24b48a49f5058348217d75bdbcb84c9ba8289129480eefa6ffa3f8d90ccdc5a866be893b5d3b4f
║  6adaeb05089c07400965a951872bc2da2409751b90640540a7a20faccd710b8af938f15999a0f3ec167e5e69de65283b450b172f531f8e592c89a8ec239c114b
║  fb07f319d6da4bff93cb1cd1b9f1550f637cc19b43b56438dfb28230364c7b8dc293e6cd240039a191de6aee90190ac95d1376f68ed65dc95e4737e519417559
║  e2ca193972da7a796048343b4dc96448fd7927c30f836a5ba81923af641a94aeb4d5a2b3a71f02c41e5307a4bb7764ef588096f103ef51b1470da89e285ad7cf
║  eb51a8c4ece9ba411d5121416b40c0f806862a2a30f44d159fb50ed5cc05862794556a10dc4d904c2438a25fe6b18d8f28b45c03854731aa44a75489753065f4
║  74dde7578e6069b5e0a2feaf1248c3a14bb5dfa34e322721d9ffd79569fcd7ed02352565cedc6082748177435d9b890f6bf6e7a9e2df69e0eac0a62bde2ad3d7
║  49042431d58e050c985eaccbeceacc89df3db64271e72d4389a0480fbe10ed2e9944cbf495e0ae1b3cec32ffd100e7a3f39a3419070e3403320c6d557896310a
║  fd1161b13ed05a208ebe0371d21b71b4381965d586ad9fd66fc38fa99bc03091d24e520bfd3802eeb8950c42ff91e8c39574f4f20ef6fcfd96d3b698f3edee19
║  aed2add82f16d6c833c29cd0decd220a8b438d2330ee887538c734206b4f97fb2fb4a9bb7513532fa9339fee03e1f4c412a9a9170dbc5ac355978146ccd14e32
║  0f5ddd5f837659c3c9df06625635b00ddb9df6304c57e5393ba92b0684d8873b9ec3cc6c019d865e70d29c276c6564d87c6250aff8675f5e58634b4fbb2c3470
║  d0f530b41a26b5f4da43e8c1eda4baa9dcb439094f4d64a9659bbf90ac6709c79db6ec0716eecbc6d830d4473cf40bc3fc5a69ef543bed930735c0cef8fc089d
║  6ff9e1735ca4d01ea7bff8c4b734c01d2cfdacb6414a9955227c75037a43dd7b17820d6ec8b30a941006b06e10cd3be4f636d9e2cab228c4ac33a93556b484c4
║  d63e3b5c6fccb684aef585d74f49989f843fea845a5d2a7561397bfbf3ca5d6457fe65f03c85a0ef6334dfefb7674ecd0b42c8d50ef4eea714eaf3a3d71eb261
║  7562edd16fc03dc4fb5145e27d733b2652534161eb6f5a66153f06acd4da04ad9704cd8801373186452d9ffb2c35e02dca21994750990ba195db1b1c2c4c5b25
║  a6a91dbcfc9d3d8c847d510fbf9fc5bb158f96b371064d5d033e6f381bbf1ac895cacae646aefb4804cf1c912d25a1658b621a360cfbf5596b96c054adeb1d11
║  1e948825e2e50f4d2be1cbd3951143f8834f66f5e1fc4d5682a5873a7514d3223cb9101151a1b011ba80b6946222ea57205e14b6d243e0b0158cf4b9312216ef
║  f069213b363610b60e5e84bb27f3507286f07d8e534004f8c98ea6b7d173bd685e37cc2b10712032087c7dc87b60108b649c145e5e1656d888e15a3b997c663d
║  85edc9f119cca5a828cb1a54aba097da5c848598ff33b547e2bfb26c801bab56364af64b10123c64771240db696ffa299a128b0371a69197d629cb595a71e125
║  e022c6a2f8316f7775b9506176bf173a3f2ef064552c29c60853981789909d092f39f644699a3ac0f9e11b6df293abef9e507f856f17b28347b90309f8f27e70
║  58d24155f82dfc420a4d2db26140d697153467d09be893fa00a507e624be69d20be0f9bc785b1f66200f0659fa07908310ea7d1a34b5fbfc1f3ddfb211d6161f
║  35a4eb0c90bb3c901c25ab9936e1ed149edcc40696b9dda268bc47f1475894f783d83df02fbb97140047ba0e571ff1020da879f8cef33dbb7a96805639f15391
║  5b55b578c5cb9abde37fe3fc21ef9a6069105535e9a232427233a20c2aa7101f573325e7cd74d6d5bab5059e12188b299bf76b410dfdf495ed3d7ad84c96a71f
║  74eaa8730023166d9d7088c1faf5e1071bea2837492b54801151ff1b15e57198e1bb7efc00526d9641efa83f8c471181aff78f426eb5eb0913a67bd53cf37a8f
║  883527a76e98a98053565f770e5bf3b6b0294ca791399401e297cf37f20d75cd6eefbf2131fee566e33d8b4753250a09c02d4aa9dadd39e10613478b25110d23
║  39b308a9d83160d64155e6ff2ab3176f5793716295f71152f01b4154d1a9d7efcf0b3f30bc4564e02937d385e2ec9155eb95f12e29cf8b7ed9065474b1df8cca
║  681baa9e551e2b2dcf86277d446616f7af9dd0c6e89116e58d528ccc8eaf9e22c107cfa0552aea88a3f10ce9546c1f32bc84ab056ca928d0eaf49b94c8ad45e2
║  2ff85accb1aa3ecd8237f260b23ac7a887cc589cff551152df3e2073d69e73321ba0592c13f26dc24bed798460af8e354e30a1e39492a2e7edf1e838e2a12cc9
║  82e21f1ff1f638673f8a831abc4e13eb1d8c439b538a4eb38931573a176fe05cda8d485ec62448c82f01d74d0fb47bd1e9de95f498412173789c907042af1dea
║  efb6202f7e557d4adc79932d9eaedefcafd2af78ec9208c0eba02bffae67f50ff1421fc391a90decb35ee29a18baed9f44fdfbb778df496f5298646538dc1d23
║  032ca00819276f6b2ff38637b35d8811b438805f38c0b7635d485d839b18f43002b5909991e43c09caf1f2847762cd35cbbc7f50c6bb9c50ca040848c54dd8f0
║  aa21490ee12b0e4a003d6b4629cb5b401c4606156ddc97dbf2727d4108f219d441aacfce83b482bd5ea2f052520472d8818c5503234652b56bcbf103c2c2f427
║  c1301d7af6a9d2085b22c16b5ab0b3d04f68562778f44deccdf62a0eb267a1b6207aec80a7e5c0f1df580a7c49c531a628b064831ef687ab6b5f8d704960a403
║  11b604b18dd90a52f050d48f7a104c6119a71b83dfe26bb576bf4818c7dc5fd085295fcde533bcb1c39ab4c8a63d7be4edd9176b989a8b51e86895f5aeb12910
║  902e30bac077b261fd8e201e093deb1c2d8278363ec00f0d1e30b72a1e62db01c8ffdc807a6b118cd14467e38b343cd780d946f5211681011708aebd9cb8a35d
║  3b695d5eb38049af5719410631ca00a4b02c21a7fd94fa4d5966b7f5881f6f314e72e22f1545442fa0312b65583ca5054437f9ae79dfe6b61513cc41afae9599
║  232c8fc93ca4f85e81d2414623a8ed00ff0cc999e8a9e79a39b61a37dc0a5f5aa5aac06d2cbb6f3af4d0b17b8bc11c40ff2e08895120fcacc5d5b2ba73afa053
║  6c059055ff923376e4cce3f56846ad8658caa8c6c3ba51154c08a652238762f8452834264b2e9475ee59434d3e213ebb9ead34e3bcdaa4e47648ea93a1832ac8
║  d7f257e3d7d3b27b844f3079ad4d0f2c5b59b04d48abcf5b7c59e87289bf7149e84dfb1a95e071cea79120a582802722af12c4328a43f46edafec7cfc6d66826
║  b6a410d1126bcf3987510be4c735e8fa9ea05b37c530ba847639f7cf2a82f58e6efb90a29a68779c5462a2898f5c918df13230c8a4f3f21d4b5d8342ae4dab50
║  0a0505d302d39315a74e7ff6106c6ac28c8efe39298a9db4921e606af0ea106e1a108df35b0ced9052650742d0ea000a9b8a2c03a398470fbe02d05675bf5dbd
║  e45c4a931b4e7789cf0a8bd3ebb57a183e69147ff1b396f936bf60c5652a1a4b17ebebd5839fa54b4f60a228b813479577aa973c4f0b89bf687a1941ac9e8ffb
║  be28f82045ce99c9b7b125a14f60b82b5a1570bdc7dd37950c671ee21e5f575197ee547e81f5e9e13e9806f78ae672c98ea0b112ab5a75b482c81632c0bc01e6
║  fba4a75a56fae5b94b559d997c99a6603f8453b14861f6df29fb80f14319b445d1d38e0795f8fa01c5c185c516557b0fd0c8939e404de6a78085f10260b7a1a8
║  67a8b3dd54c73a53c26c7a9e835fc72bcc9fd6a8c0c95c4b5d06796567a274ff30c94f839e1a23a372df12bb15089544fe1d0c990420a9736357c62d99781f1f
║  9f1c8cad2b29b5adecedd54e8d4ed54a9a59709ff95e402988b21dad037eb9368398517afd9ae7e8af0da035367480ef0b8b57f8b3c500fd7bc15fbf69643a0f
║  93ff1322c82da4a2b8a726d3811519ed1648bd2cb442ef0949ca83a3bb48461657c4fd206897480326d04bc243e9dc54d5148a69fcc5c6c06d878f2a296fc301
║  360e9162d5a73f4a9daa9c506cb955c653ea06b628acd5904b8d906077cd43dc40be4c8ec1ebbfd0bb10431b5d3aa5a80ddfe6e27e3083d395a43bd19bc9b1ea
║  20e03acf24c32dfdb3db43e0a32b677f43d2f6b21fefdc2f80861218961d13f654fe4daa67d48c644fca0bd1da52cf3b3c2779b032a64996db3d766b68b539ec
║  1684cf9dcf5125cf30c3a3ba718721790ba0bd58cd46114872414a432451710df4ad119eb05b576eff14e9248b958b77242e26399baefff8976abf7ad6d9fd03
║  34ee0b3678f613d0f45ce553b7a2c30bf77111cdbee0947924d9b02636b877d11dd85bee72f0eb0a0817cd6fa88a886f561daad6194c900d9e941e21c8296fc5
║  7824b60679a64db6e1f82466bdf78d1d4b8f29d82a98a53a088dff852a0a6d10da53d2b78653e50fd90b87bc8971a08dba48aa3141ec63a35778d0e12744fc3a
║  49c32189997fbe7f3fe4b342cb97121e45a55564169453e28eb7b65a8385dc9df0440accf85e1776b114ab6f5d3a387dea3160df04c5994f737d081444afaf26
║  a04d1a650bc72c63495393736bd6423ce31ec15883f474fc9ab1ea845f47f2138fbecf01f45f863e13ae4254e5a489ea469ee003ad6767ab34f65c2c081c9c5c
║  ad307e4d644177151aa227f516405d42052e28e6b2b6cc6e3cd53d4bc57d03fd92682efef82b5264daa1a46764ad4b3e06160abe724f883e0e9fa38cbcd1ee61
║  138635affc675135d1c449fdddca96c9030e17e58c5efc4ac2bb2553719b0e6842f23239639a195c729cff9bf4bef0940659e94b1a5bcbae062c7118ec1f70ec
║  7839ce3c7cb06dfcd1b1610ca813de38791b9e488a4de7d09b1d4e9508af8d20823e62774c971d6983db2a2437f9bb047d9053a9a5577d854e57ef2170c7efee
║  b6b77fa1eb4f1ee9a7cefdf2233d26d1fcdd04b97e620c277562c39607ae7022fb753c84703dc42459a6b6dad91211babf4de4824c62544ab0c50823b26ede3a
║  044b5a5e9293b4c6dcf618191e8ca1a4c0c733a3a5af08191a2191b8ed1240a3bac6ca052f5962829ca1abb6b9dc5ca94d5382b3000000000000000000000000
║  00000000000000000000000a12161d232e3034
╚═══ 1 ═══╝
*)
