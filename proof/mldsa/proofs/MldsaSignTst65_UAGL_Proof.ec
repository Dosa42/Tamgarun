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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  85d6950a721ae8c177bc2cca97a337a84e2c55e73d9b6aa8d7195083e6196babbffb5d20740ac6671262361ef5b651eb9e1079ae2f0b384dc6def0c449301108
║
║  4176679264946dce19fe64c91e289bde63c37a553641c91a229d58fa6eb9a8526d0f13588c27be0a896e2eba286f15f8639b4cd21d6e1d48fe8ae7e838a9e636
║  cd4108d47acbf18c275aba66e5160ab83cb4278ee73af309bb97854a5b80caf2c076d8941d9b6813977cd9461af52ffdb567bedff14667967224c33b31610709
║  869fe8d4e26732541bebe09d96f12e78c8c87352685be6114b96f444ccaa0d10a24a576dafb82e4eed2c16138f769a60d57cc936ec45ba357a611e9a8e5e96c9
║  b70f02119d367b5b437ea3e470a84e3895fb8fd69514ba1415f939806deef736f410eb1c7b9b8c116b647187b62273c80516753b301b1c8fde7179b7c21877c8
║  0204141d9ec8b91140394fa08a16dc9133a11618fe5cd9b8befd5ac31d8cb24d725db689518b31844048d1e288086b35f04bedd0a4ba97d909b5be12cb7740d8
║  9dc1c515dd7d44492f0917ad6e857ecd9f10baf885f63e8028195b39a025f93ac42b48caf953a4973cb75860220cb7e24e87078c75df5ffd0c8bd6c4356d743d
║  1b02c73242fbf0f4cc6be9859953a137dcc7afa4e39f49cd7ec1223cdf63d44033dbef588a6808bdd035a3c8a6e14f9e27f06cf5f31a447968c3fc6369513603
║  caa0a1f920773a7a876c4f44452d28ba958b57847ee29f05cee6fa41029149b7e99812c8b42fbbe8699f8bf8e4a90f4c03e4c13e9ff3a7abd892094d59684b7c
║  38f8074823faf71c9993ac5778459be21b42ddc52e9ea1957d34e2da0c8721e0e5fd65dd072077104ff04c35f5fd29679d180019b8ce2fc84ea786c5a92d0f16
║  a458651e652c2e6b57982162a0ef5505c677ebceca955b11e93cc16ff73712f02e72684046bb35b4c5f9f56b274b7dc4588d5e0eef8c01218f4059c587cde060
║  d04e8482d5aabd0aba2ca8ea212e25eb0393b1e1f642df427045ee06c61f4fd69020f09a8d4ef70c82bdf57c5a13895ba088b0fda1e4a892f8c73454e31ce6e4
║  e5e335365a5ab4ea7297c90181026f54c91fddd33d7fbe0fe9e248ef7d94e34a662bbeffec50473b6024dba5ae5a276519b63f9389e0c93673a57bce212219ee
║  7dcbd9a9d0cac9fd405657542dd5eade9dc92d10143fd383482ec6c86c52c566cd1d23085d3f2fa790b2f5a7fe733d7ff4b5bc40d8f775163ee20e9a50b5e003
║  84bfaeddd39acd1dd4b1a9f0bdb7bb41021e383e5d5659be2830b462572a626a34efc2afb3da689f615c2cdf6ca3fa04fa23273657c843464c9a98af58133ba8
║  e47043fb4a52df1db470e547ea37856a68700eb4c920115b12592128823ff0425f7c3da38f0087b7cad9f4103e41d0e9f00053cae5ea6b80f441493d419f9d49
║  aae214a7b8ce4dcf1faba7a11b43728364102eb3c960e9721038132f491dec372a7010397da292860a5e0a32679cad74a5e9a78ac9d92651a49aadcb5a9d94c6
║  42d3db7499196d95f9c1b16d25c99ebffa0a80abab7f42b0a1c9f0f7508e97165f07e86010053ca3e9e5d8f74b6988c179205accb9ede96fadfa52d46c1325a1
║  425a3f0e1d0098bf2032284251c071613b56983a137894bbc3e2bb3782b8c20b37a5d8f023099a64a488acbb831ea94cb48609b67fa69d89d8fe10f4e72210cd
║  5c34be3f25652e60adbe1f8224f8aedd73b425b610c9f051c1f3937ad1724ef76bc4bafee81c40d523adf40336326b02af7177168133c6b77d9d49dc0580d3be
║  ff7d50e41e96d36a1297fc468a0fa582e971dfa345efef5686c652f31bb305056ab674a73b96d50739316bff66a89090273af68e6f868d8d145a873eac24e68d
║  34cb66dbd453e75c1e85599e79090861a6e86443d0c212ca2eebcdf0a3ddc657c6fcb54ec9d4c358241594b1ca1f55f1a519ac6fac8449b5058ca1323e28c8e5
║  8dcb45312749792688645350b072e880a4a726b5165da36bc2527ad28b92f3e4ffb6ae92e0f21e13bc1f019c326df811de47278870bca4206bfc7d72d396c013
║  8bdd4e946f1a78b7cfe9b7925f8fd697f14e089aa68cdbcd5351a7aaa0969fc312052348f19e0dc76e61fb0987eaf1a7e0147977c324e9b0efc6986ecfe9906b
║  df6f5ecdf3b81ddf6136695f9eed844f28b558a8775decab3fe1af58da7e564df4d2525fc6430225b717942d811b49ceb3af8c99e300f1ea34d5e63f21ab7121
║  10fb51623ddf7ddb81b0340b96a634594f24d2c2fcddd7af0a94a98a5275dc6e9784e8c483097540869ecbd369fcf5c975a256c07b9213b95268cbc3af68f158
║  2bd78b4acee013eea53317cb06e65e085f4cb053b50e37187759caa5baf3bec86490b46c4c3e342ed2f9c8c4e2015d472ad2529bdb2472e6374a33cdcc481434
║  7e29cccd8b16e36cbea6df2ce4f27e69a8c26e3fd6efa252aee6aca541b9f89d3cd0abbd24ce8d87e7cd0206d34756af876184184cb7af7bbf39bfc49598e07c
║  d40fc349a3bc3803fcc2ee2fb52c61288cea858e95726e67a251727f4aad38364f2bc08a559dd7f64ffec110acb99a058df0b007eb87724d3219744eb4781ee9
║  e52de23cc6939766cba01af82ecd67a07f8e753179f9174e8de1ef0bdcb3ed3cdd0e180c0f0c2a89d8b817c1d8d342a80d5eabe0f4f905260be156d67d69d61e
║  b102869b8565457c4c8b3988df5a0205f3b06ec92df4c98e0bedd5da1f1401ab8c0c1a306934d0585fb92c96cdea9f1f16ab4df06590ed1429e8290c193d1605
║  c6799796476db20f785104dba4f6370fcc7b578880622cab21d021742d68a03c02fc888a88d1b1832b0f21eb19829f00ea3d569a2779accaf45fe3f9d79ca578
║  17b15696a755f4d056c4ad56287d7a1db0db9b1ef57e80bbc7c9545e21a734304527168c04501648cfd84b698078a0890e4a1bf392eee284f121b79768f1ff33
║  2ccad0ca0977869dec686cf290f9be954b617a68d68e5b2fd0e326d119b2400db268bc482184443e6d62edb03c442034678273743b31748e81d12e48ff736207
║  00b78a9530aaf29ee8b6dbc2ee859fabafb77e499403231f11d67c73485e4033a3a7eb3a4d83007f3f801312f7ac2de608d2882104b8c37a70416afa58c21891
║  d296ac7ec0bc7ca59fb6d7ff133d80e566e16f6d73fa04e113e2d792f27b258c33e8d6c4d2d4edb791a31d775cf984f70ead2f83a5d656776fe962b6d2b8e39f
║  809c1434cd408b5fceb9df2b3441aeec87249c7b25ed103e96e80f19ca1a168383772ef89ea4ac8e5d0a4177efbb5becfe3aea26be7af1eeb7a4c919a34e1884
║  ce951d28c2674f3e4325a7ea08c4f9cd7af5a9b5574e9b0fd05bf6170decdc081bf29ea7d8cb1d0438ee7254a6a287813f6a3cf9171f384a135fdc424ec0e733
║  db4b9be05075bbf881ca814c5d64a0fd1128ab94545c27789a78ec1dec2c1f964a8246c20d0acba02f8befe049c12fcfc5b03808b62d1553c5181bed1a71917b
║  c17d44984f5b284b3f0ff9b25b91f12ea798aaf0cd619bc200e96471ede4fd3da2c75c74e86398180664b64092557e090e64d3ce52536c430c120f54f0599c82
║  6eb9ecc5dc13f1019bfb1c08f33f2d1d87839927adaf2e106f83158be43d7d79fd2d10e63a3480b688c0087b73befb7c017bb78f63004e3d9763744b0779fc92
║  9d24bca18855929e25ad4e5a1e7470b31b2541e0e0bfbe0db8533a3b8e642e9dc7c60bfd2fec4c1444b6c359739ba78e6cf52aff58bbd88cacc7523df85c895c
║  03ecdeb306416c2208968c1b0e80976f3f872771716cc629b2cdbb0795f3d99c26841f1fca2c0f8143e4bc1a0fbc4ba5a82a85966856305721fd6492d6f42eeb
║  7ba8a73519088329d7106f7f7b36669b397ae9a39989e66e3f3284b595bd627d97f9fd5907832d27c01139f6526de023c739c80ff9b0b565a30b83e915654e36
║  24d090256bb4e80e226f0feae65ac07355e2b575bf8ced99484ca24550f5a76ba2a0185818b6038cb183071739ce225513f83d30e8786a2f0a16bb349b49a2fa
║  e810a5976bfc499c2c38b5a32dbfffe0528d6f3621ecc4db00fce8031c81f56fc1d48cb4edfc9fd6b69664e6bef8976d0465bb69b597c10ad58c6a4843266b8a
║  9b145a9228069be7c20d561146c69ef959150b4e8070328926b6ccce814d9ab8ff52392b975c5cdec3e10322835d72bf6e39b67820211bb5cbc5e6a281421a15
║  db0fad76bed5eb52966a44b36b47d3827f6de9a746a48c4fef24c11165e4501468633bfe37a6ad8f01481d09dc2b9dba15205c7ad979b9e577a812cdf4c072dd
║  7b95d1ee0c6ab5d45f4b94ce82d787376d7bc205b0d90c7eab13b23f86f9363dc633712f0a898cb9a19cbae890b19375c340efe014eef56098725843b85dc167
║  d1fb2d9bc7f09e7b28297fa7132e7a083a6c760b02f213f475672441d9e3d3d43c4e517255be882f176bf84057e4b0e6814e8187d6b161b50861b3bfdabfe807
║  a3e41a41ef8a5716b8cca33114cd9849fb718e19f28003d00fbd733d05a14459afbc6f37472a8bd9028725af2350af00c2419eb4aafe3e0eaedd80a4586d6601
║  282f552927de9e90d935ed85b46372f99cdcad4d430e9d3806a466454515fd28ad19f4b87f7111ff365ca8a06662b3540fe2d54ab1740010bf566314edfeae08
║  f5f97d54d85eb93b29bd33e86abcbcfe4ba703e479cb594f8b1f60ced1309b7c56187c27ef701b53d82adf25bf31671f158bbff34651411f87da649cf458a8d2
║  dedddbce3305935e1f835d63d8dc3df6c1b0429714e0db083593a00da3cada5aa6acdd5d1b192fb29194eb25b2bab3f0ae5b8fe29832140cf436b2ee357f4245
║  e2cb96a99fe69d45621f36a839a59b110dd0dfb4ac362c5f93fd6402868c14e7511b659268f6acf87bc45a80a82998caf5e66a905dcfead249ce3369f14e72df
║  4f563731cbbe10343f5213867c4b689f803322ad5ed50fd03eacb080de05f1c49025d4ca1fe708c33208e370bcdff120831e6f4bc51f318180f561c59bdb7539
║  742e7939b8bc0d6591538f111f2fd7dc53aeb34c0acd6393e32b5404f2b494aa1381859181b3b432d0285020f69d709bd3e7120fab165a79d12e0711f8a50452
║  f44414390f109bf1a5c67a49dfbe5681615ab59c986e45262f9985302de8bc371a27e09d89bd73c250060d4b3ac45bf71559aef93d36acbaecdaf3ce4cb9ac04
║  39adaaaf629c598047bdb331d8e332f5285d2f57ce408d20d841fdc05a77e2ad629ffa9a77ef5dbd4c17fe250bee1ed1ff9de899a2c89371abc1a4569497d221
║  2f4851ec6a815342913da62a8a3da63789761dc23459f050174a2b24c9d55ef43b4409893fb4ffac42d575c9d9584e1ac359c2cbefe923ff0e0d9db3d9643068
║  d3e59f1072752773ba63868e22c77beebc60329fe5711a6aa796adfd580d8497077f573ca1b14fd5a6af06bdc49e4003cb8b51645e5a281931caeefa693162b6
║  5dad0f67c885063c3638def85de754938e229a351246f7742ffddab078cf4da7e9f93f8aafb07befe5a737abbb45b6e67e63533439a7309a2c153be6bf9a8e06
║  8b1e7846ef565ce4cfe22be0eaac0a9f5d9fc1cc545714f479a0c2240d67f1b4f086aa42f2177373980aafc9139bc7a0eb88325044b4cccd250c8c63389e163d
║  fbad87487a11269af2ed96c1b00376af79efeb29bd71392ffe93d347c026086c3d4293af053a514bdc9776b66f61a194261014631438b2c02197c572588e69c7
║  484b8bcc8c3adf8fccc265f1a5708824ed418ed2169aa9fade0577de0aecf0cb8991d205735aa8955734b5f2444a3d2d9bc1a057ab3780c4aefd0b06967941ca
║  d3bad577e68da759536e9a2b020bd839728e1c45fec26f0728120e7db5d5d977ffcac50a3f8da9cbf870c76c4bc72d24e135e1ee6a2be30a192333b544207f70
║  fe47a9ec0577af0885e90b687a61aa4f2141d68a9ce41da80f59500c254ce57b9855b5d4961d98d5e542ac05f9de85375352a9d6029070a3b64a58786c0b340c
║  ed0b4998ef3f6aa3d7d5b755183e9d7d133ea7fb701c726a771d97acf07aaa02b3aeb36a86a48880870b1841c22349131871a05fbde938857a25bc074843aa6f
║  505e7734d1da542ec25187385dddeecd7260ecfa08e8b41f86a2eeb8a473b305ccb5b6b5d67519bec6888bc7c57b13bf7df38fa1001e23492fc22d6a18f198c7
║  ce01c48ec788822073b5150d8ce40448eaabd5e0a93a1cba435d39301f86079cd32921296c4bfb1770365c73380e168eab2e236a12c9bec7ac115e4c2170b975
║  4b68f69be0e2ac35b76c7a442c78e828b4655b68925fe174d4d493847030c4cec09f6f208a6f5f1fe71600977bb534697914199ecf203ab9780b6613e2701edb
║  dd7afa5522fc6b2ff28a66d409ab93a4fbe68179e91b8356722b73415bd0673ad1bbbea609fd8a5294b9dde1b01e3e08491c01bc1163a03fb8e6956981a4d083
║  05112c355d86bec7cb030f272a374e89c2c60f2a4298c6f7232c3e76858faad4e2ea75a1afb2c2c9cdd8ee2326424a6587a4c7d1f614153a6fad0e30478692f9
║  0000000000000000000000091218222b353a40
╚═══ 1 ═══╝
*)
