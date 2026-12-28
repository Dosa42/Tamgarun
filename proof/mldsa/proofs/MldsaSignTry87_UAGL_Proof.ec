(*
UAGL ─ MldsaSignTry87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* One attempt of the signing function of ML-DSA-87, first part: y, w, c~ and c
   of attempt n for the key k, mu (u) and rnd (r).                            *)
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
(* the mask y and its transform                                              *)

equiv i1_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.i1 ~ Skip.f :
    S87.v_kappa{1} = W64.of_int (n * 7) /\ (0 <= n /\ n * 7 + 7 <= 65536) /\ UStack.v_sp{1} = fp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\ sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    bytes m0 (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r)
    ==>
    S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
        (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB).
proof.
case @[ambient] (0 <= n /\ n * 7 + 7 <= 65536) => [[hn0 hn1] | hn]; last by exfalso => &1 &2 /#.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_y := at_y_87 g1.
have e_rp := at_rp_87 g1.
have e_yb := at_yb_87 g1.
have e_n1 := at_n1_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cY : cov [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] (bA_87 + 80896) 7168 by move=> y hy; rewrite /outs /= /#.
have cB : cov [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] (bA_87 + 153600) 7168 by move=> y hy; rewrite /outs /= /#.
have cN : cov [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] (bA_87 + 163840) 8 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S87.v_kappa{1} = W64.of_int (n * 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r)).
+ auto => &1 &2 [#] -> -> -> hs h_rp /=; rewrite hs e_n1 /=.
  have hf := fr_store64 m0 m0 (bA_87 + 163840) 8 (bA_87 + 163840) (u_add (loadW64 m0 (bA_87 + 163840)) W64.one) _ _ (fr_refl _ _ _) => //.
  split; first by apply (frL_F _ m0 _ _ _ _ (frL0 m0 _) hf cN).
  by apply (by_out m0 _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_rp); smt().
seq 2 0 : (S87.v_kappa{1} = W64.of_int (n * 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r) /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288).
+ while{1} (S87.v_kappa{1} = W64.of_int (n * 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r) /\
      to_uint S87.v_i{1} <= 7 /\
          vr Glob.mem{1} (bA_87 + 80896) (to_uint S87.v_i{1}) (lv_87 (gy_87 k u r n)) (-524288) 524288) (7 - to_uint S87.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> hs hL h_rp /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_rp.
      by apply vr0.
    move=> mem i safe sp'; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_rp hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (gam_w_87 (bA_87 + 80896 + 1024 * to_uint i0) (bA_87 + 160832) n (to_uint i0) k u r fp m1).
  auto => &hr [#] -> -> -> -> hs hL h_rp hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a__sign_y S87.v_i{hr} 80896 7 e_y _ _ _ _; 1..4: smt().
  rewrite add_ci ha lea80 e_rp h_rp /disjN hs /=; split; first by smt().
  move=> _ mem safe sp' [#] hr1 hf -> -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cY);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_rp); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf); [smt() | by apply (reps_w _ _ _ _ _ _ hr1)].
seq 1 0 : (S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288).
+ by auto => &1 &2 [#] -> -> hs hL h_rp h_y /=; rewrite hs add_ci to_uint_small.
seq 2 0 : (S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288).
+ while{1} (S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
      to_uint S87.v_i{1} <= 7 /\
          vr Glob.mem{1} (bA_87 + 153600) (to_uint S87.v_i{1}) (lv_87 (gy_87 k u r n)) (-524288) 524288) (7 - to_uint S87.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> hs hL h_y /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_y.
      by apply vr0.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_y hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (copy_w_87 (bA_87 + 153600 + 1024 * to_uint i0) (bA_87 + 80896 + 1024 * to_uint i0) (lv_87 (gy_87 k u r n) (to_uint i0)) (-524288) 524288 m1).
  auto => &hr [#] -> -> -> -> hs hL h_y hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a__sign_y_backup S87.v_i{hr} 153600 7 e_yb _ _ _ _; 1..4: smt().
  have hb := hv a__sign_y S87.v_i{hr} 80896 7 e_y _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint S87.v_i{hr}) h_y _; first by smt().
  rewrite ha hb /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cB); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_y); smt().
  split; first by smt().
  by apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //; smt().
seq 1 0 : (S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
    (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttl_w_87 (bA_87 + 80896) (lv_87 (gy_87 k u r n)) 524288 m1).
  auto => &1 &2 [#] <- -> -> hs hL h_y h_yb /=.
  rewrite e_y hs ?h_y ?h_yb /=; split; first by do ! split; try apply h_y; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cY); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yb); smt().
  by apply h.
by skip => &1 &2 [#] *; do ! split => //.
qed.

(* ------------------------------------------------------------------------- *)
(* w = A y                                                                   *)

equiv i2_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.i2 ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    vr m0 bA_87 56 (vA_s_87 k) 0 8380416 /\
    vr m0 (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB)
    ==>
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416.
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_w := at_w_87 g1.
have e_y := at_y_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cW : cov [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] (bA_87 + 88064) 8192 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy;
    rewrite /outs /= /#.
proc.
seq 2 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] /\
    vm Glob.mem{1} (bA_87 + 88064) 8 (gD_87 k u r n) 6283009).
+ while{1} (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} bA_87 56 (vA_s_87 k) 0 8380416 /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB) /\
      to_uint S87.v_r{1} <= 8 /\
          vm Glob.mem{1} (bA_87 + 88064) (to_uint S87.v_r{1}) (gD_87 k u r n) 6283009) (8 - to_uint S87.v_r{1});
          last first.
  + auto => &1 &2 [#] -> -> hs h_A h_yh /=; rewrite hs /=.
    split.
    + split; first by apply frL0.
      split; first by apply h_A.
      split; first by apply h_yh.
      by apply vm0.
    move=> mem i safe sp'; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_A g_yh hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; split.
  move=> _ z; exists* S87.v_r; elim* => i0.
  seq 3 : true 1%r 1%r 0%r 1%r (UStack.v_sp = fp /\ UGhost.safe /\
      frL m0 Glob.mem [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem bA_87 56 (vA_s_87 k) 0 8380416 /\
    vr Glob.mem (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB) /\
      S87.v_r = i0 /\ to_uint i0 < 8 /\ 8 - to_uint i0 = z /\
          vm Glob.mem (bA_87 + 88064) (to_uint i0 + 1) (gD_87 k u r n) (7 * (q - 1))) => //.
  + exists* Glob.mem; elim* => m1.
    call (accs_h_87 ((bA_87 + 88064) + 1024 * to_uint i0) bA_87 (bA_87 + 80896) (to_uint i0) k u r n (524288 + qB) fp m1).
    auto => &hr [#] -> -> -> hs hL h_A h_yh hi hvr hlt hz /=.
    have h0 := W64.to_uint_cmp S87.v_r{hr}; have hi' : to_uint S87.v_r{hr} < 8 by move: hlt; rewrite ltc // /#.
    have [i1 [i2 i3]] := idx_rc S87.v_r{hr} W64.zero 7 _ _ _; 1..3: smt().
    have ha := hv a__sign_w S87.v_r{hr} 88064 8 e_w _ _ _ _; 1..4: smt().
    have hb := hv a__sign_A (u_mul S87.v_r{hr} (W64.of_int 7)) 0 56 _ _ _ _ _; 1..5: smt().
    rewrite ?i3 ha hb i2 e_y hs h_A h_yh /disjN /=; split; first by smt().
    move=> _ mem safe sp' [#] eq1 eq2 hf -> -> /=; rewrite hi' hz /=.
    split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cW);
        smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
    split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_yh); smt().
    have hw := vm_le _ _ _ _ 6283009 (7 * (q - 1)) _ hvr; first by smt().
    by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hw hf) => //; smt().
  + by call acc_ll_87; auto.
  wp; exists* Glob.mem; elim* => m2; call (red_w_87 (bA_87 + 88064) (to_uint i0 + 1) (7 * (q - 1)) (gD_87 k u r n) m2).
  auto => &hr [#] -> -> hs hL h_A h_yh -> hi' hz hvr /=.
  have h0 := W64.to_uint_cmp i0; have ei : to_uint (u_add i0 W64.one) = to_uint i0 + 1 by rewrite uaddc // /#.
  rewrite e_w hs hvr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; rewrite ei; split; last by smt().
split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cW); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_yh); smt().
  by split; [smt() | apply h].
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_87 (bA_87 + 88064) (gD_87 k u r n) 6283009 m1).
  auto => &1 &2 [#] <- -> hs hL h_wd /=.
  rewrite e_w hs ?h_wd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cW); smt().
  by apply (vr_eq _ _ _ (fun j => invntt (gD_87 k u r n j))) => // j hj /=; apply gD_w_87.
seq 1 0 : (UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_87 (bA_87 + 88064) 4211197 (kv_87 (gw_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> hs hL h_wi /=.
  rewrite e_w hs ?h_wi /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cW); smt().
  by apply h.
by skip => &1 &2 hx; exact hx.
qed.

(* ------------------------------------------------------------------------- *)
(* c~ and c                                                                  *)

equiv i3_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.i3 ~ Skip.f :
    S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    vr m0 (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416
    ==>
    S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
        (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB).
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_w := at_w_87 g1.
have e_w1 := at_w1_87 g1.
have e_w0 := at_w0_87 g1.
have e_wp := at_wp_87 g1.
have e_mw := at_mw_87 g1.
have e_mu := at_mu_87 g1.
have e_c := at_c_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cX : cov [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024); (bA_87 + 161920, 1088);
    (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] (bA_87 + 96256) 8192 by move=> y hy; rewrite /outs /= /#.
have cY : cov [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024); (bA_87 + 161920, 1088);
    (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] (bA_87 + 104448) 8192 by move=> y hy; rewrite /outs /= /#.
have cP : cov [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024); (bA_87 + 161920, 1088);
    (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] (bA_87 + 160896) 1024 by move=> y hy; rewrite /outs /= /#.
have cM : cov [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024); (bA_87 + 161920, 1088);
    (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] (bA_87 + 161920) 1088 by move=> y hy; rewrite /outs /= /#.
have cC : cov [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024); (bA_87 + 161920, 1088);
    (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] (bA_87 + 152576) 1024 by move=> y hy; rewrite /outs /= /#.
have cS : cov [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024); (bA_87 + 161920, 1088);
    (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] (to_uint _sig) 64 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024); (bA_87 + 161920, 1088);
    (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
    (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_87 + 96256) 8 (kv_87 (MLDSA87.PolyKVec.polykvec_HighBits (gw_87 k u r n))) 0 15).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (dec_w_87 (bA_87 + 96256) (bA_87 + 104448) (bA_87 + 88064) (gw_87 k u r n) fp m1).
  auto => &1 &2 [#] <- -> -> -> hs h_mu h_w /=.
  rewrite e_w e_w1 e_w0 hs ?h_mu ?h_w /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h h' hf -> -> /=.
  split; first by apply (frL_L _ m0 mem _ _ (frL0 m0 _) hf) => y; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ h_mu) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m0 mem _ _ _ _ _ _ hf _ h_w) => y hy; rewrite /outs /= /#.
  by apply h.
seq 2 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
    (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (bA_87 + 160896) 1024 =
        MLDSA87.BytesW1.to_list (MLDSA87.w1Encode (MLDSA87.PolyKVec.polykvec_HighBits (gw_87 k u r n)))).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (pw1_w_87 (bA_87 + 160896) (bA_87 + 96256) (MLDSA87.PolyKVec.polykvec_HighBits (gw_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> -> hs hL h_mu h_w h_w1 /=.
  rewrite !lea80 e_wp e_w1 /disjN hs ?h_mu ?h_w ?h_w1 /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cP); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_mu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  by apply h.
have lw : to_uint (u_lea8 a__sign_mu_w1 (W64.of_int 64)) = bA_87 + 161920 + 64 by rewrite lea8_at ?e_mw //= /#.
have dj1 : disjN (bA_87 + 161920) 1088 (bA_87 + 160768) 64 by rewrite /disjN; right; smt().
have dj2 : disjN (bA_87 + 161920) 1088 (bA_87 + 160896) 1024 by rewrite /disjN; right; smt().
seq 6 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
    (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (bA_87 + 161920) 1088 = MLDSA87.Bytes64.to_list u ++
        MLDSA87.BytesW1.to_list (MLDSA87.w1Encode (MLDSA87.PolyKVec.polykvec_HighBits (gw_87 k u r n)))).
+ auto => &1 &2 [#] -> -> hs hL h_mu h_w h_wp /=.
  rewrite hs !lea80 lw e_mw e_mu e_wp /=.
  have := cat2 Glob.mem{1} (bA_87 + 161920) (bA_87 + 160768) (bA_87 + 160896) 64 1024 _ _ dj1 dj2 => //=.
  move=> [e hf]; split; first by apply (frL_F _ _ _ _ _ _ hL hf cM).
  split; first by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  by rewrite e h_mu h_wp.
seq 3 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
    (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n)).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 _sig W64.zero) (u_lea8 a__sign_mu_w1 W64.zero) fp 64 1088 m1).
  auto => &1 &2 [#] <- -> -> hs hL h_w h_mw /=.
  rewrite hs !lea80 e_mw /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cS);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_w); smt().
  rewrite /gct_87 /MLDSA87.H_ct -h_mw MLDSA87.BytesCT.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
seq 2 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
    (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (gc_87 k u r n) (-1) 1).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chl_w_87 (bA_87 + 152576) (to_uint _sig) (gct_87 k u r n) fp m1).
  auto => &1 &2 [#] <- -> -> hs hL h_w h_ct /=.
  rewrite !lea80 e_c /disjN hs ?h_w ?h_ct /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cC);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_w); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_ct); smt().
  by by rewrite /gc_87; apply h.
seq 1 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
    (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (ntt1_w_87 (bA_87 + 152576) (gc_87 k u r n) 1 m1).
  auto => &1 &2 [#] <- -> -> hs hL h_w h_ct h_c0 /=.
  rewrite e_c hs ?h_w ?h_ct ?h_c0 /=; split; first by do ! split; try apply h_c0; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cC); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_w); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ct); smt().
  by apply h.
by skip => &1 &2 hx; exact hx.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignTry87_UAGL_Proof.ec ◇
║  kapsam ─ 27536 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3e556ba2e30f5929bd43c63c420ef970432c09c5d203d8defe0ccd3e3b7c38f933e83c3cef92d344bcb0cabcf53eef69abe5c6ffa386e9fd5dd15529bccde308
║
║  4efd9c21d32ace664a0c7a5b63b44fe0363244bf63dd15f7b68ded3bd3aa0205d66ea4f2eb41bbbecee6d4df4d44dff4601d32ba9d7f218f825401b891d75098
║  dd1310622e5d0646dd5ea854cad66942b7a51d3457c42d5bbf538a7a57f55a7379e849542200e80996e60f321f62a1bb6987bb04e17f2f18dc899154836a51ed
║  2c6ac685bdfd8a8405b19eede970c9be3b2d13bfbf37e829de9b5ea9ddedc78aacc46b4a433130fe05008c592f8f78d38c11e55bd7b592532e228bb2a4c215d9
║  1b0acfc5cb2cb319ec0a31333c27795e8f34d06416d690869bcf42fcb5035eb27ae5dbac967110d7e4c56f92ecaaf456fd103f72d7c019de03d8591559f562fc
║  ee9c870d6955125f9176b2f45f6a3c61b71138978c7e23310e45b463e713bcda75522e59a7e1b49e4f43fca4352ef36644f4d6c79570c940db09729e884ba77b
║  611d99c78ea1a4a0fdae778717ca8e44aca91e474d093009c0cdad0c03d84b63cb9e636793e1a1f48ddf25fa1861e2a70af25c330077321e8a2e7c8cac461498
║  9f7d518ffef6e0f41ebf14182b7e34dba70f6c0828cfdf73a779570987de84dbdc65026b8a2007af2f3b2effbbae14c4834303d04b3e6fae191024d0ad0b4eef
║  2b8d7fb58d19d36c880ff3de9e36c005d9e891760efdfca7ad463539001ee16a1faf22d57c72fb1be3677bdb48f225e8d3aed2ba381d829bd4b23327a67f3ec3
║  99eec7e006d6f969d0433fb62595603b6517c291d44c6d32556180d6562acc5bf3fbd4c64c5b13d06a70592baed517e635578d3d330df4122b29c38dba631edf
║  afbb8f8f550a72cc0f2e95dfca6b6316413a99f6122477ae24f44c2a3a3402dcb7f452e8a8b3970183dbf26ed4a9319db66b35791d1a8e89d2faf6d1795a5b68
║  8b7d90acf19fd8834f86c6f901afa6c9f34b7f9205d60ba2ae5ea834f6a6838524b9312af6f696402df226530c16a50ff9064823750c6e5eec9525b34f816e0f
║  03bd118533a6cbcf4e6696c913bb9842cda236e1634de8f92d12ffa249d58f168d29da462c5a57517e999bbfccf27c3e4794a24ac5236d4f4413f2e57aa8c6b7
║  1dc87bf2a59bc5aacb6e1e185346f0c3ce670d24f48a5ca5854f111b4b426fae28aa8da4aaaca5f3c084cb4a342022456fad3a4562b8212dc23974f8273e8573
║  14b2d4ebadf3103bfd6f93c0cdad3552698f8862735b15e6d7cd1372ab9c981f365a6d1a0d60d5e731c26d43cdcf434ec2287546f36c4ba696c9accfa4a61535
║  3d10c36b0c35f127aaf14eca8a091d138410e76bc76030cf976135774ba324d613f0705e4aed0c01aad4ca04219c8edb25daea4eb3006242b74c6c1e5ea61703
║  4a8823a5b2cf3bedc8a83fee907499075b58b038c7d5a094941fd6a2060572239072327b34519d72c2affa720db1389d928926f48e915b1f25c36819619895d2
║  014587f36216bfc2a74ce200f547382bc6eae11633f9592774fa3258dc54a4993f78f123628e4e70904d102ccde5afd97f7cbb579b214385b49f9889e712b95b
║  2dedbd5e3cbf1c3a8e48c583616d53ad105c00adcd1b4f2beae1a6fa37e4ab65ab3a844c11c625e8be348b1693e32ae3cd80fb07930650639b88420a66af7ba5
║  387a8ab6075e101e415c0109c6b95f198597a8a95e71e947c5ca02dbb84fee70db64283191b94bbfcef93bd9c30f04bbf3d4b5c52ee9bf722202897754d368e7
║  ec16c582773dcb63efe7af31b9c9094a3d16abe53c3c59819ad1eed073464f94603c8c88aa86f512723d1f3666dfada8d9a70dba073bb34b62323d19c1ae45aa
║  bca5027c526f7d30a09feaa0106f79ca3ff52683f0adb918939354d40dc00c49eefd9008da20f08d56bff9609aaddc48206e0d6563a971aecb31ddef8d282a90
║  e8499d0af824804d3a1f724daaf049034772fe24cda3d276e6fd7ea26a764ca6b8b88673a88db4129066f96aeaa12875354e97dfbaf79fd44083e2b908357a42
║  68b48cd8ef5171e8df8c303fca86254a7c0ae57f4d08d05b9aa37f4471284bb2197916c4ce3464df8b64aa01bca920c18f51eecdd00b47544e51ee812c00319f
║  79bee308428895eb767ad7bc37d5e561f3d9ae458d06028728d516d21490b973ff57e19b9b05ef0344aa532d3a82b8a4be57e4395ae6be967a025288156102e9
║  16328be905944b80f1a40d886f1cccfa060b28185429c3809bcdb8c03539f3177c722c463d8d91bb49c6b10aacbeb0cc1f79ad4aff8d9c8ed8022d055e37b7a3
║  c4d58f605c7ebeb1da551454c5e6f05ac8df9855d83e1059d8e0e3cd88cfbcffa5e8e46a7360202ef4c30783fdb50ac7045b8be1fc09d43448514ead7c125c48
║  6fd852003556c916cde4d8fe7166537ebf4440e7719621c5c14bbf324d46a3d871bd830c09be47d30205d8bfc2d09f0d500c2b84bbae38e5d96272e8222cf120
║  2947dddffd7d07024b3164e045c99500ae0ba95d0b4a0899975c4b7a3bc808c5f0f56e7c8369bbcc924d087f7dc99b9037685208b86087859b16e949010cc4a2
║  f2970cdc83b44fbd2fa7c0987699c234b051643bf2545b2ff636620349561cb6f8cb4440b0087469fbadaff6dc438582d01c98a389bb45af3aeb58897620caf5
║  f76c2d349c752cea7de3ed98eccaf477360db6edb14737167d0559a2cfc8581ccc0c4c4afa11d689e66b66fa653493fc32d74460c2ecfd58b4eb28364aa79e88
║  e5fe64731bb974dd2a0e6a607e2cdaea880f9a710a0f62cb97d70507f07b6c94ef185b324151d7e777d21e1127f5992f677cb7d2a09177988388088c40411c31
║  b7c4777e91863d9c97c0b739c2eee3501f87c4630e1dae65c028e944977f8b54fb3d8988e75536aedca0f202f7e7c1c363fd9dcb5a1a94ca8b4409aa3cbb9736
║  a00928fdaf2c5d09adc93f09938cd3abcf2b340caf625fc8256ba0d3749f904ca28601ff3ce3f069ed2acb196983be9f7275a0d89a71eb3669f33fe115d400a8
║  ec135048578ec12934cbedd1022e39c93a257d72c5861a34b7c9b69e518ee782105b7b435e77f7db8292bb0e0fc837a1fdf5737507828cb28ffa9629f5d7ff21
║  44c0294e02a6517348948739c03bdc56ed0e478e06201300008f9afcdffac3e2619618b46e805d1f38e30fa25c92b0064cf5059e1e0dec61691367f6340d23eb
║  59cfafdf80906c96e02ceffd5837218fbcb991b32de2068d623274efd5315c3e2f1bdb2b8c35b88d6b62ee145ce9d4971bb7d164327f20c4ba6585d34df44908
║  d3bf749cbc634f7f5a621cbdb74a51d2efc557f42c38af1c841b168aa5b3701495511ebbb1a62c6ebd212ae9a3058a3e983e42f874c73371971e5a8d0336dee1
║  dc7702b0d7b5bb4b4a02c4edacd38502ad2c54f3588a0abd1b20dca322d10df0f7955a5615cb2b38dbd20eadbf9925a1e4b509c4fb6a9c93a24eab354f9e9d3b
║  b80917f1a02d613120d989bf5f23106c77952bbc3bca6f64865087ca16cdc5e9c3098d4fa9d4ba0791416fc40c3c7390975977f78dcc3bf3c631e7327ede83b3
║  62d8f96f953933a8151e0db84f8d51a158783d958b0b8ed5a4174fbf5a28155d27835a4d9adddfb06a90d96aed9c536e6132b56abb4adf113af214920ed17397
║  c8d951ca99ea6599f50e566e98c358bb408a9df73ce4dca70bb198531aeb52755de344b1a2e9d392d0c2f7a17933af572cc7a6d38f27189d91157f021f64a495
║  2d6bb1edef053f98ab10d0456ee929d1ea17258ea261c67fdebf397542286776408a5766540d277896efb4a66f9e045346fcb627720232582dff1e41d8b5c184
║  e646ee721cfa35496b37c33bdca32d0a170167cd0484e48c4dadf87e1569280a572527ee42369fd25cb2f6817b4f196d5683d15f4099c2547e7bd5e66592f5aa
║  e252851ddd67727e8737cf2b654c9401310942ce76662f771c9e768dcc9525660433e92298d87907c23572c381b9f1ba0545942a6b9db13860dac699ebf4dd4c
║  3b75c01d00ffea7030eca8ca8f262bbe6e812aa2d290633eec8463e4fc1dc5813f0de5db526092127c04c21454183b4e3cb4a462f0ffeda1d700dc6bdf618d3b
║  498e131406776651caea97dbf63fa4846d8c558b581c6db146926d4ed2dc00ff6b76eba0e7a5b6e5fcd46939edcedd41a6acf45fbb520ac5a42fd02c4419eec7
║  2c2b8f8e2db7a1a0109054ce565829833d391424a5e2e8b3b3ccb15c2790261e5e26f77a55b71342006bb7fed96f5bc27d1ee6d883047a5ff66757cd4bbf98a4
║  abf867dac0caebc8ccf273919ea577d5c61a61998eff4e32c97bf920215c477f6db547ced8a708497710c887547958f900bd89fd8f4065dd63ff5ca534b3e2d6
║  9ee1549aaa4abcb98dc84447e5d99df02c6aac0c10ea088353243fa7b7e7010f37c5a10ab26a4d1a7e8daa6005a5039bd34f329a9c914f9bc1cc9abee9a33eb5
║  d84d64eb9b3c5b4d3c6123f62d4465d55bc424d7178b763fdd3d9e2ccad326cedae48c8a830ba286d8348ac12d982d39ca1b0f0543eaed0e30b574b757e53197
║  cb9658b454bcc494dbe075ca4b19d50d7054ead46bbc20afdb47830cbdb350d0b81fe17be4919b58c9e4ac15d7ba9f0effa46a3db5301e48ebbff544f941ec0f
║  ee42fa672bbc1d80958ffd3c4385eddaae04e3c775adf6099f7b82cc2943c73d373d6b97a0316c2f967954d6aeece04f4f0c1840e698b0de365036f458579780
║  9152fda40dc68401a8579b1e4bb808cfb2ddd4d0cab9d2f558196cc5c616ca1ddfedf1fa07f0d6902a972474b7d69d071b07e6e19fd4cc760acf2dd1624ec121
║  a41a883beebdb5465e544b921af986d0dfd51bf20bfae01bcd0efc46af24218aa7c767650592521afe9504a9f42df3a19564889c24fcb2f91fb0ec26895cb96c
║  ebf3253e3938ec13c3f1b8e97d16442d94cbc83af077b640db200b5d9e69aee0d65d7f3813a5eb6841783121ceccb367b9097a1ccf6a26b1047102f072ef4864
║  c0dbc9023a8eeabceeca91c05cd1917a31b206a0af6ef43d16999f5962cf6fb15dc9425b448d0641a850f82cd1959a620634dd1133e70172b2076482f3392d8f
║  2ed72d6c8acd57c336e855e7705fd6a350a5d9606870afe7a97609a051511e0a4d8758b5c414ade88b3bc0d66262e6d180be5e7c081452e76411f31c74348ca1
║  0d0bd937d63e86b8650db42833d1e5bb2e19d867020107c1dfb1dfc0147e7b009131efec3f7114eadc7694f375c77b13ab52e74ffdf82d3deb29abe3deefd1a4
║  17771cad742c44da4a9d47c8a3c21908c152da6756a9c9ee4c31543cde18ee25f9307c79bbb9411693f2ca0db842f842bc567431beb1e65b7c1af53fa4d8d9cd
║  9daec723aa3242a953fda7c62805b931eb686070bc663a54b4074b78dc4c1372ad94a31b1a6c0bc8b7c5d87c5504b2235463665183bf370dec82403841af1019
║  91f1eaa9a35196b95aa29aae6b42bb849de6cbf2c8dfaa87029f5daad0821e336cf290f8e401a7cc13b2ef97552a7176d0e8d95bdcf7f07d25393829db66cd94
║  b3094a7298538c33a00897c152016dad43642a555218de1fd26870e92d5ec77ec5ee3977b30f82ef05399ce7e0ae45facac3a895070c82597a87f5063c310af6
║  cc90ca71e38874a63a7a2f5249edc5f465533acaaf2802629645994f3e049d4846a336b8664bca8c45f394bdd91aec6b045ce61d5418c90fab10480b8e79f321
║  1de1ef1f1364dbcb5aea1ffe0d07347cfab9bedbe1759b27c9ce7d73c44b6cd944e2510a8aff72f182a030d000e92a27ec9a86c99aa1909b75975c9ee5216192
║  9939bfcacf872543b8c14e19fa541189e9f4086300c377c28fbd2fe886f45caced79740bb232853ccf463cd5e1f103e8b4020fdfda56df56ba1e50805108bdc5
║  f5b018de28fb822fbf735c8b984aa9d0a4cd6725eb3fe34dc603244ba5c060ce2a340a6ccbef8d7256c4a4c3cadc12a8217fc5984d7c7854e55a57d788b94b5f
║  9bb0f9ee914ec9eda58265597fde5d8bb1be572b83120b3fb404064849401e65048e04b8c081059c915d51dea715624a477ad7a989be945fbb2a945145da4bdf
║  1623a0ac82169a9a09ab5e9e0cb8a069253f6dbeea43b7885910e031667f84ce235ef2fd2a4380fc466da56a074b5ab3eadba51ac3274017767f94d96ad8ccb0
║  f98182af8b53d56849957118f17a5e23f89ca55460a4fbad1ae6b84ddbc14f4a23e2668ef0ecc9ce8fb9021294197ce32f983f4b4596080b046522e23eb467fe
║  d7cf5ec17b9a4b951b1e83716c5862776ad39ad0604e2fc597f1feba2cad27675cf7a39924af208ad4ee15503801ac65eb288bf2961e340dc5c547e1c1ccf266
║  9147d1a08bb88068ecd329e2517e1c6fb38525afbb74fd09ba207984af8fd99564d57f507152bc3f299c169a1fc5cf68d02dd5ba434605c901798d589ff4c7d4
║  0e346290931c203f414f92617277c8dd7f97a4f5fe232b3e434b6d8aa00665898ca3b4c8046372c3b2dbe7000000000000000000000000000000000000000000
║  0000000000000000000000050b10151d24282b
╚═══ 1 ═══╝
*)
