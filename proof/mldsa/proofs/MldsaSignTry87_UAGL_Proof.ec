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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3653069075104989b379e939b33fd700044af3266fe588867db93cddc284101623375c0346f66b61151142fd7a716edeca3ef8dd8425fd2a4db399f895770108
║
║  a83f29f6c1a7d89f6a3e3d25bfbc0f6a61248b4129a7493f8d247d011a3fd01d4e8d9a9a10239ffaa60e54c028985a115e6bab8bb8236a7ae456419c6752424f
║  042aa5ae136a30b0bbaf40b20d058fa05f4a337983eaf2af39174699b2e57543c9176b26a873b7d856d1c916e5f7d49d49dbb198e973929ef0564a45302703f7
║  bbf83cccd9789e912f0da2df5693cbeeba8be38e782ee3928734bbd889f90240407c32e04e905d6db56ff2bf3592bbd4f462047442bca5c2c5efea23fe173ebf
║  8dd9cde9d6e8213a196e61b26916f78d93bd2c9990810aa66fbbaee46dff5d14fc39ddc21e60f6cc1943c709a75397c3ca831078afc8d6fb201bbbae437660b5
║  0b3f282ee3740fa7ae0097e1d8e7462dafa4203d9c7d7cd1dbc1cfe0172bfc39825edc5fbb9d44a4b43e351c108cc037cb6dcc9a7f25787792867d6d120e1691
║  3bff8a431549d3bc9df981e1a2b888a9439f5c16977bce87082db3bf642aeab6393e7bce74896cdd2878dfc733fb2a1e456977ffd72c047196f865fb5faa523f
║  71e7b83a42c0c5e9a85c37df2c0557b3aa8ffb47e0655d5413251b78c8d56167dd07f371369d934d927bfc5543e34d568623e8daae3778d902725ea979b2aa8d
║  3d4bd64f0a51e80d45c8af9e31bc91bf08cd31b11ef80a2f0bffd6b9f6c55b6dc65c0e04a10b02a5f0fe1eecfe558827a0680571723d99bcacab631a841393a9
║  1631ce7831339c81f0e2a935b7e8d86c7821897d7cfb04fe6f7036d8ae188de39e0363121eb264dde994933d571c4a3ea081d595fa1ce71b637401133a5d788a
║  cb19efbea4cab482a0d05c89717da38983b64e87e7aa9a91370fe0d4d6942101feb6cc6a3eac5d423c6359aa52b45d358bde72ab668b8725b55f1a1230fc9b2e
║  4fa6d570b66c771a90bec3cf98ec6b9d0f2b6cb351d778a4ddccb650af374b4dc82eecf3cdab550447a3824e8e026211d9e392c52c7f75aaff7e2759f4e22bbf
║  9a1b430542d20706e5d5cebb87905b3dce40018cacc1df50b62aab2bc17284fa2466215495f79ce90c879dfa0eaf10de5717c8b55b930f5fdaba9732e2bf6df0
║  3f7fb004136229c4beb25d69111f00b82f22b69cca8b7749a1c4241c72a3d71e191d327c16b542559709c41cc1f8221362b3c4b64768bb0b3ad62f73fc42f550
║  50933f09d5c8b7581114183c59bb677c9ab844f3caa9e3ba80f5bf8c346d864dab8485a2e6e0e60377414aa3da8e6fa716d748276ba2af8e29abe853647a82ca
║  ad554c3b4eec16c7104418a8b55d7aec64333a469689fb03c6358aeec97fc7d16c6e245af265ec2505a4761ad4eb7eabc47d2c59e1297b59e39ba6b1c85da461
║  f7ded83debed781c51dc652f6f0b03fdb09fb456efa854bacbf27a26bd44d2774df01f7e5168586c189f1602087b6234710f890252a19b04c70942d2b20545dc
║  908732864d2b30d099e634cb6fc71f203b0f7568b0f227d57f4a5c8e447d9c647cd3cc32a58d924e0a674b2858576fae74c35b7921ca5eb1cf77189e0678ffb6
║  5511fb7ef613ad6bb9f7b837d569839f01d36677a4a682d169cb927ecdca460a98f2896a65c7da398feda411c5ce340564f0abb00afe1dcfd0aa565109b9fcc4
║  e2d04070fdab9b9d9c771fbb7176fd0d962fce1d49cc719960fef6c728522824ca5711c1f6425b876b8a799cfc71674c28fbf5312e688a889dc50ef5add7c9d2
║  f97ce97ad4f1be626db9ef74813171ffef6fa153d3c08e8b763ca807804d603d2f387190c994976bf15b1a0b1e348302101aaf7d87d96b2b6266e116d634c5a9
║  4c37d434e190799942fe8025c304e1d5e6009ca47ea38bb2ec6590a2c41d0d7345b8282870212ec1acdec144d3753b816588cbb5db79e2eb3f9cb05bfc283ce0
║  8d10a8a54d60e172d02eba30d7235f173a0d30494836684c8b15b1dafa176084170f039115cac1d0b543c3ad4f0919ec9ccb746d57a025aee0dabd49fcb0753b
║  bc16797e8eda5dc41c3a9d9dec4d4074b594704825a7dbe54a42cb75e6b1f4b630fadd0d897a6b6562f0b96490b3ae45261e6929db0c406843fb0dad0b04b921
║  7c030fe03b48a8e35f6ce8e76d45ec5ac8d0411879f0066a68fabb9289cffe39799df46b68abdb64c3845f790d4d228ba135d41ae9356ccc757e4535aba16941
║  c6a846ebdc3f63fcc9b90fbd25e3fe8bafe07c3278a10ccd7aec0469c9f755981db1e0c35beb99aa5b7b5ae5f489f470bd06ae2e8e639e1ab325ac173b6a3bb2
║  ef08ebbab09a3d245b0281382fc05841c94584af328f35657cebea2a94ca03ab949519dcfe14d23ee0ec8d657c3e8bae3ff6e7a32d7403762f9cb69c4c2a4970
║  ab9ec725b549a037ec392a93d98f3b5f6f3e263c0d51aafc255d55a1c9618640174572bbf362f3ac939d69ebfa3c8b5ceb92a1eca51c04cd602c7dae79eb8bde
║  e950c3d52825fe91affe5dcaed173c0a593b12e3f58c89cc67670dcb3ad361ff380916bf71ae2b603cccf29bd3d62c44926f6a9df507693b52308e39286c6b21
║  dc456007f55a07044b8307cfbe73ac0a4ae52cc82e942008aaa59da5ae44272ac9441081dff168769794dd026c531895f079325f3921c30a06d10a52e418f5a5
║  9a52e0997f8570f7ba280a9882342a1ff22cb3ac6a3910e878f0e594d1320e6b923fdd938faad415a5d057b8301eac472be7cfa9fea2fee25e4ae54c3e066e08
║  1f9b418f6e35593d87593481a1e09ee783be492f9908fcfc9cd2a523999c6c164d38ec559bad702b5a867fc410517de292141a8d1dd3186dce5aeaa0ea9bbfb7
║  4f8b943b76ffed06d434582107ebc7437868db4872f61879846f2d360680414e90ebb5be080d3e0a68cfb5c8eae6feb81f32e16f5ff8f8739a9bdecb46e2684a
║  6b97ad1de1ad1ad84d59756276ac542bad8cdd2022a109576d51ebf51cf190f073dc6e245c0a7efce8acfdf87f240654e3a4f1b633a1e3d7f36bf60b64fcb521
║  4fd404141c956537ad44dbd8fe972170db136ddad829564cbc8bb6e1ded082209c5d7de4f591fb12bfd1a2f63b4f6e18e1c94f34e2d9d9c701842951d32b7ee3
║  50cda261df2fff0233ca0bb2b4f667052b1209cc96cd5e2becf2d4927395ab344031d5002bf5ddc6b3e2cdaa90dca699d842899852fb2df2134afc3c21c3b2b5
║  ca7ed4c587284594b6806929c2adb5fc88ef2172758a24c25ab08587b6adde61f4508c64b61874cfb630dc67f3f4a9fa7c6c5957cf083da5e0515faec0a6f816
║  01609aef7b4b41808e263bdbbe348c71bbacc853eaf33c045cdb523345598fa4697896bf196d44b9b1fabd765258c4cb35a403c2bbf7a197d5621bbd11467d06
║  9f847cd6720ba3a2c70934b09e93be1ca6efdc1caece60014678620af3c0b85b87ece4ab20ba5ea808ba926c6cd352265ed973b91d5181a8f1c2d2bac27a8b4e
║  0ac9910bd5f9d25a79c05bee856e4362966fe0ad0ebdd18c53cc71a9dd8e82bd86bc3709dad7d5ca120eeedf6af1fcbb115456caddb40658911a0d9e3c22b46c
║  5efd566b6889e045f81f7e02043e824257f783fa7e3458655e742de5b82df86ddc52d267c13bd047a7d200d7fda988fbc4f6a83418234dceb70c295518b2dd9d
║  0eaf66c0fd3a71e13ab802946dcdbb498e2a98758ba4d0ef0fc75767f085423657a4c5efd3869863f619435271aa957fefe988e71f092a99c7bf1b7facd49cf8
║  d2e84f687c19477e205738d0835d13c10f1547205feb26e091d348db50d2d0418e3fd227820792d636abbc22a2fd998b3f4284ba4f231251643751e28bb75f11
║  92a753191b542c3e5c27c4cf4fdeb334710822d5f8332b485092227ca4228504a91bf9956a1f7e8ad2c80d49c1d7c32c59d749f8699aff39949056ed4812d173
║  b213f8788184086095a5e14840247526314287b71afb483a0eb6b0171f4ea2d7c9e7f117cca5781caa892ae2e780349702a16968c8837805c2e26b6a1c812837
║  2ea5f142923c74c68922e3ca28cf17b5c29c93c5e7e6e5f3ebbc6e6216fe1d0a2b108ce1db0d55c8d92d9717b5780b333aa293b86c27538c5170fc1297fb7c91
║  a1ffa22832a9b6e890636ac299cd0482018df8ea0770cb90a6068a7518fab2784e3008b2ef613c77b754260012fc39856f38a2f9019c266cd2c6eeddd2122310
║  03b453da53b49e84791acea5d6ce599cccf4440becd9b4008fa5e8330aa78242b7ef047a79f19fab14cc271e97bc578714c24605cefbce4532d7790f28ed87f7
║  e9e0ce676f2a26c0666f36b17bce8c7bee96832adbe994526c483f3f647de5f0d002e20e0c9137972fef9ff8b7483c8c6e472e1c82a69fdbe664bdd5188d6cb8
║  834d85305d316a5e0fb8b4d23abd07b4faf094952646a837a753a06965543357a45b4ddfa66242fe1d489bc204ae5c06ae9c1221eae93f599e9de5c2f15fdf4f
║  72bba231d30cea6b2383b82c24c654e2cc088b7403c2eeb6850372411267d014fe8ed5ef9c7c47ab98adb8277225161ea2025baffa1ad251256a9dcf544e765e
║  f410a3d91eec4c07b09eaed0b5b89bbeb2db357346451a1cd7fe27c6628ec48b0b08a4b508c9767a6716bca47423a6aa4b49c2fac0ad198ac5cb7be6b4cccaf3
║  b28dd19578f00593a66138a53256ec8d5fd8b1091cf23bfb40bfcdac7cf3c1619d32bf0e1a508a4f817549fb6b556cf57ed0610a0cb7f31938b0b1111332e37f
║  7274858045e969b28619883fc8d7a5e7490820dac566579ada38d9da5aa12295e143f3d4483cde1c7f238b41f71e39d54cf52e0dfcef539e1cc022fc3114ab08
║  13860a81620afa728b965e537bdc9ffa9ec20db0c53df43e0efac48d8804f7edbf9d2046374fbb1e15e7d8999ff86b8da003d69aba14870d61fec7e089e4a7b5
║  73a73cc8d2effd123a788048fb1ce2897e85c7be867e2076bd1c27ba002852c15b1b5e0f96f7fa7c2cf0573f213780d72d40205cd0e8bb10849cb4755e6b7da5
║  bee3bfd3b9003f6578103ed783c3863fc71f3d5aa9444a59ed6f35104dd426eac63bee5a77de2612afaf3ebc00c41e9fa6d6a9c45f0c07a5726f4c78807fb306
║  9db6fb386323a6e1b1ff4017362cf814e16b683543afb75143be1864c51ac883cfd89f4e26627ae59fbd3feb10965e6cfdb17ff3a8d154824e0dcb867925478b
║  4658f138003c47de7358249999564049c2d04d62a722a75990b9cff6c4e548855ea6e6f3a2c4c190cd587dbc3cc1384c93a21e4dcdb5b305c2d71ba7612c163b
║  1395d7632f5f1a6c6d4d8e27677a4bab1e77065078c8ff228c0ed33feb1a82cb9795f4c1db8baeaf6b7cb0f9fe55efbe922c11c486c58a7c7a28d2e833dc7ca3
║  a8b1763b853ec2048708bf4f0a4c81fba1890c511f3b87f191d6c75b50cb184b093416c33d2766f2a2411ad4fbdbbe3b080cb666528d246fd25eb919d5bb0275
║  fd22c27288f7e00dc7dbc7e54d9cdd0f0e37c12927ac7fdcdb02fb5f741b07fb717636bb547ed6c92bb7e7c0438ed9e1b49b9d6cdf8e52bc50a51de93fe90c63
║  06e55f27248acdccb069bdd5905331509439e19deb9917ae827a210b1cdf1f6c2465f6c2782875cc4823b76add8aa5c8979437e4bf5554f37afe68abf9e126db
║  d5e768648a5e5b8d3a7594be0d2535cd8a843c17fb71128bc3a7929549b0fddbe93731505b7e14027d81f35a02dd7cae84a1fb716b32f80fef5e84c274d86c36
║  d2d0242a7f616503c581eab95c6ac0081206ea5e9acfb55261d4c8bac244d58c0512864c66c1d33f524a5aeded0dad7f898fe8131743d158d8a9dc64e61b0b50
║  4a615a4bac11b80c51407957f044480eadf9ca82b1d9188fd5b2f1fcf73016e60223a76dcd948592ff8c8a371564d3c92bed0ae6b955c68f851f7d60f55eda5f
║  cb2b3848d5f163886c16f3fc9677872deaeac80e1a3df38799c573ba0c80a4a416264819713cbd2e86ef332e22fa05e84d33a94f9acc230013874d94fd0caa87
║  470946cf7b9193d5cfa70683ba09c81708e1120c9e512070b54f0ce19febdc026bec198606c1ec26c44f84d32447c8c600b61a590a5dd1869a39fba935e11cb8
║  a30b64dda6b8706bdac963cef7580f56a562489f757a39cf46b0d375342e409fe5fe864ec014f0394e08a24f7e0c26dd73c7bf836f4d67e8032dac150247c2c1
║  c315060ffa1f4f7d47f1334b58875178a05466e16758a577b642383cc3b3dc9d979f7eb262fce41a750baa458e6ab0a39c706fe807b17dae33967677a9ff0481
║  de63375f73fa9d3652fe68dff7468840006de385f5fe3a6407f2a68134a2623cf5af14d40459a63ed2b87b68753263f4d34e33e2e348fe07201498032c940268
║  202062c756962da01eb81350f49f81fc8a885f48c5480554d50808d9be5e9908afa5b68e8850f8f4084960f2f9762fa83b6b021918a15a27a76eaeb78b20e7d6
║  0d121321535cc5e84c80dd1617213294b0c90c1415333b5062686987a5fd34476476a82e52b8d0d1f8567290acade50000000000000000000000000000000000
║  0000000000000000000000080b121e2329292f
╚═══ 1 ═══╝
*)
