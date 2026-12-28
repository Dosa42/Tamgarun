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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ec46b94bef2f4b806627d04361403c756ce5b599f954d1d8319458c79ce4555e77c4a6ce09348c66212ff9894aa092df3929467a5ab8aa1afa50e4f36ca1a708
║
║  7d6a9aa78513606db04b926cda6b909e5bd60f13a9dd339d4ae73604b00086be464f977efaaa405245c9c02f00ea2d5d92c9f4893006a03e00e47f5064a1a4a7
║  03bbce8aee829568dce73a0e616420dee2862c2fe75edf3a8d5ade79b17ba38f4e119ef94b9d1d97c67bcdff636f142dc4875a0809f0f1b325c09f02f28af90d
║  e846b1167cdb94926f9d6f86fd464063d7a0449d0c5d5325d86d26c484bf5b2d93c6bce64a4186da162248f6192de82228c5cd1488b242de6aa44f59aeea3197
║  3a3604ff674fb6ad249c0e25cf6e8c9718462d25a2399fe681b64cbee9e065005485879c1d3d888d48bdb52b4d7ad2786315e9abb69812ddcd0c8cb56880e780
║  fd0d4a742c625330d4449bc3cdae2c892482d825bb2a27caf716732388834b336fb96861c5e8d45e94db83c3a0db495c9bdcd8a8e72ce1a5c8f185c1cd82d31d
║  e38a26b7e8ea9a0d04407de6173d46f4d0265903bb32ad87782dab31a9c40f7beabd12c056baefc70c998aba7933f84c569df1ac69453c10da2db2c2ad00cb5e
║  742b28080063f52f3a51d6b825d86165689202a059b9f88b63aa57a3a7605455f17e179954599445175fadb7ae36892c71b1c5934447f3fffc04af39e973a1f9
║  88cd602046cd903575e3657e339fbdb6645bda085fe4abd71a58c1999f762f603ec764416aa0007e57ac088a307014858bbd6417af95f00feb6839e70f712913
║  89a2f7728cd8fc6a14f6f196240ea937943337288e8bcca0dec32c42c09ea6dbb537fac0ad9fda7cfedbfae43169dcd1168473b7f37011bfd21deee0df1c96c2
║  a3e8f2cfc4b2c77b66991e71d8881db15d2d81bc2f89978bb54adbe87c56e6fe968633937be16c15aa24e6bfe0eaf1ba3dd922afc4c54334d61d8fb54e48e4a5
║  23ba963fc12fd8972fd617b26e105e092c8db220f2b6a05318163f257fe44e5a59769d4e246e0d9f6d9a7fb830f286d58cd03160d5fbdce2b7f71babee6dffea
║  705d03cc7267a4b295d5da15cb7154187c1db38b4bf4b655bc831c586046571596935d19c8a4463127e3c868106fa1934673a913f2d91a8281144a33e539e703
║  7edf00d8c23ffc7fab02d99f0d42711eb73a7440e8fdf5d2bf48adb9a58a54f3a6849a04faf86b8444fa431b7eea207ca8679f3079968d682d146d36e1018ebf
║  febdbb3617580bd943700a07073e1365ffab283707d4f2d162d96270e35bb21207404864854a387dd37a8d4299981e8854a2507ef54829a25d960c05a686d098
║  86ee6bb98dc5cecf7f2a2e2574d3e81cb06e779aec44cbaac4b7c056fe81ab47a40d1cb06e2095ae09cc4fa521faa4dcf4fe03c2f8eadecc57286650bb295b15
║  a16f935cb794cc3b7ca8d002099cdc7318ad8a3a7d952acfab02ad4d66e2d5f7b428ddad4e40ca3a6ff94b25f8a5aa04dc5fd7c1363122bb3f1bae468ac92e4c
║  58aa189e34a31c8a96507aeccb38096e5a20a357a497a00285b3a1355af37ea8d55661dcd42636cae44a7dc00b43ba8102508848489e843216ecfa5ee5e54a54
║  c28faa0531d176b774d36dd8a0d7604d447d2e80ec8c3f3afb64803248e9f3e0e2dd40d5cbd8c7dea756b16afb850936e317d12212181b0c3be7358e4f3a78e8
║  ced364e27883626fcfe2c2ef5db0c658f0c355a4c2f81160c888c2b36bb7bef20fbf297d1680f287583f3c7836f868569739fe336d7facebdf54d83f496633d5
║  e52dd905324950aa6841d8c2cc8c8465575611852e35e830456cd7c174cb09fc158039149047bc3afc005b0976ff3787de96d5494c59d86c1875dfc37c38a754
║  e6cb47ed2682c7fb604dafb7e077104e5343d9ec9561f6101528e39059665b72f46d4c6144c05b5b421032c03b2e69f733bd516930c9a50a85a18841696a12c3
║  46c672466a771a668b59b49cb221e10cccc1e5f2683939dad0cb62f40bc5980c0bc3b1ed07deb73558fcb9ff7ecb152f11ef0a93289bf34770aeda020cfa1331
║  02247cf275e9e5f117b42e09afcefbc7091541ef0d3a3f3457822289d0a006b0c4eb4b2c3c9bfcc13f1383332a092dc48ab0464ef8ded27a4010cd17ff297259
║  cdd8f4a589efdbfa5bccc4ea04b4169c34d2056ff6f76aee35e08d141bd321acf1b5431cba2210962abe7c8482d332b33a0d9f56e44776280beba9daea05af81
║  e21914bb00f9780effeebabe1dff7a2b02e9ed8d334890f421a9ccd126b797469785c2481849aa2f1bd9adfc098aebc658046e8d6cdd85ed2c095a3b101f95b6
║  ded6fbd99e63eae25537a298a0fc2072397cc39df596f976ac5d91afb29c771d4a68f055f42ec166d174ce6a4daaa26fac0c2feef108b908c96a621a58294b0f
║  80225307b58a8b83504147bd391f3f4d62cc2dd22157a871d8ed9baa8c9ce5706b1d958562ac636a61748aa90e3d957a1f83d54b50e8d79755f00cc41a416e3d
║  7d75bcc35eac95c3a3c63dae383ed3123928cf9eb0646c6d2796126ef4bbdef96c5303bc2f080d2967b713c4a0539ca4543ce69574683d2446659291e6b0598d
║  ee8b4401414efc9bf10b8dc2c037faf9c90703311ad9dc3bb8ece93d986246001d80b063f0c0dd844f29e689026edb23f08b3f30b5836149cf44367d056c218f
║  6b46edf980fc1f20244a6ccea104af86339c1cb2c53b70e969942b73b34ff737b5d9aebe0f4781f36cd7e9c7d150a93ee50e1719cd46b97e5420baddf654fc42
║  3cde0095b94079594068481b506aaa3067ebc3c44c78d6dc7e6b9c83dfea364259532e57f1a3ce0b79eef58f467f8b6c3528c22c55aae306e946a410094c80aa
║  35fe3434eee1a348e46871ebabb7c0e3f579d1219a76b137be6c3c2afdd0136c16b24d812945346ee7e14767c574d40af7328df1cb47748be8511d9f7368d148
║  435550b04f62ab9e28d95c0b2232ab63ca2024884a77e39ffffc1f1457229e316112ff373f22bd9ae446415774260f6f326089f7661c8002e6696ac75778c333
║  19e7b60773c96d390fe6186ca2307a2736119d5cbbb46d8c1a1a50084602695722ca3956070c6322af78b3971c4cef80233555715db50847e4a48f8b062a375e
║  d0a41dda669839a8350d9b3ad0517f141230259e835c37e6dd25a886b6affe2900714eadfc0efa5cbfd7b72196278f5e65b2c7556292e873a5108ab2943e1518
║  8ecc967facade0f209fd48e1647af0f6628a5fd7f9240ccaf58b9ea436be0a8c93f30eb1e1fef0c8d07d48aabcf49ebcf30b429ac3a7fa9e44919b92a3c58e3d
║  f3b084c186010c13395aedd61b629a05f42677b22e32fcc7dfa02eb5dd6511e6b3914cd846967036e3cf377baf71556b1da377cc33ac018ab77015edef508bf2
║  6635e3a86bb65957a7971fc0639b5d69587cd9b3c1259fa765bee2c57852cc13118fc8bde981b059f23e109b239020fe9be10d98e8773d832f1559da8b66680b
║  5aff8a47a0a57830444bf9ea6805b707b86d96a5eabdaa50089ed3bf1f1ff7e214ed6e17321e37db1fbc8b49c54e6e28f829ca11c0d8bc6e5c305a636d9d32c3
║  723eafebfa368a9eec349569a613193d169b6df6cf72d30c56b077e9c3f20eae3e5b617a4465b332e6616b0b7d3bff44635a1fdbb7675d5d3f7005efed45a98f
║  90c6de2fcf4fac8e5406070ffe85e54e2cedd2f51fcb397c687f43b8f4092d6c9fbb0db4056d17f40a53edceb2ae681176bfc4cf5ab1a78bd65377060e4afda5
║  ac161535e1e571c39933e6dbc5279b6cd5aee4dde3ec19b3026329797bcd9a7af5772a12b39faf9de5111024f48d886d7cbe5bf047391ad0a62192813a88ff2d
║  ba6dd1c8de04de7a358dfd0d9465c9338646ff69285aefa592061ae66dee0b4ef624d951d74d657ee86931cbb190e3154e12ed1dfa6acbc419dba1672ecddd47
║  b06cb7c76c25a8a862e9a0b6c63a0cc2cc2e4edcfa07f77211f3e5c37ae924c44e01597fc9fa50c38f8a9431cca657e3181852ede31110d5b148ce0a1414d6d1
║  7a5e533a9de1333f8adcf9f0331154fc664d928c49c00d66d71bb3669074a1b0a5d21f1ec00d262818ec829825585ccc64f8a18587a3a67fea11dcbb5f4e7e18
║  cfc3ef86b8257a21875bbbc8ff09fdbf3604628ddc707750de8525262afdeef1f85cec31b9b567baf8c9463bd0607d657802fb3f96b0149f3dac8c9fd78c8d83
║  97ec485be16c1a7016c1bb5fa61296456cfa3c596976fb7f6835a102c1de876bbee4b10a41a2107970a6acb531ace73b0d49f47c7f43cff9332421220099873b
║  668fa2afdccdbfa6aec70941e913519f0d59a1f0898588faa58b47a1120589cb01bf954bb84f55e2b0e43eecbe9f3b25b111cef876328087c6bb66560695876c
║  b0b2bee504f2d1b415f69aa8bbd6f7afbe8d6a22fc272b589d9ba1183e4a4b383ff52eecfaec0004330d6e52f69dc06b4ba9741e8ac83a7d50a27ff58e880fd0
║  94414e390363519c947fe86ed6259d7cb3c968d825e555d570fbf12b486e7c5616714446f809df645584eaff867993a1876b2b48e95bbfa742c7cfd485822d4a
║  c7b96daf57885218fba9873eb0d1af3cde59ab0792433f7654cb86ed50634037da99eec0622021bee7fb8ba35aa7c3591ef0289604101bbfb95dff6b25ab3008
║  6983a954f158bd0f25a3af719d0001932e737e4076916ff622c76beb3feb5edd3fed6d7d4d286ff62d58820693288f2a1b5b9f56b17634dbe8c8f68495754040
║  9638c010a1fd3f6b318eb039958942abaeacd6f39d613af469f971a2fe136310d94b7e75caa0f3a7156ee7e8816ccec55f58d36843cb9dd2cc9554c169b2f224
║  c151d72752d9d217cd3adb49a0c966964a84302ee86742c2bf2a74987640c55a50ff592bd5a0c5c7f71613cb594b6eea03cbc1ab15b51c87224fd3e4eda3d129
║  6bb6139829b9828155a415c6adf810cf74efd371a8c58fa5eae9ad5dac126aa6e8d7d894bbbdecee554850716a297724c15bac0b2eed32faaae7c579061c4a54
║  9dcd2f30d39415b773d0ba57e3b154015b76264ba91d8c3786a4020f6a35a91375e35b0acb08a91932a2d2e7a8bb56266efb33cbf571c25024bffca81806f2bd
║  af357e3df39a9d1c67e5e92c67cdb5c39284fc32c3e18186abd165cc60d7f383995b6e99a5299024806d15893a62a006e469f24656ad0e146e2de39a10af4cc8
║  a681cbfbf7c084fea9d3d49ae80a3ed125ad60baba14d3d7c0224d289f11c8198ee48be7d320117fbc0e7530163dc8d0e6e310be53288a54af1b03710cf2e641
║  2498e36c08012dca7c8f1d12812c7f9c204879a544701676f01f4ebedf7dab2a69607303d37c085f72bed22d8c22b00c935e3392e40ef3c1e9d88fdaaf99dcae
║  e4610cf98069a9fc9366d436d0289b9916b4e129440b813b111c6e6e3ec5e6098498e9bf5b67e962db2fbd379d207c19b52ef193f7bee43d7aa9d15c74e16dbb
║  1326a603d74620c8fc6b1074328cf8cdae649b72f338d3c5c8fddb2edb55de7e4d8ddf9fcfda27f717b422375b9a5133f4495b8d0bb76f4d97b1b7f469dfc4b0
║  fc1c92fb151060f7cadd35405eed36105870a12f73f5802128214b5220dc85c8730adf36ba7d2eb26d27b00aee0937ba3b7f76cfcd619df933653f31d7a5c596
║  0c0d67d8c69507f117fef311cbc3b22a5699589def300daf36cf0bf5699f1438550aed4963cbbd910e5a86d851ab85fff17d1b64c50a5a1d0d03e9a188bd55b7
║  70ef0195a42997e18d9a3ee9f601c60f3528faaa875dfa72acf1b105706b3b53f5e4c4f1bfb31da24a62ca80b4409d9c555a95aed85bab95aac8fb051333a441
║  5f0506aa80f1edac5ca0efbafc4f0dcb08c123b65d1dd68fcd4abac856ccc099d1db3debe713e84bb7d763b8baddbf26b9011f1cf58887480a12ba7af643aee6
║  5eca518299a540522bef6ad6669cdb7f91dfb01857572742c1279e16f3230963ccba5086d9ddffc81762e1329cea48b627a5308cc21f637703cb18d3421505de
║  8f4205699ac7a615dfc7123128782329b2f4fc095d23ce80484ad1b53bf1e11bf47324fdf80c38bc9c3bbca035b98406e8ed448b1a0a3488b6146f36f9dd67c7
║  de17454337d71aeeb3ba0c06e6eef50c8cb8a98aeaa9a2d7306fcb74b55bdcf0e938294bb43c2c5ef3d8dab9334d72481d9cb1d814541806da811b2d75c4484f
║  af5bdff87f24144c84f806d8c169057c69d86d24eccb37c729ee90344a4de96fd239b151059535f76289b57bc93d87e366e84c3e36730992d6db4a4cc386df43
║  579a33b010bba26778b438a551bc452af92299ad1e6f62e2efa9dd231369c8e8109ff4c42fbacabaa5aceb8d856625dfa19bd5288d218a6d28e653af71bc4571
║  1074886cd3b877c2b44ce74eb37c5a7911f60e497693194ffa0ebb693cf96ce92a708358ef82eaa7284f8573f642db765b0071e542dc7241b7db8b0e453e9382
║  103868aedafc23414f7581c1f20c18394550c9cf101c1f4a082b2d47889bb8c5d7f4191a2125455e90a2e920343f495c97abb2d93f7a8189fc00000000000000
║  0000000000000000000000060d1418222b3439
╚═══ 1 ═══╝
*)
