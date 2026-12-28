(*
UAGL ─ MldsaVfy87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The verification function of ML-DSA-87.

   vf_87                        the function, step by step
   mldsa87_verify_core          the return value is vrc_87
   mldsa87_verify_core_len      the return value for any other length
   mldsa87_verify_core_eq       0 is returned exactly when the specification accepts *)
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
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof MldsaUnpackHint_UAGL_Proof.
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaVfySpec_UAGL_Proof MldsaVfyW_UAGL_Proof.
require import MldsaVfyMem_UAGL_Proof Mldsa87Vf_UAGL.
from CryptoSpecs require import Keccak1600_Spec.

(* the arrays, the global objects and 1456 bytes of stack: the arrays may
   overlap each other, not the global objects and not the stack               *)
op vggeo_87 (sig pk s : int) = 1456 <= s /\ vgeo_87 bV_87 sig pk (s - 96).

equiv vf_87 (_sig _pk _sp : W64.t) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  UMldsa87Vf.f__mldsa87_verify_core ~ Skip.f :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    vggeo_87 (to_uint _sig) (to_uint _pk) (to_uint _sp) /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes m0 (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u
    ==>
    res{1} = W64.of_int (vrc_87 k s u) /\ frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint _sp - 1456, 1456)] /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (vggeo_87 (to_uint _sig) (to_uint _pk) (to_uint _sp)) => [hg0 | hn]; last by exfalso => &1 &2 /#.
have [hsp hg] := hg0; have [fp dfp] : exists fp, fp = u_sub _sp (W64.of_int 96) by exists (u_sub _sp (W64.of_int 96)).
have efp : to_uint fp = to_uint _sp - 96 by rewrite dfp sub_at /#.
move: hg; rewrite -efp => hg.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [d1 [d2 [d3 [d4 d5]]]]]]]]]]]] := vgeoP_87 _ _ _ _ hg.
have e_t1 := av_t1_87 g1.
have e_z := av_z_87 g1.
have e_h := av_h_87 g1.
have e_wp := av_wp_87 g1.
have e_c := av_c_87 g1.
have e_df := av_df_87 g1.
have e_ct := av_ct_87 g1.
have e_mu := av_mu_87 g1.
have e_w1 := av_w1_87 g1.
have e_mw := av_mw_87 g1.
have e_cp := av_cp_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bV_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 108800 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bV_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cv_A : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] bV_87 57344 by move=> y hy; rewrite /outs /= /#.
have cv_t1 : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 57344) 8192 by move=> y hy; rewrite /outs /= /#.
have cv_z : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 65536) 7168 by move=> y hy; rewrite /outs /= /#.
have cv_h : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 72704) 8192 by move=> y hy; rewrite /outs /= /#.
have cv_wp : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 80896) 8192 by move=> y hy; rewrite /outs /= /#.
have cv_c : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 89088) 1024 by move=> y hy; rewrite /outs /= /#.
have cv_df : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 90112) 8192 by move=> y hy; rewrite /outs /= /#.
have cv_ct : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 98304) 8192 by move=> y hy; rewrite /outs /= /#.
have cv_mu : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 106560) 64 by move=> y hy; rewrite /outs /= /#.
have cv_w1 : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 106624) 1024 by move=> y hy; rewrite /outs /= /#.
have cv_mw : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 107648) 1088 by move=> y hy; rewrite /outs /= /#.
have cv_cp : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (bV_87 + 108736) 64 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bV_87, 108800); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 3 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ v_siglen{1} = W64.of_int 4627 /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u).
+ by auto => &1 &2 [#] *; do ! split => //; smt().
seq 1 0 : (v_ret{1} = W64.of_int (vrc_87 k s u) /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)]); last first.
+ auto => &1 &2 [#] -> -> _ hs hL /=; rewrite hs dfp add_sub /= => y hy; apply hL; move: hy; rewrite /outs /= efp; smt().
rcondf{1} 1; first by move=> &2; skip => &1 [#] *; rewrite /u_eq /#.
seq 6 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u).
+ by auto => &1 &2 [#] *; do ! split => //.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
      to_uint v_i{1} <= 8 /\ vr Glob.mem{1} (bV_87 + 57344) (to_uint v_i{1}) (kv_87 (hT_87 k)) 0 1023) (8 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_pk h_sg h_uu /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_pk.
      split; first by apply h_sg.
      split; first by apply h_uu.
      by apply vr0.
    move=> mem safe i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_pk g_sg g_uu hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_pk.
    split; first by apply g_sg.
    split; first by apply g_uu.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (ut1_w_87 (bV_87 + 57344 + 1024 * to_uint i0) (to_uint _pk + (32 + 320 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_pk h_sg h_uu hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix v_i{hr} 32 320 _ _ _; 1..3: smt().
  have hx := lea_ix _pk v_i{hr} 32 320 2592 _ _ _ _ _; 1..5: smt().
  have ha := hv a__vfy_t1 v_i{hr} 57344 8 e_t1 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_t1); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (pt1_87 Glob.mem{hr} (to_uint _pk) k (to_uint v_i{hr}) h_pk) 1:/#].
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
      to_uint v_i{1} <= 7 /\ vr Glob.mem{1} (bV_87 + 65536) (to_uint v_i{1}) (lv_87 (hz_87 s)) (-524287) 524288) (7 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_pk h_sg h_uu h_t1 /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_pk.
      split; first by apply h_sg.
      split; first by apply h_uu.
      split; first by apply h_t1.
      by apply vr0.
    move=> mem safe i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_pk g_sg g_uu g_t1 hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_pk.
    split; first by apply g_sg.
    split; first by apply g_uu.
    split; first by apply g_t1.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (uz_w_87 (bV_87 + 65536 + 1024 * to_uint i0) (to_uint _sig + (64 + 640 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_pk h_sg h_uu h_t1 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix v_i{hr} 64 640 _ _ _; 1..3: smt().
  have hx := lea_ix _sig v_i{hr} 64 640 4627 _ _ _ _ _; 1..5: smt().
  have ha := hv a__vfy_z v_i{hr} 65536 7 e_z _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_z); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t1); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (sz_87 Glob.mem{hr} (to_uint _sig) s (to_uint v_i{hr}) h_sg) 1:/#].
have lh : to_uint (u_lea8 _sig (W64.of_int 4544)) = to_uint _sig + 4544 by rewrite lea8_at //= /#.
seq 2 0 : (u_nez (u_ldrsw v_h_ok{1}) = (hh_87 s = None) /\ v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    (hh_87 s <> None => vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (uh_w_87 (bV_87 + 72704) (to_uint _sig + 4544) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z /=.
  rewrite lh e_h hs /disjN (sh_87 m1 (to_uint _sig) s h_sg) /=; split; first by smt().
  move=> _ rr mem safe [#] r1 r2 hf -> /=.
  split.
  + case: (hh_87 s = None) => hn; first by rewrite (r1 hn) nez_m1.
    by have [-> _] := r2 hn; have := nez_b false; rewrite /b2i.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_h); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z); smt().
  by move=> hn; have [_ hx] := r2 hn; apply hx.
if{1}.
+ auto => &1 &2 [#] h1 _ _ -> -> hs hL h_pk h_sg h_uu h_t1 h_z _ h2 /=; rewrite hs /vrc_87; move: h2;
    rewrite h1 => -> /=; apply hL.
case @[ambient] (hh_87 s <> None) => nn; last by exfalso => &1 &2 [#] -> *; smt().
conseq (: v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 ==> _); first by move=> &1 &2 [#] *;
        do ! split => //; smt().
seq 1 0 : (v_norm_flag{1} =
    W64.of_int (b2i (!MLDSA87.PolyLVec.infnorm_lt (hz_87 s) (Params87.gamma1 - Params87.Beta))) /\
    v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chl0_w_87 (bV_87 + 65536) 524168 (lv_87 (hz_87 s)) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h /=.
  rewrite e_z hs ?h_z /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr nz_e_87.
if{1}.
+ auto => &1 &2 [#] h1 _ _ -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h h2 /=; rewrite hs /vrc_87 nn /=; move: h2;
    rewrite h1 nez_b => -> /=; apply hL.
case @[ambient] (MLDSA87.PolyLVec.infnorm_lt (hz_87 s) (Params87.gamma1 - Params87.Beta)) => nm;
  last by exfalso => &1 &2 [#] h1 _ _ _ _ _ _ _ _ _ _ _ _ h2; move: h2; rewrite h1 nez_b.
conseq (: v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 ==> _); first by move=> &1 &2 [#] *; do ! split => //.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vr Glob.mem{1} bV_87 56 (vAh_87 k) 0 8380416).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
      to_uint v_r{1} <= 8 /\ vr Glob.mem{1} bV_87 (to_uint v_r{1} * 7) (vAh_87 k) 0 8380416) (8 - to_uint v_r{1});
          last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_pk.
      split; first by apply h_sg.
      split; first by apply h_uu.
      split; first by apply h_t1.
      split; first by apply h_z.
      split; first by apply h_h.
      by apply vr0.
    move=> mem safe sp' r; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_pk g_sg g_uu g_t1 g_z g_h hi hvr; have e : to_uint r = 8 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; while (v_sig = _sig /\ v_pk = _pk /\ v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\
      frL m0 Glob.mem [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
      to_uint v_r < 8 /\ 8 - to_uint v_r = z /\ to_uint v_i <= 7 /\
      vr Glob.mem bV_87 (to_uint v_r * 7 + to_uint v_i) (vAh_87 k) 0 8380416) (7 - to_uint v_i); last first.
  + auto => &hr [#] -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h hr hvr hlt hz /=.
    have h0 := W64.to_uint_cmp v_r{hr}; have hr' : to_uint v_r{hr} < 8 by move: hlt; rewrite ltc // /#.
    have er : to_uint (u_add v_r{hr} W64.one) = to_uint v_r{hr} + 1 by rewrite uaddc // /#.
    rewrite hs hr' hz /=; split.
    + split; first by apply hL.
      split; first by apply h_pk.
      split; first by apply h_sg.
      split; first by apply h_uu.
      split; first by apply h_t1.
      split; first by apply h_z.
      split; first by apply h_h.
      by apply hvr.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_pk g_sg g_uu g_t1 g_z g_h hc hvc; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    rewrite er; move: hvc; rewrite e (_ : (to_uint v_r{hr} + 1) * 7 = to_uint v_r{hr} * 7 + 7) 1:/# => hvc.
    by do ! split => //; smt().
  move=> z2; wp; exists* Glob.mem, v_r, v_i; elim* => m1 r0 i0.
  call (unir_w_87 (bV_87 + 1024 * (to_uint r0 * 7 + to_uint i0)) (to_uint _pk) (to_uint r0) (to_uint i0) (pkD_87 k).`1 fp m1).
  auto => &hr [#] -> -> -> -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h hr hz hc hvr hlt hz2 /=.
  have h0 := W64.to_uint_cmp v_r{hr}; have h1 := W64.to_uint_cmp v_i{hr}.
  have hc' : to_uint v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have [i1 [i2 i3]] := idx_rc v_r{hr} v_i{hr} 7 _ _ _; 1..3: smt().
  have ha := hv a__vfy_A (u_add (u_mul v_r{hr} (W64.of_int 7)) v_i{hr}) 0 56 _ _ _ _ _; 1..5: smt().
  rewrite ?i3 nonce_rc 1,2:/# ha i1 lea80 //= hs (prho_87 _ _ _ h_pk) /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] hr1 hf -> -> /=.
  have ec : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite ec hz; split; last by smt().
  split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_A);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_pk); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_uu); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_t1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_z); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_h); smt().
  do 3! (split; first by smt()).
  rewrite addzA; apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf) => //; [smt() | by move: hr1; rewrite /vAh_87 /hA_87].
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vr Glob.mem{1} bV_87 56 (vAh_87 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (hcp_87 s) (-1) 1).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chl_w_87 (bV_87 + 89088) (to_uint _sig) (hc_87 s) fp m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h h_A /=.
  rewrite !lea80 e_c /disjN (sc_87 _ _ _ h_sg) hs ?h_pk ?h_sg ?h_uu ?h_t1 ?h_z ?h_h ?h_A /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_c);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_t1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_z); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_h); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
  by rewrite /hcp_87; apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (lv_87 (hz_87 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vr Glob.mem{1} bV_87 56 (vAh_87 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (ntt (hcp_87 s)) (-(1 + qB)) (1 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (ntt1_w_87 (bV_87 + 89088) (hcp_87 s) 1 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_t1 h_z h_h h_A h_c0 /=.
  rewrite e_c hs ?h_sg ?h_uu ?h_t1 ?h_z ?h_h ?h_A ?h_c0 /=; split; first by do ! split; try apply h_c0; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_c); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vr Glob.mem{1} bV_87 56 (vAh_87 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (ntt (hcp_87 s)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (fun j => ntt (lv_87 (hz_87 s) j)) (-(524288 + qB)) (524288 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttl_w_87 (bV_87 + 65536) (lv_87 (hz_87 s)) 524288 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_t1 h_z h_h h_A h_ch /=.
  rewrite e_z hs ?h_sg ?h_uu ?h_t1 ?h_z ?h_h ?h_A ?h_ch /=; split; first by do ! split;
      try (apply (vr_w _ _ _ _ _ _ _ _ h_z)); smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_z); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_A); smt().
  split; first by apply (rp_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  by apply h.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (ntt (hcp_87 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_87 + 90112) 8 (eD_87 k s) (7 * (q - 1))).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (kv_87 (hT_87 k)) 0 1023 /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vr Glob.mem{1} bV_87 56 (vAh_87 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (ntt (hcp_87 s)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bV_87 + 65536) 7 (fun j => ntt (lv_87 (hz_87 s) j)) (-(524288 + qB)) (524288 + qB) /\
      to_uint v_r{1} <= 8 /\ vm Glob.mem{1} (bV_87 + 90112) (to_uint v_r{1}) (eD_87 k s) (7 * (q - 1))) (8 - to_uint v_r{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_sg h_uu h_t1 h_h h_A h_ch h_zh /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sg.
      split; first by apply h_uu.
      split; first by apply h_t1.
      split; first by apply h_h.
      split; first by apply h_A.
      split; first by apply h_ch.
      split; first by apply h_zh.
      by apply vm0.
    move=> mem safe sp' i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> -> gL g_sg g_uu g_t1 g_h g_A g_ch g_zh hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_sg.
    split; first by apply g_uu.
    split; first by apply g_t1.
    split; first by apply g_h.
    split; first by apply g_ch.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_r; elim* => m1 i0.
  call (accz_w_87 (bV_87 + 90112 + 1024 * to_uint i0) bV_87 (bV_87 + 65536) (to_uint i0) (hA_87 k) (hz_87 s) (524288 + qB) fp m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_sg h_uu h_t1 h_h h_A h_ch h_zh hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_r{hr}; have hi' : to_uint v_r{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_r{hr} W64.one) = to_uint v_r{hr} + 1 by rewrite uaddc // /#.
  have [i1 [i2 i3]] := idx_rc v_r{hr} W64.zero 7 _ _ _; 1..3: smt().
  have ha := hv a__vfy_diff v_r{hr} 90112 8 e_df _ _ _ _; 1..4: smt().
  have hb := hv a__vfy_A (u_mul v_r{hr} (W64.of_int 7)) 0 56 _ _ _ _ _; 1..5: smt().
  rewrite ?i3 ha hb i2 e_z h_A h_zh /disjN hs /=; split; first by smt().
  move=> _ mem safe sp' [#] eq1 eq2 hf -> -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_2 _ Glob.mem{hr} mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_df);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ hf _ _ h_uu); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_t1); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_h); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ hf _ _ h_ch); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ hf _ _ h_zh); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr hf) => //; smt().
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (ntt (hcp_87 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_87 + 90112) 8 (eD_87 k s) (7 * (q - 1)) /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (fun j => scale (incoeff 8192) (kv_87 (hT_87 k) j)) (-8380416) 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (shl_w_87 (bV_87 + 57344) (kv_87 (hT_87 k)) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_t1 h_h h_ch h_dd /=.
  rewrite e_t1 hs ?h_sg ?h_uu ?h_t1 ?h_h ?h_ch ?h_dd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_t1); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by apply (rp_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vm_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_dd); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (ntt (hcp_87 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_87 + 90112) 8 (eD_87 k s) (7 * (q - 1)) /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (fun j =>
        ntt (scale (incoeff 8192) (kv_87 (hT_87 k) j))) (-(8380416 + qB)) (8380416 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttk_w_87 (bV_87 + 57344) (fun j =>
    scale (incoeff 8192) (kv_87 (hT_87 k) j)) 8380416 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_h h_ch h_dd h_ts /=.
  rewrite e_t1 hs ?h_sg ?h_uu ?h_h ?h_ch ?h_dd ?h_ts /=; split; first by do ! split; try apply h_ts; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_t1); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by apply (rp_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vm_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_dd); smt().
  by apply h.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vm Glob.mem{1} (bV_87 + 90112) 8 (eD_87 k s) (7 * (q - 1)) /\
    vm Glob.mem{1} (bV_87 + 98304) 8 (eT1_87 k s) (q - 1)).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_87 + 89088)) (ntt (hcp_87 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_87 + 90112) 8 (eD_87 k s) (7 * (q - 1)) /\
    vr Glob.mem{1} (bV_87 + 57344) 8 (fun j =>
        ntt (scale (incoeff 8192) (kv_87 (hT_87 k) j))) (-(8380416 + qB)) (8380416 + qB) /\
      to_uint v_i{1} <= 8 /\ vm Glob.mem{1} (bV_87 + 98304) (to_uint v_i{1}) (eT1_87 k s) (q - 1)) (8 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_sg h_uu h_h h_ch h_dd h_th /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_sg.
      split; first by apply h_uu.
      split; first by apply h_h.
      split; first by apply h_ch.
      split; first by apply h_dd.
      split; first by apply h_th.
      by apply vm0.
    move=> mem safe i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_sg g_uu g_h g_ch g_dd g_th hi hvr; have e : to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_sg.
    split; first by apply g_uu.
    split; first by apply g_h.
    split; first by apply g_dd.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (pw_w_87 (bV_87 + 98304 + 1024 * to_uint i0) (bV_87 + 89088) (bV_87 + 57344 + 1024 * to_uint i0) (ntt (hcp_87 s)) (ntt (scale (incoeff 8192) (kv_87 (hT_87 k) (to_uint i0)))) (1 + qB) (8380416 + qB) m1).
  auto => &hr [#] -> -> -> -> -> -> hs hL h_sg h_uu h_h h_ch h_dd h_th hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a__vfy_ct1 v_i{hr} 98304 8 e_ct _ _ _ _; 1..4: smt().
  have hb := hv a__vfy_t1 v_i{hr} 57344 8 e_t1 _ _ _ _; 1..4: smt().
  have hc := vrP _ _ _ _ _ _ (to_uint v_i{hr}) h_th _; first by smt().
  rewrite ha hb e_c h_ch /disjN hs /=; split; first by do ! split; try apply hc; smt().
  move=> _ mem safe [#] eq1 eq2 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_ct); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by apply (rp_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vm_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_dd); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_th); smt().
  split; first by smt().
  by apply (vmS Glob.mem{hr} mem _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)) => //; smt().
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vm Glob.mem{1} (bV_87 + 90112) 8 (fun j => eD_87 k s j &+ (&-) (eT1_87 k s j)) (7 * (q - 1) + (q - 1))).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (subm_w_87 (bV_87 + 90112) (bV_87 + 98304) (7 * (q - 1)) (q - 1) (eD_87 k s) (eT1_87 k s) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_h h_dd h_cm /=.
  rewrite e_df e_ct /disjN hs ?h_sg ?h_uu ?h_h ?h_dd ?h_cm /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vm Glob.mem{1} (bV_87 + 90112) 8 (fun j => eD_87 k s j &+ (&-) (eT1_87 k s j)) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (red_w_87 (bV_87 + 90112) 8 (7 * (q - 1) + (q - 1)) (fun j =>
    eD_87 k s j &+ (&-) (eT1_87 k s j)) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_h h_dm /=.
  rewrite e_df hs ?h_sg ?h_uu ?h_h ?h_dm /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vr Glob.mem{1} (bV_87 + 90112) 8 (kv_87 (hw_87 k s)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_87 (bV_87 + 90112) (fun j =>
    eD_87 k s j &+ (&-) (eT1_87 k s j)) 6283009 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_h h_dr /=.
  rewrite e_df hs ?h_sg ?h_uu ?h_h ?h_dr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply (vr_eq _ _ _ (fun j => invntt ((fun j0 => eD_87 k s j0 &+ (&-) (eT1_87 k s j0)) j)) _ _ _ _ h) =>
      // j hj /=; apply hw_e_87.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 72704) 8 (kv_87 (oget (hh_87 s))) 0 1 /\
    vr Glob.mem{1} (bV_87 + 90112) 8 (kv_87 (hw_87 k s)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_87 (bV_87 + 90112) 4211197 (kv_87 (hw_87 k s)) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_h h_di /=.
  rewrite e_df hs ?h_sg ?h_uu ?h_h ?h_di /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_87 + 80896) 8 (kv_87 (hw1_87 k s)) 0 15).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (ush_w_87 (bV_87 + 80896) (bV_87 + 90112) (bV_87 + 72704) (kv_87 (hw_87 k s)) (kv_87 (oget (hh_87 s))) fp m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_h h_dc /=.
  rewrite e_wp e_df e_h /disjN hs ?h_sg ?h_uu ?h_h ?h_dc /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_wp);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_uu); smt().
  by apply (vr_eq _ _ _ (fun j =>
      MLDSA87.poly_UseHint (kv_87 (oget (hh_87 s)) j) (kv_87 (hw_87 k s) j)) _ _ _ _ h) => // j hj /=; apply hw1_e_87.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\
    bytes Glob.mem{1} (bV_87 + 106624) 1024 = MLDSA87.BytesW1.to_list (MLDSA87.w1Encode (hw1_87 k s))).
+ exists* Glob.mem{1}; elim* => m1; call{1} (pw1_w_87 (bV_87 + 106624) (bV_87 + 80896) (hw1_87 k s) m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_uu h_wv /=.
  rewrite !lea80 e_w1 e_wp /disjN hs ?h_sg ?h_uu ?h_wv /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_w1); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  by apply h.
have lw : to_uint (u_lea8 a__vfy_mu_w1 (W64.of_int 64)) = bV_87 + 107648 + 64 by rewrite lea8_at ?e_mw //= /#.
have dj1 : disjN (bV_87 + 107648) 1088 (bV_87 + 106560) 64 by rewrite /disjN; right; smt().
have dj2 : disjN (bV_87 + 107648) 1088 (bV_87 + 106624) 1024 by rewrite /disjN; right; smt().
seq 6 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 107648) 1088 = MLDSA87.Bytes64.to_list u ++
        MLDSA87.BytesW1.to_list (MLDSA87.w1Encode (hw1_87 k s))).
+ auto => &1 &2 [#] -> -> -> -> hs hL h_sg h_uu h_wb /=.
  rewrite hs !lea80 lw e_mw e_mu e_w1 /=.
  have := cat2 Glob.mem{1} (bV_87 + 107648) (bV_87 + 106560) (bV_87 + 106624) 64 1024 _ _ dj1 dj2 => //=.
  move=> [e hf]; split; first by apply (frL_F _ _ _ _ _ _ hL hf cv_mw).
  split; first by apply (by_out Glob.mem{1} _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  by rewrite e h_uu h_wb.
seq 3 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 108736) 64 = MLDSA87.BytesCT.to_list (MLDSA87.H_ct u (MLDSA87.w1Encode (hw1_87 k s)))).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 a__vfy_c_tilde_p W64.zero) (u_lea8 a__vfy_mu_w1 W64.zero) fp 64 1088 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_sg h_mw /=.
  rewrite hs !lea80 e_cp e_mw /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_cp);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  rewrite /MLDSA87.H_ct -h_mw MLDSA87.BytesCT.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
seq 3 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    (v_diff_byte{1} = W64.zero <=> hc_87 s = MLDSA87.H_ct u (MLDSA87.w1Encode (hw1_87 k s)))).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_87 + 108736) 64 =
        MLDSA87.BytesCT.to_list (MLDSA87.H_ct u (MLDSA87.w1Encode (hw1_87 k s))) /\ to_uint v_i{1} <= 64 /\
        to_uint v_diff_byte{1} < 256 /\
      (v_diff_byte{1} = W64.zero <=> forall j, 0 <= j < to_uint v_i{1} =>
          bat Glob.mem{1} (to_uint _sig) j = bat Glob.mem{1} (bV_87 + 108736) j))
      (64 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> hs hL h_sg h_cp /=; rewrite hs /=.
    split; first by split; [apply hL | split; [apply h_sg | split; [apply h_cp | smt()]]].
    move=> safe d i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> _ _ _ hi _ heq; have e : to_uint i = 64 by move: hn; rewrite ltc // /#.
    split => //; split; first by apply hL.
    rewrite heq e; have h_ct := sc_87 _ _ _ h_sg; split => [hh | hh].
    + by apply MLDSA87.BytesCT.to_list_inj; rewrite -h_ct -h_cp; apply eq_in_mkseq.
    move=> j hj; have := h_ct; rewrite hh -h_cp => he.
    by have := congr1 (fun l => nth W8.zero l j) _ _ he; rewrite /= !nth_mkseq.
  move=> _ z; auto => &hr [#] -> -> -> -> hs hL h_sg h_cp hi hd heq hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 64 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite (addr8 _sig) 1:/# (addr8 a__vfy_c_tilde_p) 1:/# e_cp ei hs /=.
  have [h1 h2] := diff_step v_diff_byte{hr} (loadW8 Glob.mem{hr} (to_uint _sig + to_uint v_i{hr}))
    (loadW8 Glob.mem{hr} (bV_87 + 108736 + to_uint v_i{hr})) hd.
  split; last by smt().
  split; first by smt().
  split; first by apply hL.
  split; first by apply h_sg.
  split; first by apply h_cp.
  split; first by smt().
  rewrite h1 h2 heq /=; split => [[he e] j hj | he].
  + by case: (j = to_uint v_i{hr}) => [-> | hne]; [rewrite /bat e | apply he => /#].
  by split => [j hj |]; [apply he => /# | have := he (to_uint v_i{hr}) _; [smt() | rewrite /bat]].
if{1}.
+ auto => &1 &2 [#] _ _ -> -> hs hL h1 h2 /=; rewrite hs /vrc_87 nn nm /=; move: h2; rewrite eq_z h1 => -> /=; apply hL.
auto => &1 &2 [#] _ _ -> -> hs hL h1 h2 /=; rewrite hs /vrc_87 nn nm /=; move: h2; rewrite eq_z h1 => -> /=; apply hL.
qed.

(* ------------------------------------------------------------------------- *)
(* the extracted program                                                      *)

(* the return value for a signature of 4627 bytes                             *)
phoare mldsa87_verify_core (_sig _pk _sp : W64.t) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa87Vf.f__mldsa87_verify_core :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_pk = _pk /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    vggeo_87 (to_uint _sig) (to_uint _pk) (to_uint _sp) /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes m0 (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u
    ==>
    res = W64.of_int (vrc_87 k s u) /\ frL m0 Glob.mem [(bV_87, 108800); (to_uint _sp - 1456, 1456)] /\
        UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
bypr => &m hp; move: hp => /= [#] *.
have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
byequiv (: v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\
    Glob.mem{1} = m0 /\ UGhost.safe{1} ==>
    res{1} = W64.of_int (vrc_87 k s u) /\ frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint _sp - 1456, 1456)] /\
        UStack.v_sp{1} = _sp /\ UGhost.safe{1}) => //.
by conseq (vf_87 _sig _pk _sp k s u m0) => // &1 &2 [#] *; do ! split => //.
qed.

(* any other length, for all pointers: the memory does not change             *)
phoare mldsa87_verify_core_len (_n _sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Vf.f__mldsa87_verify_core :
    v_siglen = _n /\ _n <> W64.of_int 4627 /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; seq 3 : (v_siglen = _n /\ _n <> W64.of_int 4627 /\ v_fp = u_sub _sp (W64.of_int 96) /\ Glob.mem = m0 /\
    UGhost.safe) => //; 1: by auto.
+ rcondt 1; first by skip => &hr [#] -> hn _ _ _; rewrite /u_eq.
  by auto => &hr [#] _ _ -> -> -> /=; rewrite add_sub.
by hoare; auto.
qed.

lemma vrc0_87 k s u : (W64.of_int (vrc_87 k s u) = W64.zero) = (vrc_87 k s u = 0).
proof.
rewrite /vrc_87; case: (hh_87 s = None) => _ /=; first by rewrite W64.to_uint_eq W64.of_uintK.
case: (!MLDSA87.PolyLVec.infnorm_lt (hz_87 s) (Params87.gamma1 - Params87.Beta)) =>
    _ /=; first by rewrite W64.to_uint_eq W64.of_uintK.
by case: (hc_87 s = MLDSA87.H_ct u (MLDSA87.w1Encode (hw1_87 k s))) => _ //=; rewrite W64.to_uint_eq W64.of_uintK.
qed.

(* 0 is returned exactly when ML-DSA.Verify_internal accepts                  *)
equiv mldsa87_verify_core_eq (_sig _pk _sp : W64.t) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (msg : W8.t list) (m0 : global_mem_t) :
  UMldsa87Vf.f__mldsa87_verify_core ~ MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, MLDSA87.MLDSA_XOF_SIB, MLDSA87.SIB_RO).verify :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    vggeo_87 (to_uint _sig) (to_uint _pk) (to_uint _sp) /\ arg{2} = (k, s, msg) /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\
    bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes m0 (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu (MLDSA87.H_tr k) msg)
    ==>
    (res{1} = W64.zero) = res{2} /\ frL m0 Glob.mem{1} [(bV_87, 108800); (to_uint _sp - 1456, 1456)] /\
        UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (verify_87 k s msg).
call{1} (mldsa87_verify_core _sig _pk _sp k s (MLDSA87.H_mu (MLDSA87.H_tr k) msg) m0).
auto => &1 &2 [#] -> -> -> -> -> -> hg -> -> -> h1 h2 h3 /=; rewrite hg h1 h2 h3 /=.
by move=> rr mem safe sp' [#] -> hf -> -> /= r2 ->; rewrite vrc0_87 /=; apply hf.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaVfy87_UAGL_Proof.ec ◇
║  kapsam ─ 54489 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  adfa71f1814c8b92f201b820f01b9406e3ed23aa553cab0bd55ac0f2f14519d47d953fdee077e08d50618370fcbf89bc66202dcce7ef204f68d4dacc57f21c03
║
║  5d3d01cbf6ee3e55226d93d417cb62c11af1323ffaf8604bd2d73507b1405f4ce4919a86995a61f9f5d7a6d6fef274a7d40353cad90a1c99e7b236098a4c1340
║  c443e02c699709adec958aa7334ed908bc439d8d38aec6e5f998cf8925c88bb3a3e907840954e7440c74eb0bc6fa4e2e713b531c17b83a9ab0802cc784210515
║  40b14edaa31a2730a08834c280cc5357a63aa47372559bb8b8727a22778c87ec017e84ccf8f848283c1a66da5e78c08fb2b5dd19e4a6d14c097c3ba4df80853c
║  ad47aa4ce2bb930248851faf4f89c1570376e53a382a35b041e54812777eee6cbff4aa3b15d35a59974bc977673e9ac69c126a3b966d6ebda0d916815d85e66f
║  f547849b44780282c01387a69eb681bb4acb69c3ff2107b04f17cb84385d9cfc501c75b32b8eda37d60bcf8142259f75c1f5a2864252062e2756912c68d44a9b
║  819b0219a132f547c9268cdfdf57cfcaad61d8de28db6e491779b5f087405d099befb80f4bb99f8fc20c294483619fb7e80ac851cdfcf8128cc13859198b9574
║  87a049ae4c695c3c78a34798f05c6d77cebeb31ef30c643eda30cd3ee22729d689f1b0c561cade727cf4844efba90dbfe2ca4335e8ac50260c1b2c9adf973dec
║  5dc796391d7869d3fea2532c04a4e026997139e839d1c37795383c823345f079873ea71a0f2d7f6a92e3a0ac349fa53ef16ad03d61eef24b4080235e18f7894d
║  b8616ada17331dfed582ef6df66b1ed0340c6943e5e78d8d99e42ba24292e13886b97f2be5d257642a0945a85733b6b8b980d374162df0721524e22ed649bfbb
║  3ed39f5f25f35543b94bfdbef115ceb66f45a040bd8256eb44c10344f79100cbd64fc42a750909d22a7fc3357f1dcab00600774cf473b0bd525ddc7c06f8f4fb
║  48f6ae42aaf628c8dd79e132eaed27fe8df977037e404515ca92e183a13507e5384aa2a0f17cd2a6cd161f22eab2f62d6edfc7b0489e584d85ad31ed49cf3152
║  07ede8feb4d60bb695c3f82e192ff13399cde0abf61ce682262bfd51b8a8792b0dd5d70a8c98b44fbed1041e3723adab564a05fd483f2b2f914309b8d72ee499
║  48e789581e341aed9acd209f3b27ffe7648533d3df9c4da2fb3aef8e208d443295383cb5475e0ea55fafcd0097fbabc798912443c0812325863f3874771aa23b
║  a5e5df6dca866885a93b559587c0b0f30934c4323082e0465c84fd861a2de73d383dcbf1a51ccc907ad5b5b0a0dc701336f75f539050e26eb868b21b8d438489
║  6dfc7c439db3fe3eeab7c125061a5afb342a3a0facba268cf50ff455e422917c62f3ceb5e9510cf1e4a8fc45f170e04d87f972a366f45924dfbf5cc19782ee4e
║  31a6001e7d035e9107b238322f062cec9a36a7315db747c57c65b0ad18b5ff21e8e18043b055659dff962e107ece6aae990e02c6b59fe53778c979ddea630543
║  15fd2d63a710dd3d658be8712e7fabdbdb46e540fd68a957ecdb38bf08739a78eb24a8bc23276a630003c07a5ef123d3704ba6521e5a939f8d29db14c59d6a94
║  e6ef53b2f9333750a2509d785094196311783059d838169b868241cb0bb337c189c01c8b4b57dfd04d295cd879eeb1b38d556e86ca4bf49a86e00d6b357d1c89
║  32850a573cab4f50569fa893b074f3f6886dbe501dbd282d5853af02e9edfd8fd2ff0c73ebffd8c1649e98a9f3a17958ac47dacb09a08912b70e21270d1fa71e
║  3ae097aa10abbbd604674ce09f0fea70c14f857acbb5550632cbb5d5391031f44f81c3797ac7ba05c9c5f5f9e37b07c6a0f924369621fdca74e93681eaba8bb6
║  3cf8776f317aaca52c858458f4605eb0ed254600e2b54a8696302660aa5c81157d6a3514ac8fa94b05b7eae17edd4c7a21b3df098d467834d84f58ed0b4dd28e
║  844e29a7d52c0f8fd6584bb9b534510ac948dde51f438ada9036da093bc78f5c364d08b205bf93172bda7f6a537b467a189565988d9fdb117668c9f20c4d4544
║  de0b1cf3b8cceed13421583ce39d172079192133a887d1b4d710039f78047badcb1c1b0fe249e1f71b5501d0f689d0f85e737000065a284556183a32e764eab3
║  811b8e65059a44a6fee6e0e571b1d60670567c22fec91cf70faafae5208529e3be1b1052791d7f24e3344119df1d3aee17ee0c66dbc3cc82a5301dc3c5e4c5f8
║  bffc95486883b01fe6757119ac6fc6beb6082288b8a823eedd8d060179f2fe7f0ec6ca63c34cb044743156195b3ff0d428972f00cb25312d6480d4b1e0ba4053
║  5677f13ea52af227fb8b1815705b4ee18f494738e632e6d3d2a6b6554003f5a4317333f2947b31dc3c6897deec7e11f3f77a97499e514048d8bd1314778e4956
║  e08ed981a00765ea36180679fec20a9fa1b8884310c6f8258c80559348344e54c0b1b6737539a68a336b563d0a876541dffec8a66bc50353e08d2e1f34219cd6
║  1f9f278d01fa7e27e90426de8566f6ab5b8bd1db01a0b945e62fae6ea4f801de927a30581b230ed07512f55d2c2a30da3d5be567e9a41802ad6a743eb369dc25
║  85521de8bb7c20b2873dcd145bf77392f9ef276723f499343a8c407ba9558ec32ad76fd4e4fa19fd0f96959c0ae8023bafdc9890a5ab8789b8a49a4c6caaffb4
║  60f4dc4981c5fa9c8cf70a6037ad14cebced242f7f5f38791ce8316d25b505f247c6c1a8bc64bcb1b0c147d76eaaf9e078e8ed55bcdab5a686c2299da6b7581e
║  765d33bd07edffc62a62393d9e30c96c1ce00eb3feb304e0c88de39bc714c72c9bd8138febadede90346c28a85e4291896d3ed3021cd96eef8888d5f0fc72d95
║  4246088a4215a00aea944f0f6fbdac6098173ce2b5d2ecc6513d39c5c62352edbc8f399b910e0f5de75e947b729783f5c6bfa458c10a651f54157a6756c2bba1
║  a6ee117bfa8f9f0a2effdf75b33c303f6a7c2921f81518ce4aade903f3ceb4ea54098d1c9b5b7f46fb3db013b83c9626f27a6cae4fd79d73361b5c023ad759a0
║  a3c0989e20be7e6af3c0d27c028a068ae567987777afa9bf09ba978351fccbf833982a10da08e89de78c038a3ebbea1a93a206cb1dd14383e1f95bdad86381e1
║  11a33f2d2265f471260934fa6b12bcbcbd489c9b00c8dfdaf488b70dddfe29d0b3120d333c1861fbdb2ce00d9bac0052c836a7e0fe13db773caf49bb810ceadb
║  a42926cbadd1178f23441ef943b5124266c1d0bf53ed8f4115048226f2f421f7b2f05ac9856ba809c6f4201b93c371c48ea621195159c39defdfc369af20b83b
║  7a9272b38f0bca40aa612e646a13e58c6bf37aa2c9b2328969c6c64120c2b73aa54c61f1688c3a6f54183b13dca8b2cad51fbe46155b2c30b1ea47069fa7ec53
║  c2d73e42a622a24726db3bae9679229a6882e9815d10c7102df3ed18a0b53d07a0e68c02ef241b07691b54399fefc5ddaac895957719651f02e1912f79bd0b4c
║  ebff99b2fc58bc22efaea129609b4c834ee91c3d58080a876da9bc0c0a31fd5c4139aa7094666f2b2c89aff662342c49b88cc07972507c89a05f6be158991702
║  0e0d78d1e2293b5292534cf10628ba3a3c9a92a2bd1abfa63fde8548d9b2c707d7621f03c7f5295845abd86d6fc66acb36d5003ae1dc16f82bc7ee9946fd850f
║  969566870ea039674c9558885bcb3977d7093fd99f1e9253a118871e4beb88ae95a05f94cbc5056f52d9a5aaa5a6f7aaba8903246c7d86ffc81617cb95959aad
║  660d7022eaa3c93e2d919a1e69262843e0a79649189fb5bf03acdd24493208df2f3544ad7597bdb218bcbdeba1186a64539ab314202497257035c045c3ba0e9c
║  41952a1cef360a9f7ca68f8a5cf00223dd2704b7b3753c880e77395f29f7373eb40e155cd3657fa7e55fe09cd43631becbae5db7991009ce04332eff198d7894
║  e3e8a9617ccd8a86aa6ddfec92c9abaf1bce811a7f5c403007db9fc9c4094f3bc4946dd8af11ba690176764eee8b4970480887a8485eada19e42f43eace99f19
║  a4188c428a07baea4c6fd025c1c1cdcba4f7009f495a2be409b271f3576f3d44d466f4922c47403b7fa319fbf4b3da5dd71d5bf29a167db57b4311efc96bc32a
║  38ba91480c0d3d01e70510f987ce2d6518f65cc6473198515b7332c366950d43e4ab7d4cdd8d76896b59a2863f03b083e12601d51d8d212d1ab6730632f4b79f
║  7d32077ec978621adef53900b93b09bbb0e2c70c2868226a41d6176bae4b5e761ce835f619b7d17fa908e4779944aff8f168da18a956b31eb0947c4d033c0544
║  c833a5af35e501c5568390c969d1d81e8cca3a59d185118a02d3c102c5cd25478f2c2d5a8681ffb2e686253c362943f6adff955465fc66541d513cbe346bc8f2
║  843a53dbde6f934577040c4d5ad3028eb9f07078f2bca8eea8da089195d567b71077c5c0d5c4d28c540c118fd92c6f1d8aa73697d7e5842d9531f9665e92d661
║  219c9f657688b698d5a6f44ff038b9fbd348c30b08acc392264ef01822ac190c5ae62f1a442a7817d46f987f94070885989150934f15d597ba18ec5e1fa883e4
║  c59051906be31fecb0f5dfaa899d7c417daec9cac76261cc1e049e997fc5ba9928cfce8fe32a6f573dee0142df72dc4e126919746a6fb7fa4103c8c72abddaa0
║  f154153935ee5364fc7bee7dd041c12be29ae62fc8971e6bab87940535650b13dfdc0f005130989154491e6294797fca398b9b026f3fd9bed24cd87edfdc8e15
║  6a4644541224708787953629e65fb485bbf58e421faf231f95a14a302c05573ad14d1eff1e89be1227e68e88cce31f0de7ae2ca8399e013c0df18b7c4d74cbf8
║  1287046759034c353f5670f5a7552a78c6d17b1ef46666dc93a002773a1241f46f5588904ca8c32ff63e715dddfdfc1f2441c7f6150bf78897ff7e72766650f2
║  a82a6f6a8d7b0863cee85945f3f634c1f2b7f4a688d64b52a3e9cd8fcbe09472b467fbacaae72ec39291f080e9995f92955aa42d88fd8de6c14b92e9d2f5983f
║  0b518dc06f4bd459b7597e2d7ca3dd00036b5cad6c20faa765870461f89a6637a6b1db3b04dd29b5e36e054a1af4e108f9b610cf6549ba3dd180f73c698e71ba
║  4205046a82f08e18832eb85107b2c8442086ffdb47e7c1d3a694197fce486e36ce98203628d9825f983cec19731561dd212d8e94b1c22334be44041ae63e502d
║  35f7122ed8b6be62d8363cd8aff928bc46f3277dc78c8d801ab97e57989ec996e211ee42c15acfa40ca1f619b4b1899b88b9b64fff00d561b85457b09591f614
║  a96397e2ed659cbc8835f5818c4afa6c9afa3a73764a57376171d3c490cbd2bdfd23436bb8ec2cade16417c4f97360910beb67d8daf537ee44143319ddba9e4c
║  59cfb63db0ee590a0426110ebc0793fa7e754d3527f4454b768834a74d723749a10f36918cd5dc4d34d228e1fec589f9c46895a7142de3125686401170a28f52
║  77a2ca1975d1cd8d060b21e76c81cfb03ff97d3ad6a06be64df1cd85a4a30c2b872fe47a722e5629134da13c708ac1b44f1f309eec75da8bfa84fed89358f3a1
║  00d4133a5de947413af6c4ad35f4a1dda4be90d3e3f5b22d4def246679fde1a9f94cf4cb82357f58889dd445a7635cabebb60ee9dfffdb194b1612fde2a24af0
║  70c7b79f932ec21d2a7cf9a072e5318bdaf56a641e32549c551915aa6ce1d3fb0488e086f0fd4da2c586a0367bd7e22d77623b72fe0f8165e1f24bf8f83f633e
║  0324f7d9c18528921b552cc2873713e9ae096461ba837653d1cfe90db6ffab4197cd1bf535007770c10905a49effa671ed895d8ba764cd1d93640ea607fa100b
║  ea815f39c40e0ead292644148446a1b2c7d04a29798dc009c2a35ea499eed570457014531d2acd9a5f7c4986fa1d4fbbfdb7859717859534db3137d9bbfd4437
║  ea3e05563dc9d8d8400f64ab82424de8bd246be134cbfdeb12fd5c6823951ef235bf5b5946461ef616fe299487a2edd0be69cc3eae94d08f9b3f2608cc9790cd
║  0783dcb78e30d34791ba34ca74938ed810e6f5c88ae78ba9cc3a88c1255919f128d8c979cda8db95e8bfca1f29d91b8d64e5c6e7a367a3d70e46e4f9c8a260e6
║  215a3741983d478ea8ae677f74e94424550dc54434684d8146238e1224e817664dad76a5eaa4f3362d374d4ea2d0648f8a533310aa10cd4837a934e780fbed5b
║  e2b9d3fdc937eeb5149c6ff6a9413bbab5ee17b66a9b420ae42bd59dfd1419b54ec9f41abf0e6e96d414dab1a364cd26e908f1183c77771ea6f8cd3f3d4126d9
║  3549b899c37c45d69f6ec2313a8c60a4d503538d03aee2264a088e0339be3594bc0d2dc5ca25f83576cf43fff0d0343c26d517e7681b69847efe3fceabaa6841
║  813a98006d2eff17b51a41bf1258bffdcecd3ed7f19e0b6acf02737f7f682d5470c7fb3d1ff37dd91c89dae03d9ad5865a162ba1194237046630f75484f0762e
║  0f4c65f0041237da255d80a6c41e333e5d608588d8e53f629fc8fc265a686c6eb2c9dde02c2f577988abb0ea1a1f494e54595c00000000000000000000000000
║  000000000000000000000004080d161b242c33
╚═══ 1 ═══╝
*)
