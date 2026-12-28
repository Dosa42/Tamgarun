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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1aca81d0c0b235d8b2313da25871349befa59d3cc778875123552ed665e91559a2114b3d0cbe8915fbf5640fdd44ecb79557c1e30f85e230b7c1b4b8a491c104
║
║  0ba86e0657fcdfc701a701f2440ec84b6c27a7a43d437031dfa02be274c5a82840ecedfc18e04329e58b9f440c7fa340d03f5e478a27f667f1be088a31790de2
║  79ebe2119d415a28d742dd845eab805d6a0d6d4a0002c9185a2976eb2165e4c30ade0ef3f77523b136e7b8b3ff87d9782540a4cc5dc3e80bfa482a9c42efaef4
║  712a5b4a53d65a3350a0573a3f5e1889b5268154b4e14f4fd553b6bf545810d752668f89497585f7a5252a97bcd2bc77a621e40bcd57c56e06e0ab7ce0c9639a
║  18cf84071e0c37441d5de39941917056b098d923720552c66f04d818fdf64cd13662e55a8c4db62019ebb0757b392afdca42b023acc1b7dabc7c50aa7b2eab20
║  79d99f2341e86d39931c70b417a790e87f278327e03c9bd321e5cd823fc9704d30a17a972fd60b935758d8e5656713fd06e74e089e62a79dd958002277285ffb
║  95c5e39a5f617e4cb8482d0662c3614f343b5a1dbd067a8736210bcb93bb347ad2ab1a69a248776634c12198d9b6d2a3ea898633911c2474e62917223b72edfd
║  a20adde0d23aaa9291d959853b7ca090dc785df1141fb07e12f636c444b2659359d5c898c0e2d5512aead888e39f9cb171f8652bd41597637006879734ad8c45
║  523aa58a119f788f11aa5e5cf1bf77ab4337c3c03617441eecc1a5e84a6d1a23a62ed61193739d98563867775d15482375d4f772ae6e9065d7803966f813b17e
║  87cbc4b5f7415e397e6bbbdcb934e12ef858cb8c170908fde4336786b07e4c873de8e290d46ff9edfc1325ed5dd418d5b41b3d651b258baab9821e6473c6049b
║  a3fdc08ca7991fd62d990236929257d9a5f48fc6d53d6c55e2d178e719afd7263d2757ad879d1c624862f09c7fbf25c10ad05ba543b8e0fdb5c1d50bcfe1fac4
║  2cb1293a9333c0f05c29996e3accf292329ed8d9971c1df439a4da18a6e6693a5290a431ee30f158b2746d1054c92c8368bc027ead11f782955f6c7243b8052b
║  ac99e587455860d875aad3ab7e2069c89b71c023be41ed346cc05a63bb2e2a234579a2ec68b0c128b2fb4d5610524024ca6ff591e3c25656dae712790f41a9c4
║  88c4e17d975d7abe5d1c50e47c2e125ef9303795713851a01b4f4e45191f39d2362849d2fad6c88607ff14e801ba2210bf4626e6a808d73b6c975c46d1dc232a
║  c476f080ea022ec595a8be3ce5d05a6cce225e89356da005eb72d85ce5f07b45277b5786c64666fb0f8bfd0982d53786bcb01970372599bd9209c5efa0ee24d8
║  d6b39e59aa39c8f381b36f94a386ec71345757125bcc356d060e9357e751998a1fb700a931e407e4a18887b20f931cc9c68926ae58119d9f33b60e21e3cf1a46
║  368502a8f2da646b985b5c1463f2b9a876a84322c4b9da10457e8ea905196ece975b165d7d28b19311284d2a42af9af6703a2324025b9184dcb7c153827d7939
║  c50286aaeb9e093c4010bf6fd2f400cd712770b7b4f460cea30eee798d141a141e11583f38c4b3f4e6d30017f4ca843a7765ec661ff356c79805f5c6ab714705
║  c1290d2b02a9675d63379d5ad43ab0698c6acf4b4aa7f2da2e332ce3cbd524eb73f24532a7e913f6648aade831f8a74e84eaf914e44a398545ff156162c19137
║  0f91981c71f2dc64445dc87de21839c18c4327ff85d7dfbd215ec3c8a9093564cbfcf5083886cb24e94b24fa5cad274b60fdd4d213adda61ddf23b97a02e6743
║  d623ac2e60f7b1945eda27bf3e96a318d9838376ca6e282449a1f305e2de9641b70becce43836a85102d40743ab4d2c744285a6b83912eb77fb6a244b840e052
║  d3e78fbc6cd53c6b2d9a9fcdf58e1a282e5d741e5cf8156a773a53f0a118fabbe144d0a067cfe2b9432c06ca5b9495889b44e2ca67658cf7eb38dd8f0e07dc02
║  2288b0a6fd411699ea37392e5dd1579bf4593a5a2c7803aad3b0c8711af2159e4c48d6d8ec4478f5eefcd5e9ced0d90c4cb9cc7e6b672b83c5a20a88836a37c4
║  8f1cd044e450304e4ad9e3e98bb103ce9f6791f6da2e7215f94de7e48a18301311b47b37797209112107105e6397055cd7760f7184c00ef978c3b9a59e6525b7
║  b6d2f5ab64708e296836057052d20be76f1adc41061eed6fcc04fd84ed9a136efbaf97a1adf89ca424c81eb39753a1f3d2da8791bef042265f8291e11870c289
║  228cc2dc3d1fe3157caf8c9f61758b32de4227aae449d4128af4213ded4aa7a6cb8e60a165385884d151db838eb113af932d051ae79e63755fb63e5575273d2c
║  5decfe3859a17b771492cc661bde2e89bf5eab24c0c8522654025f8237b5cff0f988655c61d1074d53e529e83aa6077ce77654442ceefec1cc66f03dc43606db
║  b7a9aed98531d8e00a12d8e11e401bbc12e34ab7ddc8ada90cf06a838b67e228690a8b206837bbe44afb651e91f8831e8f524e85557391a5cb464e0245eea6be
║  65a4bb358938ab85ae6bf6dd582ef519c0901935cede8cd77311d721dfe2b64e52fc2770b303877a0172f3be36e736044f154246dfdb21078cec3258d6494a04
║  a4f6ce5819f9fa0a70e9e555b0dadcdc5238c924590cd4c6dcf2a92027c4e89a6807032f114dce4c8413b9c3b4623a05477cf358cfff13b7ecf37e0fd2c1a00c
║  90667e422d268f13338f4760190739f06f30f9131c057fd81a59cc524872e4f10c11f10eff7c980089ff6e431557de4aca61fb8e7fce8b31dff1d67cddb08b81
║  4d5204ba449537e19e23dbc7990f326cf2f1a14c96c4ed669a122f78702266d13f56072ef51a84ef0698034d756554bca6b05ca55be18facfe4419e09de92a5c
║  d66342b2049fdeec5de31229321b675d9bb672471df02b7e370988934a80a791d6df4db17a5759eabf96815f8bd9020ea70f88ce0853b152f66a9f2b122b1d63
║  3b20a0faaf2e8eb1d2b63b3544239f42e47c7c79b961563f3e85b77e4a3b60c4e5a59deb989999c9bf85e022053cdf60dc68dd728dbb6024943d74b1f50b1d70
║  e2b365184f8d81aeb64b7a6164abf588194aab6014864892d12a1b255a55deb437524f6e8c7091d8f2aac1a5452ab37f62f93bbfdd05f01e9f2eb7061afd3974
║  b84ccf7e23214e0ff8dbd94dafd644fa8e83d39d275ad646fd5c7800671e59f371a546113a3478c0eadec67612376ebd07a43666ef4ced2592c572b22e8b2bc8
║  69026416e8bdc9fd018c630c26b1264fc981842614ef67f7d74ac4ae50245184c5d1df052b85f3e29b5ceef3c95d307236b247ebca278fe478097da773272380
║  d711051d6f20ed5c3686f651f8abb17f5de6176994301ee55e51a83499f337d3042f3ad8023e63ce135dc23b9c3ee8b1b35d007a0e6597359a939c427e7bf4b2
║  60ab6d2d60a571877d352e2e12654ee1e88d259481680fe48024175d47baf81b1403ffa0d3b10474a5e939b5e984dd442655fe3deee79eb5ab327bb7ea1822dc
║  69a44190582b457b7fd3dbfb1e6f74339d8e11dbdd1db4ac7f32b6e3f7ce393eddc3abd59858a2b043160ba48c713e50839ee7cd4b90d3fc0322b319767091b4
║  af78b4b66addd1007a8c3eb87687074a4cdfecc6a639747fbebe6cd84ffbd669ba05b4478169a2f8676765b45affb8c5425f73a4056ab0cda95936716df17dd9
║  07c0faa10d803359e4decf40d816fcfeb741c7872c75336bd7ef760fcfeac173b3cf9195fabb4fcaf0268a85cc5fe84b44dab619bd5f901566a6ec6c0a6ce8ac
║  e8c392d51fa5cf3148e1afb17dbe50077d26c6aa113d50026d93ce3962ed0dc88a1fb25406921b7128a024bf11b15df686339ddf7a5f4c0c6dea7be716f23d9e
║  2d7bc747555c8159141ea3e6f0a16e1118f92a41ba19fa9e2fe13f7e04a9b88f6a0f6a8e78fbcbdd52ebd28a1d578fd4dabbd95fdb76fb342307d8f859c97223
║  4f0d3ecce9895c10e58976f77930f2bebb72dd65b6a742efed15f7899d97c53cc91696ee0f060ccd25fff819fca381b93886f910d76155a78beaba04b5ebd9c2
║  3d1b4e7fb6708536fe3651bb5cb2a7dcbd6009391f033fd726b46823fae27e016dcea20da14a954d4163f635a5e70dfeea2d02962aa07bf478f371bc2b7744c7
║  3466f15b9972e74a7122122958cece320dadc463accc6054e466bb891b5dcea97a53ba7fbfcceae617c6bdc6e12a0ff6d63a85f7c19d67acdfc023a371691751
║  792cccfa68d6b7fb2eded6925907136e8ee7c7cf9ba0a72b664f2c0981d64017bbcfcde918a4f004c2312ba3337d16f5a76827b2911e9f7ec1507431ef8ac6c5
║  992d704449f2d85753ac5fd1d62acfa73fa8a2b1d46a269d15d1f01634e0c4bf664bad43ec74740bb307ce18ac29c54f2b13ad81dacc9c0ef8918206e8ebd47c
║  2912a55dde0c38025ca22f372a226250055112fa584a8e46b09a80f80dbb87bda7570ae9845c4248403e242400905e2280437166154b015da446fa71015ef1cc
║  2684c6c96d604b737c916b0a5680ab80808310ffecf29dfce0aa6d95958cf5f313b0d0f03454f975964c92edd9df8bd1fc8243832d4602cbc657fdba8672786f
║  676d6796dad1515c48626152ec2ad51594c85337edb2d8fe3840d61a6f4e7cdc081bd92492b344a1a001c428a17aea68e4b9dc5bdc56c4ee3d244acdd37234ec
║  5c239e905ba7a98dda2872a3d588fa318d522ed2deee675cc07fdaa608f137d0cb2f92b425c685fd735949b7a2b7ea11279b06b20cb72c6adb53b8e632d53411
║  430360cc856901bd0b1f2fbd2348590aec977b0024a080c4c7128f77626b47df105692fa6dafc5d2a2a2280e65cdce2851eeb992103fa09a79dfdd57511df1b6
║  2d94454fa32a665eaaff467fd61bde4d7cd20957f89eb4e8ed039b3447e88d06a38fd209a6a08a9e3626d2b778a4d55384ea4c7c5ece7c30e83d83a1f94a54e6
║  a900a77c85dd5490bb9ba99688b0367fe9eef187350fe71a6c5b45aa606e56b7918d00f7764e80e186ad8cffad3c995a03bedbe9a71a7164df1e126b0a8f7ce1
║  9d41d8ed20ff1f243ee70c4bf8a706f8da69326d2a3c13329fe83151f6f98f928631de4fe54cbab107009e818daa71038a9bffec308c544475af16fd94180af8
║  4778a754e1902cb88e993d2e0b73039f2b0c5fe6156cbda951d7e41c1c10f4df5a99f577dd0401b21772ca320aa023e23e61464f35ad2ffbb6ff2dc5fac8d885
║  d1f4d57a880caad2ca292f2c5e6c9e6039c0e67ce7198ee305d2a7f67b4da1bcbd32c471d0957d412dd0bf86461e1c0202c566f58f743f636468439154ed83a9
║  aa705a5e6cb01cf0b42fd2f2e800b386006aa4d7e4c30acae8dd271e3f608c57a8c15153285e25f97a9bebfac53f1b47a882eac3e7f6eb3023c8576374c6c019
║  003a3638e8cca993cbc913389acf03448c2ab4a7e274951f380dfe43618928f86ad9bac021a866c8963795ee38d3b26039f2c1026a64316f3f1bacd839a5f2e8
║  df7f82b4f6e78a93f00727e60aca449f627fbdecd289e3fffa41d4dcf6670108fb4d121292324e90c5b5fa8821f70a6f1b66e3295858c1f03d6abcd8f8df3c7c
║  a10a3844852f06a1d6c2753d559485dca484037d0d150f1b3f86bb36458ce44167f1172e86fd7e6e98f05354ccbc1b7e3f01162dfb025f9f32a97fc44055d38a
║  a483052959b72d5608865b4d98f663cdee0fc8f4b97d91597781c35c91b8da06e6b4536fdb49bf431c5938f0ed951675534f2e7a732b5d9fa6d554ac75404bb6
║  6263b5120d57531f15100ba507997b701aefaf964021ca38d956c33c230b90f699f71a2d2f678294b7add0bf2e256faf3dda680acd2f8d8e98e2ea51ba8f73bd
║  08d6e9b35454424554619aabb9dd783744483adfa40b3e18e5872122fb5a1155b53a91165a6bef6804422dd172227a0828ae272ffe86cef5634e4594700c7579
║  55fac0c1cdcfee7780a9abb6f86250df3bb1471615c985fcc1618f1758ccaecf6612a10bbd3a1a18aa279adcc4be67f0eaafca5814c1a4cd4a973d02c395a128
║  f9ec7924dbec92677f443024f19275deb4b90363aad32f0c70336deca992c61f432aa9ea547d4f4b3b2b4ca333c779b46ed154cc269e22f9f08addfcb686d1e2
║  11b93caaee9f28a1c54b2ca2ece99b3a8c306457f9d4ea6529b314bebc74be188b603825a1e5b911a6bd43d0b68ae130209a790e9e66b133bab982fae0eeb7f4
║  373a7f91feeb0286f37de4903ec5f4d05c107ff5a84f235ae6c80293275adf224920e2f7b82e91d56fbc21201b053db87a830a41c10fb74ec7091026a804e3f0
║  1b210ed74bb5588a3d6a6101fc12877b9c2abc9fa1da03a979382bf2b48e518b212fe6284bc3925f80fbf60493f7bd58a84ea233fe55916d9bfaa3fd2554486a
║  96cf7634df4129de166b7eff24fbd28f10b25b9e76174d33a58e839ca102cbb7e168ab405bc2a839e85b77b97be0e68cf79e9c6ea486ceafabd4784ad2174eeb
║  1f444b82c0e623262d4a5468698c9ff20c3143a5eb9cd1d91a252e7c7da6bbc4d3d6da050e273e565f83bcc9cbd71a2780a7badb06080c104d5c788800000000
║  000000000000000000000006101518232e343c
╚═══ 1 ═══╝
*)
