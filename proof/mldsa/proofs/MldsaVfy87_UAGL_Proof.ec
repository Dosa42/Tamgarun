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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  082836aa2b83e65f5a97ca0bd14fe62ab85478ac63302452d18aab9f6caeeefe29986b37bf472c4049b4f359e364325c2108c7f5ee2f5f8c70bc996cafd2c50e
║
║  045a3b40dee1d9cf6ca077535d2427ca9151a54c65386bafc6f550433a889605d2948ca56704ef23e77502e2e9a54e2cf96b8843af151bcfd318e95c549078cc
║  bfa83bec86c11dd5cceed64b5475af7292f7ce7dd293c96e1a0cf48f1080eaa52e4f0045cd3d69c9f9fbb3cb67bf9ba90a84819c83dd354102ddc63a07739eff
║  8bd437baf506d2b67a40a53501e8e42e245e54b72c6193c1c3ac2e35f11d86719dd8e041fe8f94323d2d331cfdc438184549ec8ad084afb83f419a9431a5ec5e
║  41b0cdcc631991834096e72c7c87d7ce32e44d8c81296f4bf98229d98c44a878f148c9e68a1433d75bd39a02acac1f0a2295a4f2394dad076e74851cc595db1b
║  811f79161424a548b281db1604ecf1dd3bb7993b2ef1f649a1f706634b7219786c3a75661ef69e5c3c9471066ceeacf592aac1984733be2c3c71b9c536dffb76
║  0207a8e5a44eefe0f96c3a0150489a8baf550a325a006ec338928eec774bdb5daff4d99a9b666dd6d8f46e8906517bda0f0c71eb59eb0fcc48629caa4bd71f45
║  a2aeb64c435214d89c0904fff22890b5f4a2e3b95724733d8611bdc3d04c316eeb6525325bd93fda5446ecfc9804495c18ff2468338d9e7ac594cc7ce8be7363
║  05e0faaf3faa9ffc93d6e9d06bf3224c3acebaa5432d18cab3a31fc11623010edfddc6e37c3e93dd9a1449875d10bf359e17c035e91cecdbe87b978d83a9d2ef
║  930fde77e8745ea5a7fa7ebf7a073431c6e7418c435b623169f0b35ad970c2b8740081b1f14d5a1d9d5ea00f1fdd0c00c27251b5063277c552af321a39f8faeb
║  b7d4c96182bee820c6ac1448c0e3213ecb0ada2e0662e857fc404b07250280a19051e7d9be82b9d52a8772de1279179e1d1d4f9b737299501427df19c2ee0525
║  f096e7b5cea9a4a29aaf4deb9cc91fad18780e1baa9b0358e2d4570a85ba00eae14fa90e582d4886e9a24711101c05f1c17d77863b6bfe10969a16a81832b9cd
║  47bb30cc1d1d1b46853b8fc630b4094b8f92c20b6207684e898da0e8fda832b01d4b4ae67a0ba5b748e5ac426a4a7bdae07e036ea7005978def486af6e2bcb0f
║  1cb11b9eac533dcca9231f618b33429fcbab985fc12ad37d6322c5f4fdcf6bffb4e3fe2f121136806e7ec103f74a55dfd07b75a87768d33b21bff10f8b36f744
║  e5df8300018a0ffb9ef67af55132e2c3d9cc5f67544c61c7d2862581cf3c62754d1e274c79589e2a9a2081df0288452ffd5055395b63cf185b289ef2601e99f5
║  9de27edee902ae92e545eb59b4bf16dd6be55ee942bfb20676a5c3641d94784513f9efba10414903426f7f7b602d0d15c18804aade0296680d0951c0b08f004f
║  77acc02b905417e52cb6f2dd5746977f454cdf33c049c2db6160e6dd5b103ab929e8ed957bd81a6346674d93b6db8a2980fa939b5ef1a76c70c168a58c6c9820
║  30c992ab47fa02f805f5d681314b14ab672d1c0a653f390c5804f7cdc3ef1908d78d8331af8ad984278bb416b7812c254c6840943e1d0f62fdd3377012b71722
║  8766b4fc2d422c084c46a4fc4e6ebc1ef1472dcca8135c3eb87c50831af07ff3d97f34210acd5c761efe7196c5cc84cf953d4ee973c4fe52c472338a7dfa76ac
║  aa69df2e902c5ca110c10fa010690ee101d5192d2a2dd6a60e49c475980ca000efc5e0bea84bf3797e82983e3ca21178f19bded468cda5382d1253881e07fdb2
║  647aba28fbafb1073ab94a4371c3b36eabf12dbe1dfae2de89f16b80d8053298999c8d0ec0f22af84e5b870b94c9b985c02d454faef854e3acccb0b618350263
║  91993c4d6962c78c72c760ae451a8776154ff00fc123aa028dcc90b06ed0a924612dec85d54e0650c7b6cd24b9be91c1426cbb85c2d6c067636076b52abb186e
║  4cb3f93829c0a2b6c2c24a2fba0bf00cdfc0077f54a90ef8e8fdd473d8a18037b889a03976b8bc6aa2d96b9782b00df59c52c3d275c4558cecbbbf138db6b87e
║  48d7d2c2ac439591f1d3f7bec71bd7a422c49b0c64fc855e5b51a95be46feceeadb274da5118b6cbb5d43d336f77378585b69b6c2e96f194f1d198eb8c11d214
║  fb193bdcc7c205337d65004cf97d973cad51e70d392377b39fbbc11b6d6e64899dad940617f9bd056912708871e6dbce1f358074146c881ee84d3ad7ad9313be
║  9e248f6c8e6021fac4a1601efbd713080a1f300e9d7dedf603c46647436fbde59e01f082fbdb6b7dea0f15b61dd4e14f877f59584cc05a614c46bb8765c5dae8
║  2cc4140aec4b8ddfca2e2fcc38031dfe28374c272ed3a8c29e3fb14b1d32c6c5601094dbae7168f6b5968f58f088f07e684c4b1873731637efdf50152ad35f60
║  e97fef0fab218eeeaad59a7f91d8e5778ca8444359cf802db376ce95ab7f77a2aa3335bd5c6ac4cad7808e9dc261730ef3938ae0c8f55227ed5d178f4582f2a7
║  b0a8dae53d9be59b274c58508d2920dcc4b51c6f16dc1a27035c44188fb44f8a2ecb3d728b9a1e954424dfdef37f7cd05d2700c1483b1f2ffc1f990dac6a7796
║  35f61a71aef09be6a50a78cb40141599387e0999e0ae1326158c199a7393aae2eaef72f9bec1ab4617321bfc09d8dda125233c0be7f31404d771f2a744afc666
║  f0940a7d03702f210f8452affbdacd868c4bc71da4fcbbafcd894db1436b84d7b91b1d4dc6f6774fbafcbd42d9ef306c1d8a4271ff9a736a866be701d33cb5fc
║  5ab899eaf2459659f15c680e4a6a6469ea7fddc1ba3c691332940fcead1b35bc7c66051f806d520b493b972146c0890d587aa6873056a6f175c6de9c0cba72a7
║  eb43eeb18403d155ad77f408dc3ebff5ef2f0210d46eb691fd1bfc70d905a979354b2ac44dc861a2284d448ab25c63365c834e24fcd2a906dc5cccc0ddb492ba
║  d5c8886475b671595a6e723a20dd57b47600d9c7b025eb293faff974cb1a86b2a670727564e105188d42c7542b9a2d82705e92b85de18f6fd93ca79df470575e
║  9b9ee9d7deb57db5b4821eded5a9bb9c203cc2de653b70306fa32f799e8ecb5228be5da4c6169f0e535e91734cfeacb4996ab02a596e7322c7ce8c938c4b1370
║  db621593c4bc76b2b8d4441c2e5885d449f5455c1fb631ec1590f52823f0018ec33b98d51ac3fc327b1c15a3200c780fde84acc9f67388c528709549d8c4f955
║  9eb34b4f1c749818b9965dcb6736b8c127a21c749b3ec1aa3816759c983a288a885906a9bf3cb756bd6a91c9b160192249c4b395e1a2928fc57ba4b3fa8996cf
║  03dd87977842b3cfc6677fe00b1a236503c2efddf45e90ce8380841c7e77f8f92f751991745b9e63badcae0ded74ee61447d293aa0a53cc913805c6ee8e783eb
║  1c925405195e21abc8ed751028bdca3ad37409e9c6ae96ff824653dfc06211c1a670c3a710e0cbbecaa5f8cecde3d9b52a892e4f67671e55cc3b9fdc054bc935
║  ce4cc7566469eaadbbe4aa3dfbe5d2a8fef12c7ddaa9ec8cd70dcc6539dfa6bf44e6f27abab3f533b7eb4fd52315ceb982d1ee0b23f1d48ddd83c2b7c041ad5e
║  21c68bae42b4e29313eddad20b280cc9754af8fa058ffef79186e83703d303cff7d928c46433ae67b79e274c1f888bf1e01d5d1ca4278f8c46a34ee46a1a07ba
║  ae83ceae83bf95a563ddd2ef47a7415171206d5aac982edc000390140f1350770c29c611cf2a007e915a6c1bc04032eb5838305f618fc8a98a80ba59f729e570
║  5392e2f989ef5563c6f0d5d53ec1b49042f8d0db68c8ae78ad512c2b3d306a1ddd0e59f84d9de2a7818463dd82a47b3dd0c6098ed62d076d1502bf19571aa07c
║  31f80cf447a88034d5012cb1ec817ac39bfb7366a1cd825f81706b01a1e1eb00bb6c76a6300d47089e75410dcd5ccab8ff7f7f237207d92c2e66bbf5d1cf622a
║  04a45359bd019c2425f908e129189265e8425012d93847bbfc5106138846892ddebca9e041228c7f827e3be1c6034c3383b6047959fb98e332b2dd7e383d12a6
║  c330147266924c11ff58df363059d4f3837151c314d411856de9098828a4b2466cf807792576b917b1bb63308e78ae45aad2a21bc029bd7a2dd37e94be43cbde
║  4984e0f503db1d3dad31b8803bf541f6bdc218f8d1d118d0c2cc600013170e9ae85ec7afe4879cacef30ef501113a29dd8527a91a4b4188e45b808d9dfa4871c
║  0b5f9b60641a2d548609ccf05e89e8e382a082f1e44ae71e44e49ae00cdc4303bc262248859a31202faf43c4ed8e23b877f43008dd40e5fbdc4ecc4e22c4b67f
║  c18648c14d9dfc141d641014e20160e77f421f94c38f17f60e6d8e39a1e1a461436e8b5fd8118538a4fde7fd22d6895b5d639ee77bce8de1b3b916b514b54157
║  aef68b6dd70dbd20dbf66cd8b71c5dc35302074212d3746a600a7b1c378f2f7c198a5436b61ba13c96f1f4983da4e0689931854fa98a6c221f92933f7be3fba3
║  82771e1c09659cc3eb1811e0397cc0c257ab313e84de5fec93e1a0864ecfe7c74c96f99d218de560d4f11c0078d26d13dfb558e9e1f66a4725015c15ae2d4481
║  44ce61752b93157f72c0c7cb82b380c7091580eb65597cd17ba9a2831dc2596001e47f010f90c6bc167286faf38aade2071feed5bc5de0ef46bc725751a03555
║  a71ddc3722e77e4ac95fb8c48ccca6377db406db9e932a00ef0b51eb68a291f0c57d3a9ff3e9bafe3717137b0d46b35ea700bc47e891f3bb9927876e0a73608f
║  c3db5610fc21e188f66d0fbcb2cc668c21fd1b536f7da72187999396c1e5fa5996617582319df300098bae7290fb2c6a3ed5ee5d20ba7c692d7daacadf7bf97f
║  a549fb0a611fba64ec8ebf41ebe8267c54191ae4b04688d2e8711f4b0b0abef60f963703ce51ae894ea478ea5345b86b1c9751713c133ce7436dbfcb3a5bd15d
║  246e908d558044d11d96ac205afabeff79f347da01ad687645b6b6a41f1166aeb843b75736c53f74cd05e4e9c1ee30f9b565ac6759eda0471b6b69ebb80a54c3
║  ee64fbc115178c7e70bc2d89f9dd0508bf85a914e4fe703bb223145c5c64da1712ad4fce846100e15ab1f7a028ce8bda8d05979a504ea67b43ce8e31fc3a8179
║  79a61a142c762a5c8a720d383d607a8db8d34b33fe009de1e9824b77447a58bad712da86ff385e6eeb0607b68c17cfe04f560154911cbc8c211159d790b5ba36
║  9d81bb0fc0fb9ae84220f7b49532a2eb1418dde2a122282df6c014f09ae72acc06b64ffdd2fe485d045cb5811a5e47816c2dfaf812b4d584194c521b00bf7b7c
║  5f972dd661992a3844136d26831ab57eeefc2ef1257f7849322594ed0f3526a8df94011d3f86256569de273487f26838a281aef9f338c3ab6ab8a7730bf9ee47
║  9a7f2305fa4a76f8f5d308eda9829f5711cdeb54e88f6585e79b3aca5f2b0d3c6023e79248e6975db277ba7fe2e69bdf8a50699112930b10db1a62f388b047af
║  3beefd863a74a328538cac3ed3d84e4477194db6ab5f539c0e884771ec8670a23349d5bfd25361dbf9e10b79a222da03e96aede593784afa2f3b468272af59c2
║  c21119a822ef7962ba0b5ad8b42f6f29577deb5760e76c6b108bf88f1a9db32605d025bc951638c7ade6341ea797f55973fa8f894ff08f0613cfdac2e4b29c05
║  b7dbd075ae8de76a5eeceb1fe0fed1c4ad04283cd229bd6d7509dde7be0cc5c25de1a0d8c373efa6edd8485e99868d975128aab9d970296e20ec189f6461d277
║  d32fc8a79f827d64c639480b470f05b98cdab1ada494328618ff89875da22e6ffbce0db7421c90b997f04f4843ad0fda242c10bb0a1586b24c97f0c72c537888
║  763770fafb57936f9bdd7728074e7b93256d6cbdf8c526f7079422403755b2b8fb3420514e4c233524cc282550677f68e34af608b7faed66c4262bfaee17366b
║  298d94ac248fef01cdf75d3f8a54741d461e8293b2ff6a8a776250b6733451531e8963d2d60fd111bb0b5fe91f0f7e57c2e4c14669138e5bd5059300c6305a57
║  e0912c32569d70a59b2756bf0bc408d8b6f307c671c187cac1a6b459d5db9e9438e5cd4fddb432d5188027ff8b7959c763b0cc12d6597f9bba81e0963b5320de
║  6c584797f7750538fbba273234a6393c4a7873abcfb191a6c9b00b31d1998e219b620d8c3854268c99e52bdaf4f60ca7314ffd838521f3b0cc0e512c0c0357dc
║  8e5d421e2cce5114c56f035dfb67414896a1b59c3506b4cfb115d837b7a95a690d246ec6753e33775ce4f9d926022944644b99d69b8e224b64aaed46cf461959
║  95055ac7bdb5c7e470cd80dbfd3ca285872c989a8510035b4a0baeefbd101cb4ce31a5f82003b9e06deb4369357c45bec7b2a3596b0badf3c89d48aad1ba8a2b
║  b77fda799c6f942439b609c0980c9cfaf00c5698b3fbff32315f22e4a99e558071c93d9c35c9d2cf69499d7b8ef4c3f099af1d217098f277ed4b347f0464b1c4
║  051f373e4b58192b4794a1abda34c12931646d8ea1accdde121a242d52585980d3f2f6114764861f59ea04080a0d275f77c6ed00000000000000000000000000
║  0000000000000000000000060d0f1823272a33
╚═══ 1 ═══╝
*)
