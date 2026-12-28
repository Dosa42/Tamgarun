(*
UAGL ─ MldsaVfy65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The verification function of ML-DSA-65.

   vf_65                        the function, step by step
   mldsa65_verify_mu            the return value is vrc_65
   mldsa65_verify_mu_len        the return value for any other length
   mldsa65_verify_mu_eq         0 is returned exactly when the specification accepts *)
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
require import MldsaVfyMem_UAGL_Proof Mldsa65Vf_UAGL.
from CryptoSpecs require import Keccak1600_Spec.

(* the arrays, the global objects and 1472 bytes of stack: the arrays may
   overlap each other, not the global objects and not the stack               *)
op vggeo_65 (sig pk mu s : int) = 1472 <= s /\ vgeo_65 bV_65 sig pk mu (s - 112).

equiv vf_65 (_sig _pk _mu _sp : W64.t) (k : MLDSA65.BytesPK.t) (s : MLDSA65.BytesSig.t) (u : MLDSA65.Bytes64.t) (m0 : global_mem_t) :
  UMldsa65Vf.f_mldsa65_verify_mu ~ Skip.f :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 3309 /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ UStack.v_sp{1} = _sp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    vggeo_65 (to_uint _sig) (to_uint _pk) (to_uint _mu) (to_uint _sp) /\
    bytes m0 (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes m0 (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u
    ==>
    res{1} = W64.of_int (vrc_65 k s u) /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint _sp - 1472, 1472)] /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (vggeo_65 (to_uint _sig) (to_uint _pk) (to_uint _mu) (to_uint _sp)) =>
    [hg0 | hn]; last by exfalso => &1 &2 /#.
have [hsp hg] := hg0; have [fp dfp] : exists fp, fp = u_sub _sp (W64.of_int 112) by exists (u_sub _sp (W64.of_int 112)).
have efp : to_uint fp = to_uint _sp - 112 by rewrite dfp sub_at /#.
move: hg; rewrite -efp => hg.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [e0 [e1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := vgeoP_65 _ _ _ _ _ hg.
have e_t1 := av_t1_65 g1.
have e_z := av_z_65 g1.
have e_h := av_h_65 g1.
have e_wp := av_wp_65 g1.
have e_c := av_c_65 g1.
have e_df := av_df_65 g1.
have e_ct := av_ct_65 g1.
have e_mu := av_mu_65 g1.
have e_w1 := av_w1_65 g1.
have e_mw := av_mw_65 g1.
have e_cp := av_cp_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bV_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 69360 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bV_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cv_A : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] bV_65 30720 by move=> y hy; rewrite /outs /= /#.
have cv_t1 : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 30720) 6144 by move=> y hy; rewrite /outs /= /#.
have cv_z : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 36864) 5120 by move=> y hy; rewrite /outs /= /#.
have cv_h : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 41984) 6144 by move=> y hy; rewrite /outs /= /#.
have cv_wp : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 48128) 6144 by move=> y hy; rewrite /outs /= /#.
have cv_c : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 54272) 1024 by move=> y hy; rewrite /outs /= /#.
have cv_df : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 55296) 6144 by move=> y hy; rewrite /outs /= /#.
have cv_ct : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 61440) 6144 by move=> y hy; rewrite /outs /= /#.
have cv_mu : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 67648) 64 by move=> y hy; rewrite /outs /= /#.
have cv_w1 : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 67712) 768 by move=> y hy; rewrite /outs /= /#.
have cv_mw : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 68480) 832 by move=> y hy; rewrite /outs /= /#.
have cv_cp : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (bV_65 + 69312) 48 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bV_65, 69360); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ v_siglen{1} = W64.of_int 3309 /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u).
+ by auto => &1 &2 [#] *; do ! split => //; smt().
seq 1 0 : (v_ret{1} = W64.of_int (vrc_65 k s u) /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)]); last first.
+ auto => &1 &2 [#] -> -> _ hs hL /=; rewrite hs dfp add_sub /= => y hy; apply hL; move: hy; rewrite /outs /= efp; smt().
rcondf{1} 1; first by move=> &2; skip => &1 [#] *; rewrite /u_eq /#.
seq 7 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u).
+ by auto => &1 &2 [#] *; do ! split => //.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
      to_uint v_i{1} <= 6 /\ vr Glob.mem{1} (bV_65 + 30720) (to_uint v_i{1}) (kv_65 (hT_65 k)) 0 1023) (6 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> -> hs hL h_pk h_sg h_um /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_pk.
      split; first by apply h_sg.
      split; first by apply h_um.
      by apply vr0.
    move=> mem safe i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_pk g_sg g_um hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_pk.
    split; first by apply g_sg.
    split; first by apply g_um.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (ut1_w_65 (bV_65 + 30720 + 1024 * to_uint i0) (to_uint _pk + (32 + 320 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> -> -> -> hs hL h_pk h_sg h_um hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix v_i{hr} 32 320 _ _ _; 1..3: smt().
  have hx := lea_ix _pk v_i{hr} 32 320 1952 _ _ _ _ _; 1..5: smt().
  have ha := hv a_mldsa65__vfy_t1 v_i{hr} 30720 6 e_t1 _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_t1); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_um); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (pt1_65 Glob.mem{hr} (to_uint _pk) k (to_uint v_i{hr}) h_pk) 1:/#].
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
      to_uint v_i{1} <= 5 /\ vr Glob.mem{1} (bV_65 + 36864) (to_uint v_i{1}) (lv_65 (hz_65 s)) (-524287) 524288) (5 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> -> hs hL h_pk h_sg h_um h_t1 /=; rewrite hs /=.
    split.
    + split; first by apply hL.
      split; first by apply h_pk.
      split; first by apply h_sg.
      split; first by apply h_um.
      split; first by apply h_t1.
      by apply vr0.
    move=> mem safe i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_pk g_sg g_um g_t1 hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_pk.
    split; first by apply g_sg.
    split; first by apply g_um.
    split; first by apply g_t1.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (uz_w_65 (bV_65 + 36864 + 1024 * to_uint i0) (to_uint _sig + (48 + 640 * to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> -> -> -> hs hL h_pk h_sg h_um h_t1 hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix v_i{hr} 48 640 _ _ _; 1..3: smt().
  have hx := lea_ix _sig v_i{hr} 48 640 3309 _ _ _ _ _; 1..5: smt().
  have ha := hv a_mldsa65__vfy_z v_i{hr} 36864 5 e_z _ _ _ _; 1..4: smt().
  rewrite ?ix2 ix1 hx ha /disjN hs /=; split; first by smt().
  move=> _ mem safe [#] hr1 hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_z); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_um); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t1); smt().
  split; first by smt().
  apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr (fr2F _ _ _ _ hf)); [smt() | by move: hr1;
      rewrite (sz_65 Glob.mem{hr} (to_uint _sig) s (to_uint v_i{hr}) h_sg) 1:/#].
have lh : to_uint (u_lea8 _sig (W64.of_int 3248)) = to_uint _sig + 3248 by rewrite lea8_at //= /#.
seq 2 0 : (u_nez (u_ldrsw v_h_ok{1}) = (hh_65 s = None) /\ v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\
    v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360);
    (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    (hh_65 s <> None => vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (uh_w_65 (bV_65 + 41984) (to_uint _sig + 3248) m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_pk h_sg h_um h_t1 h_z /=.
  rewrite lh e_h hs /disjN (sh_65 m1 (to_uint _sig) s h_sg) /=; split; first by smt().
  move=> _ rr mem safe [#] r1 r2 hf -> /=.
  split.
  + case: (hh_65 s = None) => hn; first by rewrite (r1 hn) nez_m1.
    by have [-> _] := r2 hn; have := nez_b false; rewrite /b2i.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_h); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_um); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z); smt().
  by move=> hn; have [_ hx] := r2 hn; apply hx.
if{1}.
+ auto => &1 &2 [#] h1 _ _ _ -> -> hs hL h_pk h_sg h_um h_t1 h_z _ h2 /=; rewrite hs /vrc_65; move: h2;
    rewrite h1 => -> /=; apply hL.
case @[ambient] (hh_65 s <> None) => nn; last by exfalso => &1 &2 [#] -> *; smt().
conseq (: v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 ==> _); first by move=> &1 &2 [#] *;
        do ! split => //; smt().
seq 1 0 : (v_norm_flag{1} =
    W64.of_int (b2i (!MLDSA65.PolyLVec.infnorm_lt (hz_65 s) (Params65.gamma1 - Params65.Beta))) /\
    v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chl0_w_65 (bV_65 + 36864) 524092 (lv_65 (hz_65 s)) m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_pk h_sg h_um h_t1 h_z h_h /=.
  rewrite e_z hs ?h_z /=; split; first by smt().
  move=> _ rr safe [#] hr -> /=.
  by rewrite hr nz_e_65.
if{1}.
+ auto => &1 &2 [#] h1 _ _ _ -> -> hs hL h_pk h_sg h_um h_t1 h_z h_h h2 /=; rewrite hs /vrc_65 nn /=; move: h2;
    rewrite h1 nez_b => -> /=; apply hL.
case @[ambient] (MLDSA65.PolyLVec.infnorm_lt (hz_65 s) (Params65.gamma1 - Params65.Beta)) => nm;
  last by exfalso => &1 &2 [#] h1 _ _ _ _ _ _ _ _ _ _ _ _ _ h2; move: h2; rewrite h1 nez_b.
conseq (: v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 ==> _); first by move=> &1 &2 [#] *; do ! split => //.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1).
+ auto => &1 &2 [#] -> -> -> -> -> hs hL h_pk h_sg h_um h_t1 h_z h_h /=; rewrite hs !lea80 e_mu /=.
  have dj : disjN (bV_65 + 67648) 64 (to_uint _mu) 64 by rewrite /disjN; smt().
  have hf := cpy_fr Glob.mem{1} (bV_65 + 67648) (to_uint _mu) 64 _ dj; first by done.
  have hc := cpy_in Glob.mem{1} (bV_65 + 67648) (to_uint _mu) 64 _ dj; first by done.
  split; first by apply (frL_F _ Glob.mem{1} _ _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_mu); smt().
  split; first by apply (by_out Glob.mem{1} _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_pk); smt().
  split; first by apply (by_out Glob.mem{1} _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by rewrite hc h_um.
  split; first by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t1); smt().
  split; first by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z); smt().
  by apply (vr_out Glob.mem{1} _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vr Glob.mem{1} bV_65 30 (vAh_65 k) 0 8380416).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
      to_uint v_r{1} <= 6 /\ vr Glob.mem{1} bV_65 (to_uint v_r{1} * 5) (vAh_65 k) 0 8380416) (6 - to_uint v_r{1});
          last first.
  + auto => &1 &2 [#] -> -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h /=; rewrite hs /=.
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
    move=> hn [#] -> -> gL g_pk g_sg g_uu g_t1 g_z g_h hi hvr; have e : to_uint r = 6 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; while (v_sig = _sig /\ v_pk = _pk /\ v_mu = _mu /\ v_fp = fp /\ UStack.v_sp = fp /\
      UGhost.safe /\ frL m0 Glob.mem [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes Glob.mem (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
      to_uint v_r < 6 /\ 6 - to_uint v_r = z /\ to_uint v_i <= 5 /\
      vr Glob.mem bV_65 (to_uint v_r * 5 + to_uint v_i) (vAh_65 k) 0 8380416) (5 - to_uint v_i); last first.
  + auto => &hr [#] -> -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h hr hvr hlt hz /=.
    have h0 := W64.to_uint_cmp v_r{hr}; have hr' : to_uint v_r{hr} < 6 by move: hlt; rewrite ltc // /#.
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
    move=> hn [#] -> -> gL g_pk g_sg g_uu g_t1 g_z g_h hc hvc; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    rewrite er; move: hvc; rewrite e (_ : (to_uint v_r{hr} + 1) * 5 = to_uint v_r{hr} * 5 + 5) 1:/# => hvc.
    by do ! split => //; smt().
  move=> z2; wp; exists* Glob.mem, v_r, v_i; elim* => m1 r0 i0.
  call (unir_w_65 (bV_65 + 1024 * (to_uint r0 * 5 + to_uint i0)) (to_uint _pk) (to_uint r0) (to_uint i0) (pkD_65 k).`1 fp m1).
  auto => &hr [#] -> -> -> -> -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h hr hz hc hvr hlt hz2 /=.
  have h0 := W64.to_uint_cmp v_r{hr}; have h1 := W64.to_uint_cmp v_i{hr}.
  have hc' : to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have [i1 [i2 i3]] := idx_rc v_r{hr} v_i{hr} 5 _ _ _; 1..3: smt().
  have ha := hv a_mldsa65__vfy_A (u_add (u_mul v_r{hr} (W64.of_int 5)) v_i{hr}) 0 30 _ _ _ _ _; 1..5: smt().
  rewrite ?i3 nonce_rc 1,2:/# ha i1 lea80 //= hs (prho_65 _ _ _ h_pk) /disjN /=; split; first by smt().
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
  rewrite addzA; apply (vrS Glob.mem{hr} mem _ _ _ _ _ _ _ hvr hf) => //; [smt() | by move: hr1; rewrite /vAh_65 /hA_65].
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vr Glob.mem{1} bV_65 30 (vAh_65 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (hcp_65 s) (-1) 1).
+ exists* Glob.mem{1}; elim* => m1; call{1} (chl_w_65 (bV_65 + 54272) (to_uint _sig) (hc_65 s) fp m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_pk h_sg h_uu h_t1 h_z h_h h_A /=.
  rewrite !lea80 e_c /disjN (sc_65 _ _ _ h_sg) hs ?h_pk ?h_sg ?h_uu ?h_t1 ?h_z ?h_h ?h_A /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_c);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_t1); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_z); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_h); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ hf _ _ h_A); smt().
  by rewrite /hcp_65; apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (lv_65 (hz_65 s)) (-524287) 524288 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vr Glob.mem{1} bV_65 30 (vAh_65 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (ntt (hcp_65 s)) (-(1 + qB)) (1 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (ntt1_w_65 (bV_65 + 54272) (hcp_65 s) 1 m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_t1 h_z h_h h_A h_c0 /=.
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
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vr Glob.mem{1} bV_65 30 (vAh_65 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (ntt (hcp_65 s)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (fun j => ntt (lv_65 (hz_65 s) j)) (-(524288 + qB)) (524288 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttl_w_65 (bV_65 + 36864) (lv_65 (hz_65 s)) 524288 m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_t1 h_z h_h h_A h_ch /=.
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
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (ntt (hcp_65 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_65 + 55296) 6 (eD_65 k s) (5 * (q - 1))).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (kv_65 (hT_65 k)) 0 1023 /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vr Glob.mem{1} bV_65 30 (vAh_65 k) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (ntt (hcp_65 s)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bV_65 + 36864) 5 (fun j => ntt (lv_65 (hz_65 s) j)) (-(524288 + qB)) (524288 + qB) /\
      to_uint v_r{1} <= 6 /\ vm Glob.mem{1} (bV_65 + 55296) (to_uint v_r{1}) (eD_65 k s) (5 * (q - 1))) (6 - to_uint v_r{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> -> hs hL h_sg h_uu h_t1 h_h h_A h_ch h_zh /=; rewrite hs /=.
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
    move=> hn [#] -> -> gL g_sg g_uu g_t1 g_h g_A g_ch g_zh hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_sg.
    split; first by apply g_uu.
    split; first by apply g_t1.
    split; first by apply g_h.
    split; first by apply g_ch.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_r; elim* => m1 i0.
  call (accz_w_65 (bV_65 + 55296 + 1024 * to_uint i0) bV_65 (bV_65 + 36864) (to_uint i0) (hA_65 k) (hz_65 s) (524288 + qB) fp m1).
  auto => &hr [#] -> -> -> -> -> -> -> hs hL h_sg h_uu h_t1 h_h h_A h_ch h_zh hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_r{hr}; have hi' : to_uint v_r{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_r{hr} W64.one) = to_uint v_r{hr} + 1 by rewrite uaddc // /#.
  have [i1 [i2 i3]] := idx_rc v_r{hr} W64.zero 5 _ _ _; 1..3: smt().
  have ha := hv a_mldsa65__vfy_diff v_r{hr} 55296 6 e_df _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__vfy_A (u_mul v_r{hr} (W64.of_int 5)) 0 30 _ _ _ _ _; 1..5: smt().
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
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (ntt (hcp_65 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_65 + 55296) 6 (eD_65 k s) (5 * (q - 1)) /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (fun j => scale (incoeff 8192) (kv_65 (hT_65 k) j)) (-8380416) 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (shl_w_65 (bV_65 + 30720) (kv_65 (hT_65 k)) m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_t1 h_h h_ch h_dd /=.
  rewrite e_t1 hs ?h_sg ?h_uu ?h_t1 ?h_h ?h_ch ?h_dd /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_t1); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by apply (rp_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vm_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_dd); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (ntt (hcp_65 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_65 + 55296) 6 (eD_65 k s) (5 * (q - 1)) /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (fun j =>
        ntt (scale (incoeff 8192) (kv_65 (hT_65 k) j))) (-(8380416 + qB)) (8380416 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (nttk_w_65 (bV_65 + 30720) (fun j =>
    scale (incoeff 8192) (kv_65 (hT_65 k) j)) 8380416 m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_h h_ch h_dd h_ts /=.
  rewrite e_t1 hs ?h_sg ?h_uu ?h_h ?h_ch ?h_dd ?h_ts /=; split; first by do ! split; try apply h_ts; smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_t1); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by apply (rp_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_ch); smt().
  split; first by apply (vm_out m1 mem _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_dd); smt().
  by apply h.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vm Glob.mem{1} (bV_65 + 55296) 6 (eD_65 k s) (5 * (q - 1)) /\
    vm Glob.mem{1} (bV_65 + 61440) 6 (eT1_65 k s) (q - 1)).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    reps (coefs_at Glob.mem{1} (bV_65 + 54272)) (ntt (hcp_65 s)) (-(1 + qB)) (1 + qB) /\
    vm Glob.mem{1} (bV_65 + 55296) 6 (eD_65 k s) (5 * (q - 1)) /\
    vr Glob.mem{1} (bV_65 + 30720) 6 (fun j =>
        ntt (scale (incoeff 8192) (kv_65 (hT_65 k) j))) (-(8380416 + qB)) (8380416 + qB) /\
      to_uint v_i{1} <= 6 /\ vm Glob.mem{1} (bV_65 + 61440) (to_uint v_i{1}) (eT1_65 k s) (q - 1)) (6 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> -> hs hL h_sg h_uu h_h h_ch h_dd h_th /=; rewrite hs /=.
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
    move=> hn [#] -> gL g_sg g_uu g_h g_ch g_dd g_th hi hvr; have e : to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvr; rewrite e /= => hvr; split; first by apply gL.
    split; first by apply g_sg.
    split; first by apply g_uu.
    split; first by apply g_h.
    split; first by apply g_dd.
    by apply hvr.
  move=> _ z; wp; exists* Glob.mem, v_i; elim* => m1 i0.
  call (pw_w_65 (bV_65 + 61440 + 1024 * to_uint i0) (bV_65 + 54272) (bV_65 + 30720 + 1024 * to_uint i0) (ntt (hcp_65 s)) (ntt (scale (incoeff 8192) (kv_65 (hT_65 k) (to_uint i0)))) (1 + qB) (8380416 + qB) m1).
  auto => &hr [#] -> -> -> -> -> -> -> hs hL h_sg h_uu h_h h_ch h_dd h_th hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have ha := hv a_mldsa65__vfy_ct1 v_i{hr} 61440 6 e_ct _ _ _ _; 1..4: smt().
  have hb := hv a_mldsa65__vfy_t1 v_i{hr} 30720 6 e_t1 _ _ _ _; 1..4: smt().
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
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vm Glob.mem{1} (bV_65 + 55296) 6 (fun j => eD_65 k s j &+ (&-) (eT1_65 k s j)) (5 * (q - 1) + (q - 1))).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (subm_w_65 (bV_65 + 55296) (bV_65 + 61440) (5 * (q - 1)) (q - 1) (eD_65 k s) (eT1_65 k s) m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_h h_dd h_cm /=.
  rewrite e_df e_ct /disjN hs ?h_sg ?h_uu ?h_h ?h_dd ?h_cm /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vm Glob.mem{1} (bV_65 + 55296) 6 (fun j => eD_65 k s j &+ (&-) (eT1_65 k s j)) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (red_w_65 (bV_65 + 55296) 6 (5 * (q - 1) + (q - 1)) (fun j =>
    eD_65 k s j &+ (&-) (eT1_65 k s j)) m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_h h_dm /=.
  rewrite e_df hs ?h_sg ?h_uu ?h_h ?h_dm /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vr Glob.mem{1} (bV_65 + 55296) 6 (kv_65 (hw_65 k s)) (-4211197) 4211197).
+ exists* Glob.mem{1}; elim* => m1; call{1} (invk_w_65 (bV_65 + 55296) (fun j =>
    eD_65 k s j &+ (&-) (eT1_65 k s j)) 6283009 m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_h h_dr /=.
  rewrite e_df hs ?h_sg ?h_uu ?h_h ?h_dr /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply (vr_eq _ _ _ (fun j => invntt ((fun j0 => eD_65 k s j0 &+ (&-) (eT1_65 k s j0)) j)) _ _ _ _ h) =>
      // j hj /=; apply hw_e_65.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 41984) 6 (kv_65 (oget (hh_65 s))) 0 1 /\
    vr Glob.mem{1} (bV_65 + 55296) 6 (kv_65 (hw_65 k s)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (cadd_w_65 (bV_65 + 55296) 4211197 (kv_65 (hw_65 k s)) m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_h h_di /=.
  rewrite e_df hs ?h_sg ?h_uu ?h_h ?h_di /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_df); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  by apply h.
seq 1 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bV_65 + 48128) 6 (kv_65 (hw1_65 k s)) 0 15).
+ exists* Glob.mem{1}; elim* => m1;
    call{1} (ush_w_65 (bV_65 + 48128) (bV_65 + 55296) (bV_65 + 41984) (kv_65 (hw_65 k s)) (kv_65 (oget (hh_65 s))) fp m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_h h_dc /=.
  rewrite e_wp e_df e_h /disjN hs ?h_sg ?h_uu ?h_h ?h_dc /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_wp);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_uu); smt().
  by apply (vr_eq _ _ _ (fun j =>
      MLDSA65.poly_UseHint (kv_65 (oget (hh_65 s)) j) (kv_65 (hw_65 k s) j)) _ _ _ _ h) => // j hj /=; apply hw1_e_65.
seq 2 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 67648) 64 = MLDSA65.Bytes64.to_list u /\
    bytes Glob.mem{1} (bV_65 + 67712) 768 = MLDSA65.BytesW1.to_list (MLDSA65.w1Encode (hw1_65 k s))).
+ exists* Glob.mem{1}; elim* => m1; call{1} (pw1_w_65 (bV_65 + 67712) (bV_65 + 48128) (hw1_65 k s) m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_uu h_wv /=.
  rewrite !lea80 e_w1 e_wp /disjN hs ?h_sg ?h_uu ?h_wv /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cv_w1); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_uu); smt().
  by apply h.
have lw : to_uint (u_lea8 a_mldsa65__vfy_mu_w1 (W64.of_int 64)) = bV_65 + 68480 + 64 by rewrite lea8_at ?e_mw //= /#.
have dj1 : disjN (bV_65 + 68480) 832 (bV_65 + 67648) 64 by rewrite /disjN; right; smt().
have dj2 : disjN (bV_65 + 68480) 832 (bV_65 + 67712) 768 by rewrite /disjN; right; smt().
seq 6 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 68480) 832 = MLDSA65.Bytes64.to_list u ++
        MLDSA65.BytesW1.to_list (MLDSA65.w1Encode (hw1_65 k s))).
+ auto => &1 &2 [#] -> -> -> -> -> hs hL h_sg h_uu h_wb /=.
  rewrite hs !lea80 lw e_mw e_mu e_w1 /=.
  have := cat2 Glob.mem{1} (bV_65 + 68480) (bV_65 + 67648) (bV_65 + 67712) 64 768 _ _ dj1 dj2 => //=.
  move=> [e hf]; split; first by apply (frL_F _ _ _ _ _ _ hL hf cv_mw).
  split; first by apply (by_out Glob.mem{1} _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_sg); smt().
  by rewrite e h_uu h_wb.
seq 3 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 69312) 48 = MLDSA65.BytesCT.to_list (MLDSA65.H_ct u (MLDSA65.w1Encode (hw1_65 k s)))).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (shake256_ph (u_lea8 a_mldsa65__vfy_c_tilde_p W64.zero) (u_lea8 a_mldsa65__vfy_mu_w1 W64.zero) fp 48 832 m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL h_sg h_mw /=.
  rewrite hs !lea80 e_cp e_mw /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf -> -> /=.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cv_cp);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  split; first by apply (by_out m1 mem _ _ _ _ _ _ _ hf _ _ h_sg); smt().
  rewrite /MLDSA65.H_ct -h_mw MLDSA65.BytesCT.of_listK; last by apply h.
  by rewrite /bytes -h size_mkseq.
seq 3 0 : (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    (v_diff_byte{1} = W64.zero <=> hc_65 s = MLDSA65.H_ct u (MLDSA65.w1Encode (hw1_65 k s)))).
+ while{1} (v_sig{1} = _sig /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes Glob.mem{1} (bV_65 + 69312) 48 =
        MLDSA65.BytesCT.to_list (MLDSA65.H_ct u (MLDSA65.w1Encode (hw1_65 k s))) /\ to_uint v_i{1} <= 48 /\
        to_uint v_diff_byte{1} < 256 /\
      (v_diff_byte{1} = W64.zero <=> forall j, 0 <= j < to_uint v_i{1} =>
          bat Glob.mem{1} (to_uint _sig) j = bat Glob.mem{1} (bV_65 + 69312) j))
      (48 - to_uint v_i{1}); last first.
  + auto => &1 &2 [#] -> -> -> -> -> hs hL h_sg h_cp /=; rewrite hs /=.
    split; first by split; [apply hL | split; [apply h_sg | split; [apply h_cp | smt()]]].
    move=> safe d i; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> _ _ _ hi _ heq; have e : to_uint i = 48 by move: hn; rewrite ltc // /#.
    split => //; split; first by apply hL.
    rewrite heq e; have h_ct := sc_65 _ _ _ h_sg; split => [hh | hh].
    + by apply MLDSA65.BytesCT.to_list_inj; rewrite -h_ct -h_cp; apply eq_in_mkseq.
    move=> j hj; have := h_ct; rewrite hh -h_cp => he.
    by have := congr1 (fun l => nth W8.zero l j) _ _ he; rewrite /= !nth_mkseq.
  move=> _ z; auto => &hr [#] -> -> -> -> -> hs hL h_sg h_cp hi hd heq hlt hz /=.
  have h0 := W64.to_uint_cmp v_i{hr}; have hi' : to_uint v_i{hr} < 48 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite (addr8 _sig) 1:/# (addr8 a_mldsa65__vfy_c_tilde_p) 1:/# e_cp ei hs /=.
  have [h1 h2] := diff_step v_diff_byte{hr} (loadW8 Glob.mem{hr} (to_uint _sig + to_uint v_i{hr}))
    (loadW8 Glob.mem{hr} (bV_65 + 69312 + to_uint v_i{hr})) hd.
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
+ auto => &1 &2 [#] _ _ _ -> -> hs hL h1 h2 /=; rewrite hs /vrc_65 nn nm /=; move: h2; rewrite eq_z h1 => -> /=; apply hL.
auto => &1 &2 [#] _ _ _ -> -> hs hL h1 h2 /=; rewrite hs /vrc_65 nn nm /=; move: h2; rewrite eq_z h1 => -> /=; apply hL.
qed.

(* ------------------------------------------------------------------------- *)
(* the extracted program                                                      *)

(* the return value for a signature of 3309 bytes                             *)
phoare mldsa65_verify_mu (_sig _pk _mu _sp : W64.t) (k : MLDSA65.BytesPK.t) (s : MLDSA65.BytesSig.t) (u : MLDSA65.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa65Vf.f_mldsa65_verify_mu :
    v_sig = _sig /\ v_siglen = W64.of_int 3309 /\ v_pk = _pk /\ v_mu = _mu /\ UStack.v_sp = _sp /\
        Glob.mem = m0 /\ UGhost.safe /\
    vggeo_65 (to_uint _sig) (to_uint _pk) (to_uint _mu) (to_uint _sp) /\
    bytes m0 (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes m0 (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u
    ==>
    res = W64.of_int (vrc_65 k s u) /\ frL m0 Glob.mem [(bV_65, 69360); (to_uint _sp - 1472, 1472)] /\
        UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
bypr => &m hp; move: hp => /= [#] *.
have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
byequiv (: v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 3309 /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\
    UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} ==>
    res{1} = W64.of_int (vrc_65 k s u) /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint _sp - 1472, 1472)] /\
        UStack.v_sp{1} = _sp /\ UGhost.safe{1}) => //.
by conseq (vf_65 _sig _pk _mu _sp k s u m0) => // &1 &2 [#] *; do ! split => //.
qed.

(* any other length, for all pointers: the memory does not change             *)
phoare mldsa65_verify_mu_len (_n _sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa65Vf.f_mldsa65_verify_mu :
    v_siglen = _n /\ _n <> W64.of_int 3309 /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe
    ==> res = W64.of_int (-4) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; seq 2 : (v_siglen = _n /\ _n <> W64.of_int 3309 /\ v_fp = u_sub _sp (W64.of_int 112) /\ Glob.mem = m0 /\
    UGhost.safe) => //; 1: by auto.
+ rcondt 1; first by skip => &hr [#] -> hn _ _ _; rewrite /u_eq.
  by auto => &hr [#] _ _ -> -> -> /=; rewrite add_sub.
by hoare; auto.
qed.

lemma vrc0_65 k s u : (W64.of_int (vrc_65 k s u) = W64.zero) = (vrc_65 k s u = 0).
proof.
rewrite /vrc_65; case: (hh_65 s = None) => _ /=; first by rewrite W64.to_uint_eq W64.of_uintK.
case: (!MLDSA65.PolyLVec.infnorm_lt (hz_65 s) (Params65.gamma1 - Params65.Beta)) =>
    _ /=; first by rewrite W64.to_uint_eq W64.of_uintK.
by case: (hc_65 s = MLDSA65.H_ct u (MLDSA65.w1Encode (hw1_65 k s))) => _ //=; rewrite W64.to_uint_eq W64.of_uintK.
qed.

(* 0 is returned exactly when ML-DSA.Verify_internal accepts                  *)
equiv mldsa65_verify_mu_eq (_sig _pk _mu _sp : W64.t) (k : MLDSA65.BytesPK.t) (s : MLDSA65.BytesSig.t) (msg : W8.t list) (m0 : global_mem_t) :
  UMldsa65Vf.f_mldsa65_verify_mu ~ MLDSA65.MLDSA(MLDSA65.MLDSA_XOFA, MLDSA65.MLDSA_XOFS, MLDSA65.MLDSA_XOF_SIB, MLDSA65.SIB_RO).verify :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 3309 /\ v_pk{1} = _pk /\ v_mu{1} = _mu /\ UStack.v_sp{1} = _sp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    vggeo_65 (to_uint _sig) (to_uint _pk) (to_uint _mu) (to_uint _sp) /\ arg{2} = (k, s, msg) /\
    bytes m0 (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list k /\
    bytes m0 (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list (MLDSA65.H_mu (MLDSA65.H_tr k) msg)
    ==>
    (res{1} = W64.zero) = res{2} /\ frL m0 Glob.mem{1} [(bV_65, 69360); (to_uint _sp - 1472, 1472)] /\
        UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (verify_65 k s msg).
call{1} (mldsa65_verify_mu _sig _pk _mu _sp k s (MLDSA65.H_mu (MLDSA65.H_tr k) msg) m0).
auto => &1 &2 [#] -> -> -> -> -> -> -> hg -> -> -> h1 h2 h3 /=; rewrite hg h1 h2 h3 /=.
by move=> rr mem safe sp' [#] -> hf -> -> /= r2 ->; rewrite vrc0_65 /=; apply hf.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaVfy65_UAGL_Proof.ec ◇
║  kapsam ─ 56834 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  28e8d1e8a652b41ceca78d01d97fb5b8f09ebf3af3b17aeb06b3457511886de195953447e43bdb1ebca9ca2152f95f7e7fa12d457abeb49a243183f96f95b40c
║
║  c9e185d59a2741d4b8a6efdb6945f48f23367c2c0d442c52388e9b01ba08b80e6459008bf0948372729c7f04d6cdda4765e53698ddc8153ec9f1ccc4c601de56
║  e2bcc07ff5b6d3ac41ce8581c6c63f8ffb5e01c1ab59750bc1e9165674bdb70a70f4d7ec179739c4105e8f28f5b3451b230d796ff4278bf4db0636e4de346be8
║  b1f58bfb0a1eecb0a09e82145938c2ddeb3e6eb285ca43ad8d7df377808ede42632314ef3ac5f62b1b898efd7042277845725ef8b17e2113e4b3f393a1d1e5cb
║  0e73799ef85502aafe3818220f938ab413754b63d78028c46bc9c9f1d86e56332b87adf8cb453b6afd17b280051c3e9b5e1ebadfb847fa3d65e3963132d0fb5f
║  17a6f2ddaf08997098415debc75e5ba4a96100aea8de7052eb62278355a7b61df9857091a3fbba2f6021b83412ab0d3a4f5d9ee67ef048cd46f4132ca16c56f5
║  e6fa63a524323e341b65d4039e114b56c610e6994bfc7a03f386bcaae2064d902e874780a0934b5b8f2ed4c8d7f0f7ae591f4a0eba74e1fafdfa1226d7d76249
║  c67793caf95c180eb33edc83ae203e37c42c7a36a28bbe89dacf7f22cab66937f42587d0a9e0acb88479dfea64adbb18be14537c228528e0ca4f12cf9bc47018
║  9a2d892556cc7c08376e17dc00157d2bffd232048380509205791c947422827044426dac96610ea9b06f9adf6e96a9a1908c296ec89915da1374f619cf3c8a09
║  6f0c0f34d1cb669fe9a4db76e58cb9d8a3a52972020c4a3fa3f2bc8722ab3094aa26151705ef1cb9447982be693933a840dfe19e9bc92da8b23012e698f76a92
║  d881884403e4dd6991d13e318da7b6e6ab2873b3f1448d9619a09b30f8da06f5b11b4a0753ee4f76a79cdf8213a594513c67ac198eb359f721ac3a004f4cc6ec
║  4e321e7582b3c4688ae11606414c838e41a11545578b21b8bdd21a5c150ae8d8dcf60d5826aecf12a9bcdc51e042ba3b74eb9ad768a504440d8386f10390350e
║  35744dcb28b591f8fb2206fdf475bd5ecb0d1e34ba00646c8bcf4e445e8ca61d5443bcf4f18ca3d7785f6aae5949f137503d2eb30a71394c9b86b03a3d31fb9f
║  89b8b508c702bd73b2b7155576c9aaf980e2d04b91744ff63b96d408c1492622b4446a7ad05093241bbbef01c3a6bb4e7c55609d7060b96f9316e28129993ce1
║  60a8fa1f7c9a789c7ec03ae81176a0292321e86218c5d2aeffa1d48698a183654e564c39c7894cb7f4cfde65f2bb94760e0e275509cef07b91ec3e14b195420e
║  4dae334c1f0a5bbecbdfbd31448814b719c1d52519d822021dc691dc9e1ea57fbd01d140ab00acef1df59604f601ba928d792cf654b25a36e82d3cf8798422a5
║  c7872fede48dfe4a307a41bf09d393dd7038762146c64ac2d0d3385396f14904a50be7f80a25090b58ef6a8054cc5135144f1698c6a58cecc5fb3f8d10b84c30
║  ad8307e8bedd168802c4575bc3470c24df302f294640cf861fd653391ba9e412a7ce831052d8dfae3c4a89b17918082514d133fbdeec1d262d7f2019c248b202
║  7fdc58c061408b60b32c82f3621298b44b2543ca70c9acc50f05776f240047a6336e237f861634ebcc8c08e21f631b83e8346565094f2ad2d7c6663e15f78d05
║  2aa11475842c1a94405dc0e40075a515ed253ea1c4ceabbc5536220aa2c7d08718f8320acd50db50498040111011602dbd169285dc507d9f289e90997acef5f4
║  36c5339a41d8684af364f615e9ec74dda2c7bb87425609c8536a83258b15974cbfeb166df9c1c88abedc3541fcdd51a50266f4e2b02a997a2e4ddb3f980c163e
║  378e5a96abb4e37891da4c3ea6c9d2c1d7a1a31d0c4f22a637fd219b6c8f5769ba1554ffb8994cc31330b132edaad49da3ecb7c5176aa28047c2a75f48e90330
║  f04ea5ba0747c510bdfb287b0550926aa5ee08bcc3ea4ef1b4f7633405996f23b7d939a7a9a1f7a4a843c1c1d0136b8dd10e07f8d73cf4a1c006542174e6267f
║  3039059f23dc47e45a07440596081898703795d22ee3eb807ea31928d6cd0f48bd601a41a9a1d1ca6a169cee6db60f08ad7800e85c8cdc4d7a3f6cc472a846a4
║  cf7732259d4f3aa1e665f4335630c2a4ffbd22bd2143e251ac9277e34e1c258c30b6655dfa68a664d76cb5cafc64676f324b2eb1f5c47f2ca457e8c6fccf4d4e
║  2f56ce8cc973b4a6a14b3edf3f4e8071a8e69a7386695d983e3d937d9368fdedc8f278ff9895c00776eb9326480d29fc3007a6cf11f6b0b87f8f045ec3f00385
║  df176d8c37d3836922fc5c6dc2366a70cd214badd78a328cb07efc898626c7cf4775249b55a92fd282ad7ae179c1904bb69374b5b9bcf376baf7ab301e4f767f
║  31dfcac4ac87eb6a6cee116277205dc2d61aa667d64aee944c55056679febac6f1db519bd2a76f3e23986222f8d26f2b1839adc9c041694767f37999944aa9ad
║  b0bfc997d09bb68fc4b7bb1cee02b0de5c64487cfd70d0cbb6aa08f2743684b35683028b24285bdd62fed77baca9a1ce12d58cd47207265852cef7b9534b6c83
║  4512146fb9b851c00b6ccc90a40b95c596d189f90a3b239a894e06061b7925f8f1ab47971b81e9e5d42da302de6203ad90d7de20dc6c3fd86ebeeda5c88beb4e
║  75e8c278403dbc4d38d14c954a37228cc44a93de68b05427ec09a6e3c19404da9f6521bcc2cc52ecba02bf68e8bf506c3e3a2a2018d7135e86434228531028ac
║  c975e4b8b41bf616a12a54d1a6fe98d054a13250e863b6266f2e894648feff864b5e573b06d21557d447a6d219f6f4fa074e20e9bcda5bd26593696b22d4398b
║  6cc06fae616cbb5b0988f16abcb528afa45ce1955b52d885f6a1575baf32703df52a692a1d5c53295b509967d2cc88b8a5dec8db7ee99ba1785e189676f2ad62
║  e5ba634463ba69580f27dac4011f801894e5813b05ffa8a0f30cab2d8e3a30c49499e9c124f0a73938a4e9cb3761cfce5c79806837cdf583f3820ff19d69b782
║  9081a9b1087c3ddd6f08a353bf38ddbe3dd42fc27a0c854b94b1eed2a98e160c122a5b9ff5cb6d8c803daccbe56b00be23e7a47cafb232e5b74890405d5ad062
║  a98e4c44edb46f715e922e53ed4766a451f6e4444ccfdaa2a5a950056e83193dee48e715fca10ebc44e7c7dae82aa1e45086c9325b1bddcbbe7350334193af12
║  9f5dd689878bec2f3fce14626d31d57b597e459fe88ece820ae867158593535bcc87661ac83d310fde3573e68c7a23119c101a4cddde01b4e31b3a13845f2acd
║  ecabb42336d4be8f9177df23df2cdea0d3b6b0a5c9e546bc104144e173de6b7aa4ec254fb50ca40fd5e6b9b16ae6254f4531e2a274bb21eccfc22596d8e69fda
║  7b3f84f9393cdbd2d5a2d640fc7ecec01884f961d76f495e3bff33928b5296f4bf95b107eeb43191e0d0771fe894245913bb8aab22ada3bfbf267abc8ea268e4
║  c2fd031fda6662003fd79dc6ecfd4b257cc76654f7930355b9f89adc524e092ddf098f7de328ccfa2097cb4ee8a4f52d3b8b10dded43208030e5c552b527cd14
║  1f30bfd999bcceb3bc56e7badd4fbe1440519de38eacc6b4013dc3d24985c13615fcdfb850641c08d191e6445b52d1ac4309bc5f6e725dc7377c3e3af3eb72c3
║  5be35b641c60ebfddee6c826de904b55f1a8f2c6cef07cad715eb9b5d443c6bccaf4b3d2ef380c7eebb12c1da427c8ca4da7214d42fd1b6c55c830bd9aecc011
║  15021ba2d2ccb6f5d8a6c82efeff323d050110308da879c098a74561cc6be8e64bdd0b32168b1d752577814889567b01085e9332b58e62e78ab854238f497edc
║  82bd42aac16548761707e6825574eb187f3c24595e6399df2256be81bcde9174ae4f2dd669e6a94bc05fe313ab6a2257ac6d4538712ccc44d42b5a823aa6cf2e
║  6d740c14239e25ad2349bb17f615c08e228ce57bfd7577478677fbe32e3f0f7aaf3c9f3bb082f00f94c4a7f534ec17c2695c49b911a439eb6c1694eb6a119b30
║  108c4aeb78e44f804bf6dc3a86cd7baec68330b505414c1d8b3dcd817ccf985848f9ae8b0d447a3dd47df57a0247f84a7a02ac37d8e49442a45b89651e1ee243
║  77b4d19d7201cffaf91f62e38433780f7f883645196e80eb8bc79a6ccdf9d00cf371e4e73e87e8e2bb85456159ce45ccf0689340499501946031cea0a3129a0f
║  b1a016535310fc15735bda75c2d25d1c5dd5f8586bf97a060ed673393ed807acf1249ec4c01210ad89c8a860ae26997ceb34f5868681fe6bf0b16048bb2dde00
║  86798d0a79556c671ef3d934f18626065dbeff7072c587629ed80eaa7e32a7e8a0ab3124c372cd4d47d335910b960bb06c00fe5143b561e46501f55c6dcb8406
║  a05633188af744f333f1e44bdb6d5b529b0f185bc581f861a1be3a1c7a3b3d34de149ed3074a19bf07ebd8159bb88b748001cac253d1bfd941b6b16e7acfa35f
║  5f33fedfe0600051b99f618e25c980c7cdcd55d9f1229dc28febae8b6c550015dca1103e6b2e877dfc7e68baf6afe5a9a497c93d1156de3bac749c4d135bc130
║  c59acbcb6be379b48549bdd0c5fe5eb79fe336158e515053afccb494a182d20f4b82260722dc21fbcf52bd79ec69add2319e1037e3bb9f3fddaee9ab3a1c198a
║  f07bb2976f7a8e7be6e357f016c42ea1519dbbb205651d007f788dff1f429dbabf8fc5569bf07bc0116b5e7bc55bcb4555416c0078ed04cb3b2edc70596c2875
║  74dbc1d17fc871fe941d48210a0ec3bb72b26327c7285d0da023517badcb15089951086ce2efc20332b4090eabd448a2128646d290d4e7a6ce55f98f12fca5f7
║  d5cd46f737abf245e01337a9afad7d143befc2247923d9822fd741e8f551d3f014964fdec16d3be828f2fea42bcf757178419c2ad3db93881d3b028c8ff8e14a
║  6efe7938310fba0989940971301026573ad497e85aa54cd8a27011da6709ca68d519411f1ee0bfafac1def526b09d6cf41497e13c750d17deee875c269edbb01
║  eb166bcca2c6d2919b8d4af605048c693f7bcf969564f0adefdc1e43eea90b257fe93aca8867417df9aa0296e26f6fc6b769008cab0d84678da8c505f1ee6739
║  e37b51c4343b5aeb66b9f92fcdea98e25c452b849989d0a4913ae30f72036120429858957c3448ed1210f150a98cdcd9c39ea738f1254357b58630c1c7778dff
║  ef1518d743fb3a4428b0948190c7e51711fe49a31f1b00df8d83d153faf26e7c3db655eaaac5c1f884514af68aed79c2810c5821e9fc953320fe266a8d65bbcf
║  56d02c3baff3ead0098ccf652a0c68ffe0399c328cab508ba0d6736d5c42f9ba95877625ae11fd712428b861aee0de77cdb9268ffd264ae0e998adda658c1007
║  a567861b9587baebc22e9b614d708700aa32ea6daec906bdbb7bac8edc8b2e47b968f040de4f2172dd8e5df87f5958626722c034489e78cc103c43ed9289d9fe
║  65affec8c2b060922177e53527ed258b029149e73eb445ae09a897b1569b0390651906a6dec12287dc9af698975d60575339e6ffc25b74585d2b929fef6ed4db
║  8a4917a541052c602d0103e925151408bb5a92a0a56095aad9fe7d47b3393acb5cf584f24e9d82953e39063f03065344db8c41101926aba836cde93afe496850
║  85b4567a9d0f6633d13e55e09946f95e450ef834488be2294db4f1a7aac156e58fefea47e04bc94d8f93d6ceed930a461ad9c5002d5caa17193e144b411ab23c
║  3405d5479b6a9f77660ba3c5c5f51ac4e7e62ce3b167a8297e377d892340e31cf9d21d8263d9b55c3be0ebd9ac1ecffe428fc952849471c657a1fc006427e4ca
║  0e67327d8a224b3997438bdc2f5f43cf5e127a22438a95d4ba3a3b23d54aaee9f7b46682ebd1bcfc5c3bb6223cb6ce7a7c7b2671e749aa5c6e17388ff0e714ae
║  2c7096cc85ffce4f76d2cc4fdec8988989b69da8b4dea10284d46b1403b6e45941c7600c34bba6bf2937a6b448a90b98d11bb035ea246c0496c880ecf8c4d996
║  d4a6bb8d41d1a054543c515d6e8be02e05b051e8d94fdd7da3e5cf81dc8b0fe6e790dc893068ce245f73d521306b32756889d02bc25dde647d2ea7846b6e3422
║  ffd913e7adf52935dfe44d1ddd26dc33a56c385fe721869a24ceb88e98d4c2fcce17aaa15ec71894339f836aad765e36ff9c0bb16b0eb509a2bcb06041abf38f
║  4500520fbdaae5b9e5392e7fe15492623ad235aed66a417b6adf9cfb6fc4d498986cd4ab9d0530bfb4f2beed1e46489034eed56d38941f5c691b29b79592080e
║  01736b01d5a1d58d0d6fc24c4db5c97be801a7a7ecc675ec283f5559011463b0070667cf2dca5a0f3498224f1ec7fecf9e96ad6424d119e1cc7a3fca0ae60468
║  5187480d0702f7df5181b0a8f89968b91a380ff46525b32f1bbeab7f49a3432f1c7b4c69d9faf21e7130f473d88425320f4b1124bcf3e8017aedc42e652bae39
║  7b7fa045505577879ea6a8aabedd134182b35a69b7bec3ee0b21798caee2ef1419393a6a7c91a0d6dbfe1f45475398222dabc7dae60000000000000000000000
║  0000000000000000000000030e12181f2a2f35
╚═══ 1 ═══╝
*)
