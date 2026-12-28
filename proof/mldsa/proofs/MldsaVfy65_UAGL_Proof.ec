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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1f2242f3bd1ff752c965f0a29d4c547f5f87067bd810bb723603a0cbecaa562baeaa2902e4530624806199268f53e087dd7eed85a905fac12d8d13eeb122d909
║
║  e354c523883eb3a189bcb86383b48910f1b78314807751280a57ec6448d84b13c3eefb963c26c5cdb1dff15d8eff86f8ab8be223111f7424f362ec752415a543
║  52c98031cc966329aed320b1b6d3132e17662643f87ebeb982f2f8b945bc9493887acf697615b1678e3dceaa7b0011bebb95807e308244cd1f5f9e45fc0bf0af
║  cfa30f86e49202b64b53727906e913bbe8e152fb4f8e5cfecebe02f4a48f3fc04e8339e54521e3726427604f911502e86e4dee8d25a9d8b797c0cd4764f9b7ac
║  953953e2fbd5c9a1ce48a4b7a4e56e34d46a91b606d3283ab4c62465e4c7dad26e577755d90bea80df76eeee641ef78558f9f219c40169297b39a09a07358ad7
║  a6a0507941b738daa881bce69b5b25843329d898059adbcf456b3ea9cf8ca65ac96c4a7599c4ca21803cec0b314e77a95dce0669aab49384de2d0795b90fb119
║  5953bf62c404f875d118ebdf244d78bddfe490a63bfc44c76ecd72e6f73315113a57d8df4e61373b71bffc33d24ade4ab08df0c2dd9b5f45bcf7350277e9bc1e
║  f0a98f1b19e9a72716f1646a973ef2c824c1b29a80566a4bf417e4dfaf30be85f9a5a14eb9753b597b28149603f90ad864bc74c059eaaa1343d9a4d0b0f17272
║  4586be8d289c710c3f0135db0bf6568214030794e5254b9732a417b2a5a86dd0ccace68c55af31dabb50d783378133f21d64a50a5e6703811261f8e73c05155f
║  4b2649693f761250bfaa375e2b66a323688616c026bf6e063092c4feb0073568f7c2eec50b26a9ee77f8c8874d1a02f206d09652aef7967a54cde260b80975f0
║  ee5105550008eec2f385a05810a574f96c5fc7cdd266ae8b2029d927b5afbbf63a7a4ed3e485dfb6f55625d2064d0f581ff3cb3eaa7c057df55a1784d0a7cf9c
║  64e81d3288fc4325c7a0557d37d7d8c874bc512f988d0646a6c6133c1a603d70ba681a7b26e1153f89074d2919659ee1aa2782a9fa97b656151e5430282db46a
║  b96234cdf904af0dc4c3b2e462ece02243f8129e60c3407afe94da2d67c42e06238aebca138c94076da908800acc969bca0e8f10a6340683f2af7dc0eb3d3fb6
║  3fb9bd608975b340306186fceb6966cbcc33b141f38bd696f817888e1b8fe39f81ddd9700c33f3739acafaf2f01280cc1701f0830194f0f7e01c6c1fb240c431
║  12b55af49379e6b764233c90b69c6f75331962090ba61531c190e3442ea208b33915e144dac69751202e79075e5efb7147b0b5c1301f8de20e6adecdcc009625
║  0e1baca0a5825df9faa48e5de046406749d5c9627d2baf4e9e8629b08e794e93b958889df5b875d72d016fdeb1b3a75b63a58aeb96223e1217327d63eb32188b
║  f060a5a84010b4c896739a4bf588be1a7b8eaae204f5074bc87f7c376bd623cae5a9a2ae080b60c05e6a6bf3ed3bca0453e109d07933410692a12f5d6cb56229
║  8a0b46ba6d70b90233376df0fc8f828811e1ca115b4c8973dbc57a2408fe2684f7ee16a3af2a375bd7e12636fc0e0af76f232419dde0be98a68576afea4a1084
║  ece7320639efcccfc8b4f5c0e68f007e101c5d2ab6cd82ec66dc9aa4305d25acb9492b5b07c26d39aced521b8af3ec444c8985639011d85a39ec4f3b51b8a758
║  51cb584f41d4c5f35d6a0b4aa31ee325c1b096f9b94cac56917ae8e7bcbdbfa9e29d1af2a24ba09769a9f269b99011630c46dfc9ff96a0609f6e61bac18359fa
║  2cb4f28917aa4e5f8f4241c095a6d48cbf3d80b11ece64d51994887f7ec20087b42cd495ff073ae2a632ba7486bc4a11889e54e460d744704a60229e2308841e
║  c86607e44923b615aaad444521a72249d49790efe254357db8f9612864e6a899ab32ac8d9cbe32e1cccc693b0c11461c52daf2a605edf7d6a5b7377d3cb462f5
║  7d3c183f051d36e512515d59643d796631a55d89ec63a95ef6e1f5b73432299dc022c1f46779c4f7f06269a26c9aa3adf52ec616ac520b960ab693700e621d0a
║  cc08a3a5ae8500d39e808fdf0d862a7ec9a8640c6d342978d17f771d69e04216e0676b0f1955a506c11d50f9502e0f50863ebfccefc42f07d641c9715c858179
║  42845702b520eb68a84a40ccbe0f2c0f8ae63d279899b89417e82d04f4fa7a026fa9528ba31e60cd148f597d188dbb1733fb9e844a2b4fc6340413621268fc4b
║  ae228f74dca62a0afa4a6029ce884bb514d24667a123dfccaa5be583e4c4b37b07cd5ad63963cd68a3fe6608c996b39ff979b33794af90ced6e48b5b3c315416
║  408cbbd05a9d44b9062dcc0255dd362b362a28eb56266c5b6e18d502dcdb232ce208408b3807e7506a3b1ecd441a21687a0fe8fca23812ccd8f85ab109d7f07d
║  d8a904a21e2c4849e0e1c367bf5d7050d30664b2979ba686a50d7d350eaeac850e15d0d4d3f7e80b02f73c17827cf3753f69bfbebc593d184ac3c2cb9651b6fd
║  75b35257654931f3d0db009f0a896ce76d7ef088feb70b465f1b1fe52edd0d45f44173d763c6ea6d26e1bcf9ffb2207042e01fdbba61d1641fc9c95d210ff391
║  5f660904f5def502a08eb2f835270570b93c5dd089d4cbe63b6a3ab3f95956e9627e83c7c9dd84d8c012b9226fc6e2808eb0beee5c93e9e0452764b61032381a
║  dcea11e82b842c7a9b0c55242c8b6264b9536a956ce25411733a5f4eb27de336ea45a1814a6d9483ccc4ce4b913014672d357853da00db3b123f012fa7cf41fa
║  b910f9d6f6d92bd2b4241f893d6f67b81e813c23f7f6264e3298126a227747be61026c9d69780195934dc41a8a01f2e7a6a4a2c1867076a2f1787295ef373d25
║  f5837b4cbe09af15bb4e736b79380e3837e13edeefa94b2938f0eb155b9384c0d166f555d098efd988b3e3e60374c40fed8e361da521a4d066b60822587505fe
║  168e73595a77eefc719955acbfdf3a32bcba2a0686adb899cf97f5686e7ff13ab1888ff86661454f56412aa893a3417c8dce684c4d2eb3b738b836123bdabec5
║  04e10786540881c8d73cfd25ca1f2e7e991f0a611b1a2c69b957d54f6d3d275220cc70a6bb98b56a3751664cb2575fce865114dfb93298355882b74a3289d682
║  9f0082832251caf1b1a22afcdad1e1a8452860aeeee24bca059145bddebf15aa4b5723e9da86d0213f41b4e4edbd25ee25cf268c209545943b665143c9684873
║  9be7544f22ee8d28c9b1d90f8a80fefac8beafc259bc9e9c3800040903a1f665a3549bf5315bea6f4a58f9fd2e1781479753a8beee559c034d32c1ae3b91d008
║  5a23a53e2324fe7557f533b18edb9989aa72e5aae3f9ec319d613130ee4316a3f7be8614b1a2a8be734d807899c6af167bdbda403ca3a8a8873530b11b08ae0c
║  9fc29d57221f350b8aefd86d87088cb952f4d7169a64278c8e08fd1bc865eebf10bcbc5d28582618fa1df0f2a3e67c6f0fd1281794a3358447d7ddbea127b1c3
║  591c33dd37ea4889cbbb62a17be2e5bfc1314c220d976785257dbb3bf5ff9559cc128df252ed9d0715834cdf63d1975fbc623755ebe58a2ca61d6a5c73aaac79
║  f493ced095b79279eeb9addd09cfec01b42cda0f5c002f390b8e02f2ebe17fd21e07d2d3facf89b01ca844aa4039550d74067d92c9cb0df80a2c143749d761c3
║  745152e1363d7a626781168e051732bfa69e2c7902fe0b6e658898831122ce7cd5acd52ada4b6688af99afbfd60aa172c6371a6ab07df618665ffc2fc69b1ef5
║  a6ec17d912db5f68245e4786b00f7b8cb319e34ba7e56031421efeaab1ae25cee37508411533f58290a929f5a4276fc30e9866f58fad11d8ec502d2e54c2aec0
║  21c6aaecfbdce67573a1fec8b18a8db474c9dcfbd2c7b859cfbce9b35ebe75b89bd1c3b3fe6c3708b05cc8b7ae940fcfeda54754540d60f1c17f5ca81ea85ef7
║  b696cd465ff1c18b6eb04f00bba5ae03ffba2020c5b790c28602b232b33abdf7550a9e5b09173c98fa1f8cdf96a8a467307193968f57ef0592ede6764816b0cd
║  548444afad102cc65ec4c3c8e14beb1d6a506e43b9f13d149eb97d90dd4708b9768c15e6f088b22bdaaae21b6c3678b3bb54abab0f5d1f3bba5a7068b06ad86e
║  fc73f7a71694df0560449ac35fad9b10ab085e90040f1a6d238069f6dc9ea351bffefa83a0944b01cd649295956d924f16ac2fd3c6321a683c3dff020c584c72
║  9aa2bf3eee7372027ee6f10110f1d60dcf0560364cbcf3115c5fc8976be2e12f0d8c804d028bf544907f9212e2e399b2ae6f22008571fd49ffd34abe59754cfc
║  2f21486f944c25f8f436c068f0aa96b364c06bc3d022ae62d66e48c6a7ca3e73ee5fa67dd63d872deb71f88ace65126fb1920b6dfbb543737a77891932b0c49b
║  dfb37ea152bc090712d5d5fddc5ab9dcc7a3ad56dc59234547eaf225826b1889af24b54850dbb32de14067eb4f55a2d067e4f93019505eab47a15b885606e472
║  c3d1b9736df19ed947a2993ae653622c23b2b48b961431447e9d37500a5d427738c0133e9cca5aafd515bdb627cfd83b1aa9fcc84f73023b247b3b9b480da135
║  d17980d7ec444a1d7d49fbe6bd5e4cfb20e976e42a2b708e268c8891128ae9d2a67f29f3bbc116addf9819248c17d4704de83c75f8cb1f4585de3587afa69aab
║  5f15e109543a7917df76bd4e9227dfefac2ac3ca681456cb5178a34cf2f31902d38657db98788d3e824e1fe6ff3985869af7d442e39b1f7086a75db4d3275146
║  2ac85b5f22eff535e46290464a7af777e5c396c03229af2a70da997e8f76a2a1cf66c02dcf58246d50fa6f5d2530f90ed16fdb312a04bc974d85076e711fc520
║  74a806cf3cf8484e06531174507f3e4d9a65fc48476e31c74a007af102852f274d4a9dd03d2a1aa38ab6180a74a31e0e2bd6f455003d9a5ebb87aa1be699041b
║  41c16dc1b1e88ba123ec1b6f46333b920270dfe1909a1112f8dace77ec03dd9131b68e1f23536d180dc6de0389c7cfd25e3913c3769c4794e7ee2c423caa4df6
║  8dac73e5e2bd1aceeeb82b5d544d9a417ede2caaeb32efee742d0886b9445e411eea6cae347dd2da7e48b4cebb0d757b81358f199aca13fb09592d1c249d3002
║  30dd140782a063b0049f0d5c4ee3416949b75bebe2a2934438894fdace5638039e5b6372fc19e30f984224470d56859f77cb2eca64fd840976bd88eb9f9d17f4
║  34f3c9bbf4fe10934a5dbb5c64288053d108415a5b11bf9a61b1710b3ed764aacdde4ca4f4c49b226bf6ce611d4771a5cc53d562c58854a0dcfb82a223a13db0
║  cc685c4a500e04c390ebc4c184d771ba16278b3909aad46d1b93fa5d68f1e9d49c0a1c27933c4940b9bc65fcba673dc81e5585a049165f64e26c4c9ab80a5301
║  4e26af270e70637139fc3f99d1834e288b4ca3e2692a6bd8bc6ce0daf0a75bc01490a2e393ca7f01ff4069aed7ed590cca7ffe2b45d2a1af4ed3954362de1f97
║  a6ac714922d398cc54c023fb2bdecb2f191a4d0599b707a3f11d8c80f48aff5cf247f870abab1d9af49ce2276316dc09b616b4ceeab2328650a1741664f15e8b
║  1540992a6a1238fd028c3e4db179c0faf12d7b99b11f9a8be308da18fd9c38f53656bdf7cda9966d69e3925b0b201b2fdf356653dd2807fb3cc5b469bc7aa412
║  871c26151b638283cb37b36d54fa7f23105f5112e12de29bb06f3e8776962f179db03db383d27cf2a40eefc238dfdcbdc5c4cbb2f9a60942826240e916185092
║  634473cdf36e09772b822f45a36e0c8e7e49fa233c5a48a7dafbddc71047e597c89404a83cd97581efb08856d48234e49c05c88446ee24adeef4813b80f790f9
║  450ea618a2c57afed38a3257604bd2075aa64fdbd82dda2acaf497c10fe56ca4ac8cdbf0351b2be3480cc9e00481e275d96071afeb298368602d234b103e97c5
║  1f1cab01bbc2fac3846b38a0f1ad0e962226157117814a6a4e1241f80b6d7fd163ab9c41baf98e3e08fd4f9d3b8e4a64950ab4477e4d5896f56fa031b6c61e86
║  a0ac4469f16824cbd6c5df29f8e3781dd2e507c2ec407c42143fe2e245a4d03c7bbcef44aa2c6b3d7d6492c9ef7dc98ddb9ef41a12eb81f2a81b3f68074f5e4a
║  30dae8d45391b9d598d152db2b2fe2ae035ee49e7fbc1d22a593b80ce41b881eabdf2f6908327ed14e2f4ccc20d48e8d640babc7157401e012107d6a32edcac8
║  5c09c8b4a2101ca981f901ea70784dd4ca35e3bfc8edd52df52004ee2ac37a3b102a000c9607bfc5fe4b053055db4c4ea277d2da7449a869151006991e5141b2
║  4cddd2247626d82caaf2603d5a53acd49f190611345452b684f59f937c4109de4ecd79166a910337ff010f028affb21bcd7352caeed2cafada108cc115bb553a
║  82e6975c19a1976dace7be7444e37c4fa1571712688e2b247dccdccbdee108d550a3532a12842c51bea2d6af0bb5a35fc1f8fda672bc07d559d290dcad53957c
║  08245ce60a162d858796bbc8e4171f3c679eb5c6171c373b4397badc114564656d71adaeb0cafa1836396e77818489bd020e1c288ed7ef0e191c1f25535d6e8e
║  d3d6ee0000000000000000040d141c27303743
╚═══ 1 ═══╝
*)
