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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1d5a0fdd6176fb9cee7bf9458b338eee334f85e3943815a5ba7e52dbb14c52404d29e38c8b9b3384c3bbc7da55b60caf8bccae7eeba6881a817e11b10526d50b
║
║  406c45288295aca3f69cf5a07bf4bf470213dda87dc86ffd41c79fe7691502bc1713e444e8b5c2967adde15d6914bad96bd3aee887e390c4f847025dfbcfa163
║  96361a9685d84778f9df214f2feb825b1fbbcc78c7cc1a3a1d7db57a809d6c37e9c2c121f3956f3bcca1a5b8596a48a39dd1a2212353f3789cca218e6a864637
║  0bc12c621ae070e7e80f0c4d8e34d2990f412b0eee47b89d8379f834c9e557db5dcd7fab7806f30c957505e9cea2370aa743ba9a2b8ed2123b5f3a6c776adcf4
║  4d7858e3096048b8e441718d9c4ec081ef9af79e2adf1d8027fbd0543d7bda8114c59074c3ca546cd89a643736358a8085e7412ebdfd126fea396718f787f901
║  55c515bf27f19b7ff8d8c399b2f0650e471df34bb425b4b71a57cf36ad07eb83dea7b4084dbca9e44cb1e55f0328c91a21feaa07ec6ae11e2645062f18ed997c
║  88bb51a124561fe1c5cd4c92bf5976e77b2d9efea591ae716966f7539458bdcbf59c3f4a0fc3450f19d0da49ed3937386872ffa104c6fbac3deeaa46e7c5a92f
║  c3ecc1d5928e711af4ea60d089e98c3ff848a93370cd8a9b493d4492599082b46082f1d07a75cc26f6eb44495cf4f79c24af19542c501f23f20e7fe65c12e67d
║  5fc71f53a06cdd980dcad66660ca43b97ac4a1f9df35b1d37075d2da394bd7ba15a0ff6f85c54d850aa62ddf7cb1e8bc933c73510d41cbbf15619539a17ecb75
║  740b938b40201702a9fb8a9c046aa98fc10681afe08b845471a9a0673a6ba17ebb102b16d67891d563e5d2bc4f14678b59620b20083fa79612476225aebc6496
║  552b3ade28f23f7d3ddf6cbfc32fda68b5d7291c82fbd2020351a1c1d6cb970bcdb66f545fae6d80459cf471c45532af8c8f9e5d9090d838bd1b709e7082dd45
║  61ce6c51464b038f6b138eb638ff09bd4e548019874786685ec6a7ebfb5d200aa66e44572bfe1c58e228e8f9528000154b86b13fde0ead7d863b94b24e6fe943
║  d807ed12da4028da933954020e8a4bb19d05015a1397c0423399efa364c52f3328b629be6b5a74065940519f93f7642c4b1e25948d5fb6b9ef1292e9e970a379
║  2f28474de9986b6b4e7356723a31511c4f0e3f1b82e6f1e6df382a274ddf0866bbac8dd88fac52dee15141f319c9aa4c3d2528921f7aeff227beb73eb08f0eda
║  d78b87aa0b92b5ee60717d38c7ef652186efa5a04198405f090663488f555215ebec978e21bd0d631489ec050ecea57a1a289cf344f1fc9728d30c8b163bfdcf
║  baa267cc7ca2b485303cd99ccc913a7c169953dae42e904098c9d1d0575aa4cf55bf8d26d4d3164fa929fa195c70ed58a8652290d78fab1a1ab4860315a187a2
║  c869e14af43713491b4eee0e1ff2462f3098eeb1b329029043397249dde8e51f21951887e8a800002c9f2af2685b3bc6de4b6bfd0703f976e9a3d950cac89266
║  61bdedcf15299b6c37f0bc2576942cea05e2e97fba8a332c18341913aa8765ccc72ca78d04572227f870cdd1acdc9dfcc972e132c99ab851c61779e4c2e0d19f
║  7f26bc01a1b01922aad9f0da22568d1b5b88ffdf84d6561cf45e35517537f45f4c593cb981da47ae3abcc4d623954dd082981a79cdc8e58fba97717fef49e628
║  52ec5a9ff31fa29da3b925b122d9c45726808baf465abac6d4c31e1cb84d57c1486a3479a108f4d0171b1e1c7c555801e156b11e579f1e99119dae0279b5c2e3
║  fc19ba55a8ce62c25af1ba1f68813f37f1450406807ac8b9434e3ca8775cce2c4daf21437c9389516466f752b4bd9fffbb15777bb5d05069e5c77c1e8986ff40
║  f626524e71f29c54a9b2f9081660fe0ff39f635b949cacc863434a360474cab266f7d8e74828d3973c881f4de19de569069ad99f4cdfb04a32694115bc3a2558
║  e9c03963caa28982b3fb605411f3aa8737d3e125fd07ef68479485fe9acd2d5c613b968cefae8a477092ce2587ac32310c2d0259bac8bd80ee260fcb7b9ee282
║  f51d4e9a3382e007df815fabe4421df3eeb0d7bee91046b34662e3e1f7750189510c24b72dcd51d4b112a62b736dc8a47b319a7b1b0618eda6dd96af5127072a
║  f081aa5736a78945c1a0b7d8b9901d40a254290871c46f769ebb016e8035b249f2ab5f0695e5897f9f419c9dcb653e19221f8fd633191291013ebe13aa2173a3
║  f6d2a053517e29841c00c41aa3015833b640469b5a023ff95e613a48fcbabfa78a4b628aab1139804f4218e71d1f5a6cabf6fb00fd704eb73165dd90b51071e5
║  9eada916b0f4290cf13effd24b65120521e7bae20b51674b2156d5976748106ef1a70af1677d94dd37cc28169b33b0fdf8f10977e4ea0edaaa7a13d7bb22540f
║  8f78033cc02c02a0ca259caf4fdcb9ddbd7dd577490d0c22da299ba2a232eebbcb67cce1ccd4cf8cb34ad17cdb60db800785555762ac9d96976f0c4631697d14
║  49a05ae7862c818e504dfa9eafff15de903ba6d9d4102ddb12d12337f1048ec90d5f8e4b78ef9cc5bfbee3d030d757b6e699f03c4c7cb3ed2fb74d371647570f
║  98dd1bd8a36cce0bc4830ef714a618f9730e9609afafbe0b8e20477955b463f8cb077dc5709a9348034bcd677f09b4e24ee995882b140bf95d5e9f55741d83cd
║  c609d6930c4e72c128a5ae37f44517a307832e6e00dd23fe91e186c267fda0d058e4fb703c3619ddcae72dadefe6d66298ff0d0c94ad894cf2cd63c82cc5cfad
║  2a8459822a0b26cc9441003376e9e300ad369e2d22ffef619da17c4f1022c0a33aeb2d448635fdf1e7dead192aa83615af05a0b5fb149933c80a107793782d10
║  a1c7853f14fe28935785606a83b6481578113b0625fe932ac59fb9044877e1d21aa714bd75aa0f240223165de158b0859f502dfc6782f3afbb53e2a4ae542551
║  b40c18230d1cb391af7dcd54cc09546773ee2db22be9c4f3ea69a55438cc867221e88d69f103fd3eec22ad456365b8080e1a1c2bb360b095872c828aaf46871f
║  5b44b6cf8a2a67b2ecbb97431b392da6979cb53c00a57b1ab2af68dfb77397a12001dd37929ac769240589759d8560f11ff2239bd8c247e40816ae1e88dd77de
║  7574fe7cc686897dbe21073837e139c0df46e01f5d9effffa62fa7ea2252ec9b60e6c984c336961fcfec6abbda178c160eb9bf83b45c28a3413694ef14280b1e
║  a96dcd01f2095b1cdd4595819c56c53f5b6ddef20dc7db7f06070d85851d0cd4792d63ba67914f216aa6ed8312231d219864328602b231258a5fef073cc2fa58
║  54384196d32fe4a07e2224b726c3ae50e3312ee8920e67fce179b695bb1038784ee28de8d492d943c122d5b714e270bf21f5284ac16d01c79acff2495649bdb2
║  b428300fca406cc50876c6136ae34a3e643b17b8f07fb1e37c9dd85e34b991b50cd15da0da5d86137d1efb5b368e187fb8b9ae79aaed47575929e8f62ad0913c
║  865fa3d37a72bba6cb6579c402110ff03c06286bbce666946dc9e7afeedbea7eabe46356cb6668b347cb75c44f0e84f592a314862113f550fa1c9f790b69774d
║  2a649ea69e7ea8713bf98672245501f27b14080da0ae21d5f6c9c6aff4ed8e39eb5efb22b5863f5e451e1bca9672f4e430d3d9034c1aab9455dcb76934943439
║  6e1e4d4d891b31e51fc04071d66a22502b27ecf25f05424201f9a90e544774aef76faf2f82316e45d9de3c13ca32af312339a7624d350c553af3b1a79ce0e40c
║  6dffde091a71336efaf7c2016ce09f4e1b0dbec5b6f34db91bd0da4fd64e83925b69d0a5d458c17c5e27215d6f03765ada2d080fa771427e523027a65dab2524
║  1233fea3d0fb67093035380530e193384faf0ace2ea4e750e3131f93b6ed9701d3e0f4ac7cb0bb9341e644d96c1fedd5d4aea673d869b21510440b01e3fd1993
║  0da2e0981ae9e3077d436c3def3c7e759c3586f8293d97b30ffa9a37b80bdb0c967c385e63f7a36187bd70c0f7d024297a21f6ba9a3d2f0775df4668bafa0c4d
║  298ff70f0872ab3deb1ab0fc0201c2ff22b68eb696ed6221691fbcb659dcf7c76b656ec61b55f1c9452e7965456b9c60e45a6ebe97f5de909f5a36b327fcba1a
║  1ea4fb04cafaf1b8a83d4071050d6ed31323793362330cae8b1e4003d5854cf48cf8962fcf5364be4c57e9fb5f96e69510d2e18aacc66a69e9610f2d06461e94
║  a8eab857254a7c4e9ef3d1d3d036315ff184cd511c4085fddde9275aa8876930b35742ceb2c2fbf613a3f063d371146190b80c7466036f01370bb1e80a1c98f5
║  52e53f9374719fd23f1b239f0b77cae440d192355a88f97befc4e22cacee96b072ba388328a22ea3297dbbdf4b2efc3c977e7de29dfa67a82e487616d526c2e7
║  ab4d3ea074d5c906238a99d886970c80020cb7646cae32355ef8246f9ce0a99d2e391ffb2617d5fb269b0bfe6fba064cff101ad12dfe7e5cd34624972cd0b4e2
║  4a03a5d93cb5c4798d6f07248ca6f5d08981500a7cee87f5007ed8346f4175677df7cdc5a07a48e4602cad29da3a90ac964153429b51d1a812d7346567463005
║  114d2cdb362e042f481cdfb02a61b4eb9a122245af463815400b31284cb3420cb2415d3333fdec23b2b49ba4ff2f20287dd7cd1c6ba3e2fe1a9e2508effe12f8
║  114021dce3bc2023fa802300aa304781e91e4e6ad2b542b92cd17b5d80607edc9a53ea2fce4d2273f85aed54b6b46336cf8187fbb80844bf5dfc6c3879c4f3ba
║  19bffd1e06faffb54989edc21c186d71bc7c7270521c05f0a506dc4206258b6683f2d4857957da94e965e9cc668e8c026f7595c18473a6f8f40085e54ce8fc21
║  126b712f50c134751faf90ad1465def4a9d9b6c6b7a959f15054ef0eb7d92c2f1d819d8b126f7a0581422e28e3dcea3ea95cd1ea4670a4845150ade653ad3ed4
║  16f9c0dd838c9b818306f72f88fc05a01d88cdd26338aaef4050f8d4fbf08eb55e11df7c2150f626b4c62fd8469e3b5d16fcf39133d8680c1529071c83bd6639
║  22317e5142841a3dcd5c8eaf7882fbeb0ccbc9fae69b07bb854ab93bb441ccf610160364ed207e826f8ace81ef6368af6267751e8c53c43df30f54873c0645bc
║  6b902771025a3db5ac46236cb9e25a93b509555bd694fc6deed1d7728f9d225bc4f7013dfbe331e8f224360b9541557639b2250aba286d87ca2d41564c15df6d
║  585ab42b79cd2d6824c85c17590a388ab0be760e3a0b961241e480e2bf25fb2d9e8935901c3dc750883b9ff922cce260f9c588405a4a86eeec81d8b6ce72c1ab
║  6d48b88378d0a141503c31cc1c12ab294a1905944769d06e69b3e90e1db64a5eeda4b12584f6e131133a83a067c72c8602f7cef6092eb1ac6fb6b1bb7ba96da4
║  b94449ad0d9deb437bc0234d7e5f41741d5cae64d1e9d315abea8746951ea30f6b54e3aedcd9e777b2fa51cf8edb821e089a6d4e5f76098fcf725035f383dc0c
║  1d8c4034d5387ee6c1abef0a8976fe518e64fcb0bf5c70b1ec68fe1920d732717659360dccd2a3f3b225d88c585095acb3974e5d4d4a1227c6f910cb4ac56e54
║  0aba369b0a9994872ee1930c3c6150f87f5aa975d8865893d78045918411efe089bd4d6744c368ec384f31866c56ea5b2ef4bc23a1dee091340fdfd2e6bdccc7
║  62766271dbcf5893eb260348e0d2717732b9bcd9ebd66c9e372d51e501cf95d77e2aa99b1b5fcbce253ec85caf911d3f758f1aeca86c9388d33103db421b98d0
║  9450da22ac5970e373c44d64ed4543bb35559bb300893ae1a5d0bcca05a2cf4d5d1aa1584a06ad38c104d0b37e5a2bdf478278d9936e6b7c2916ef9b2fc54b8a
║  7879b83c354cf5a84d441a5aefcadcbc12cd36d982b439f537bfc8781e20ee1e3e8c379ca51a0d136688a01ee95841f11280e4ff2afdcfbcdba50bd2df5c1bc8
║  1ba071b4379950e317b9ba3481ae9a25286eee27fcedf1708d68f8ca3654ff89edb7d8991f22bb53049f5ca92214053fb833e949e7e448cfad702f24f6b0f6c3
║  fc39cb6c3fa2c8b324e80359f2ed159d27cced1a68335e3c0319f215c9fbd422b8620a1d74b57f68a901d8f758012105ecb3540c8a6145fd7501281fecda1b2c
║  50f2b61b28859bfc16a9d1294054aaeb61e0f6c24869c1a71cd6990ec72ea910566d56af87878604d7773643c090d0a83df531b22bcfef0fe760e8583af48094
║  cd29817152f50b5b5731dc2203f9047badebc7be15b04d3785aeb48453d749c5329e18bb29ce6080f460bd1c53b6e4f5c4fa95719cb65905e2a69efa4bb80509
║  e5469894040afc8695e0919b3482cf48048d2ac62a0e07028f741b18b20ef792e47dbe8aac4d603aeae6566594623671f2cc7ca6e0757f09e082f353cd09c6d7
║  b460a42d118870daf6d924f3a9a9c1fce3c89b6860f30625aa96d753c9de233ca03ee7bd571a66bedcc65c4da6f4b29cf3b293b6cdb7b874a50ec737f3080c77
║  2b656ccc0a0b1214153ba6cbd6e21c20515474c6d9e9fc214157767eb1d4122e5a8f91b6e8ec154e5c6b70c3d5e8054b5a424871970000000000000000000000
║  0000000000000000000000040e171e262e3135
╚═══ 1 ═══╝
*)
