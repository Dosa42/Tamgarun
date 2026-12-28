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
