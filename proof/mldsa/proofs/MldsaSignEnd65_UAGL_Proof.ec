(* The signing function of ML-DSA-65: the hint and its weight, the encoding of
   the signature.                                                            *)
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa65Sign_UAGL.
from CryptoSpecs require import Keccak1600_Spec.

(* ------------------------------------------------------------------------- *)
(* the hint and its weight                                                   *)

equiv i7_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.i7 ~ Skip.f :
    S65.v_accept{1} = W64.zero /\ g3_65 k u r n /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    vr m0 (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 /\
    vr m0 (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009
    ==>
    S65.v_accept{1} = W64.of_int (b2i (g4_65 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144);
        (bA_65 + 109408, 8); (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1.
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_w := at_w_65 g1.
have e_wm := at_wm_65 g1.
have e_ct0 := at_ct0_65 g1.
have e_h := at_h_65 g1.
have e_n5 := at_n5_65 g1.
have e_n6 := at_n6_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cW : cov [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] (bA_65 + 53248) 6144 by move=> y hy; rewrite /outs /= /#.
have cM : cov [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] (bA_65 + 95232) 6144 by move=> y hy; rewrite /outs /= /#.
have cH : cov [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] (bA_65 + 89088) 6144 by move=> y hy; rewrite /outs /= /#.
have cE : cov [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] (bA_65 + 109408) 8 by move=> y hy; rewrite /outs /= /#.
have cL : cov [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] (bA_65 + 109416) 8 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S65.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-261887) 261887 /\
    (forall j, 0 <= j < 6 => vec_at Glob.mem{1} (bA_65 + 53248) j = wz)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (hs1_w_65 (bA_65 + 53248) m1).
  auto => &1 &2 [#] <- -> h3 -> -> hs h_r h_t /=.
  have h_t7 := vr_nrm _ _ _ _ _ 261888 h_t _ _ (iffLR _ _ (g3_e_65 k u r n) h3) => //.
  rewrite e_w hs /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m0 _ _ _ _ (frL0 m0 _) hf cW).
  split; first by apply (vr_out m0 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r); smt().
  split; first by apply (vr_out m0 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t7); smt().
  by apply h.
seq 1 0 : (S65.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-261887) 261887 /\
    hsA Glob.mem{1} (bA_65 + 53248) (bA_65 + 82944) 6).
+ exists* Glob.mem{1}; elim* => m1; call{1} (hs2_w_65 (bA_65 + 53248) (bA_65 + 82944) m1).
  auto => &1 &2 [#] <- -> -> hs hL h_r h_t7 hz /=.
  rewrite e_w e_ct0 hs /disjN /=; split; first by do 3! (split; first by smt()); apply hz.
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 _ _ _ _ hL hf cW).
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t7); smt().
  by apply h.
seq 1 0 : (S65.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144); (bA_65 + 109408, 8);
    (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-261887) 261887 /\
    hsA Glob.mem{1} (bA_65 + 53248) (bA_65 + 82944) 6 /\
    hsB Glob.mem{1} (bA_65 + 95232) (bA_65 + 82944) 6 (kv_65 (gr_65 k u r n))).
+ exists* Glob.mem{1}; elim* => m1; call{1} (hs3_w_65 (bA_65 + 95232) (bA_65 + 82944) (kv_65 (gr_65 k u r n)) m1).
  auto => &1 &2 [#] <- -> -> hs hL h_r h_t7 hA /=.
  rewrite e_wm e_ct0 hs h_r /disjN /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 _ _ _ _ hL hf cM).
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t7); smt().
  split; last by apply h.
  by apply (hsA_out m1 mem _ _ _ _ _ hf _ _ hA); smt().
seq 1 0 : (S65.v_hint_count{1} = W64.of_int (vweight 6 (kv_65 (gh_65 k u r n))) /\ S65.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144);
    (bA_65 + 89088, 6144); (bA_65 + 109408, 8); (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (hs4_w_65 (bA_65 + 89088) (bA_65 + 53248) (bA_65 + 95232) (bA_65 + 82944) (kv_65 (gr_65 k u r n)) (kv_65 (gt_65 k u r n)) fp m1).
  auto => &1 &2 [#] <- -> -> hs hL h_t7 hA hB /=.
  rewrite e_h e_w e_wm hs hA hB h_t7 /disjN /=; split; first by smt().
  move=> _ rr mem safe sp' [#] h hw hf -> -> /=.
  split; first by rewrite hw; congr; apply vweight_eq => j hj /=; apply gh_e_65.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cH);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  by apply (vr_eq _ _ _ _ _ _ _ _ h) => j hj /=; apply gh_e_65.
have hw0 := vweight_ub 6 (kv_65 (gh_65 k u r n)) _; first by done.
have [w1 [w2 w3]] := hcnt (vweight 6 (kv_65 (gh_65 k u r n))) 55 _ _; 1..2: smt().
auto => &1 &2 [#] -> -> -> hs hL h_h /=.
rewrite w1 w2 w3 hs e_n5 e_n6 g4_e_65 /=.
pose m2 := storeW64 Glob.mem{1} (bA_65 + 109416) (W64.of_int (vweight 6 (kv_65 (gh_65 k u r n)))).
have hf : frameN Glob.mem{1} m2 (bA_65 + 109416) 8 by apply fr_store64 => //; apply fr_refl.
have hL2 := frL_F _ Glob.mem{1} m2 _ _ _ hL hf cL.
have h_h2 : vr m2 (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1
    by apply (vr_out Glob.mem{1} m2 _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
have hf5 := fr_store64 m2 m2 (bA_65 + 109408) 8 (bA_65 + 109408) (u_add (loadW64 m2 (bA_65 + 109408)) W64.one) _ _ (fr_refl _ _ _) => //.
have hL5 := frL_F _ m2 _ _ _ _ hL2 hf5 cE.
have h_h5 : vr (storeW64 m2 (bA_65 + 109408) (u_add (loadW64 m2 (bA_65 + 109408)) W64.one)) (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1
  by apply (vr_out m2 _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf5) _ _ h_h2); smt().
case: (vweight 6 (kv_65 (gh_65 k u r n)) <= 55) => hle /=.
+ by do ! split.
by do ! split.
qed.

(* ------------------------------------------------------------------------- *)
(* the signature: c~ || z || h                                                *)

op gpre_65 k u r n (i : int) : W8.t list = MLDSA65.BytesCT.to_list (gct_65 k u r n) ++
  flatten (mkseq (fun j => MLDSA65.BitPack (lv_65 (gz_65 k u r n) j) (Params65.gamma1 - 1) Params65.gamma1) i).

lemma gpre0_65 k u r n : gpre_65 k u r n 0 = MLDSA65.BytesCT.to_list (gct_65 k u r n).
proof. by rewrite /gpre_65 mkseq0 flatten_nil cats0. qed.

lemma gpreS_65 k u r n i : 0 <= i => gpre_65 k u r n (i + 1) =
  gpre_65 k u r n i ++ MLDSA65.BitPack (lv_65 (gz_65 k u r n) i) (Params65.gamma1 - 1) Params65.gamma1.
proof. by move=> hi; rewrite /gpre_65 mkseqS // -cats1 flatten_cat flatten_seq1 /= catA. qed.

lemma gsig_e_65 m a k u r n :
  bytes m a 3309 = gpre_65 k u r n 5 ++ hbp 6 55 (fun i j => (kv_65 (gh_65 k u r n) i).[j] = Zq.one) =>
  bytes m a 3309 = MLDSA65.BytesSig.to_list (gsig_65 k u r n).
proof.
move=> h; rewrite /gsig_65 /sgE_65 -/(gpre_65 k u r n 5) -h MLDSA65.BytesSig.of_listK //.
by rewrite size_bytes.
qed.

(* ------------------------------------------------------------------------- *)
(* the encoding                                                              *)

equiv enc_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.enc ~ Skip.f :
    S65.v_sig{1} = _sig /\ g1_65 k u r n /\ g4_65 k u r n /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\
        UGhost.safe{1} /\ sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    bytes m0 (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    vr m0 (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
    vr m0 (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1
    ==>
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(to_uint _sig, 3309)] /\ S65.v_ret{1} = W64.zero /\
    bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list (gsig_65 k u r n).
proof.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
have e_z := at_z_65 g1.
have e_h := at_h_65 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_65 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 109424 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_65 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(to_uint _sig, 3309)] (to_uint _sig) 3309 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(to_uint _sig, 3309)] /\ g4_65 k u r n /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-(524092 - 1)) (524092 - 1) /\
    vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1).
+ by auto => &1 &2 [#] -> h1 h4 -> -> hs h_ct h_z h_h /=;
    rewrite hs h4 h_ct h_h (vr_nrm _ _ _ _ _ 524092 h_z _ _ (iffLR _ _ (g1_e_65 k u r n) h1)).
seq 2 0 : (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(to_uint _sig, 3309)] /\ g4_65 k u r n /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-(524092 - 1)) (524092 - 1) /\
    vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1 /\
    bytes Glob.mem{1} (to_uint _sig) (48 + 640 * 5) = gpre_65 k u r n 5).
+ while{1} (S65.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(to_uint _sig, 3309)] /\ g4_65 k u r n /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-(524092 - 1)) (524092 - 1) /\
    vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1 /\
      to_uint S65.v_i{1} <= 5 /\
          bytes Glob.mem{1} (to_uint _sig) (48 + 640 * (to_uint S65.v_i{1})) =
          gpre_65 k u r n (to_uint S65.v_i{1})) (5 - to_uint S65.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> hs hL h4 h_ct h_z7 h_h /=; rewrite hs h4 h_h h_z7 gpre0_65 h_ct /=.
    split; first by apply hL.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_z7 g_h hi hvr; have e : to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S65.v_i; elim* => m1 i0.
  call (zpk_w_65 (to_uint _sig + (48 + 640 * to_uint i0)) (bA_65 + 71680 + 1024 * to_uint i0) (lv_65 (gz_65 k u r n) (to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> hs hL h4 h_z7 h_h hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S65.v_i{hr}; have hi' : to_uint S65.v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S65.v_i{hr} W64.one) = to_uint S65.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S65.v_i{hr} 48 640 _ _ _; 1..3: smt().
  have hx := lea_ix _sig S65.v_i{hr} 48 640 3309 _ _ _ _ _; 1..5: smt().
  have ha := hv a_mldsa65__sign_z S65.v_i{hr} 71680 5 e_z _ _ _ _; 1..4: smt().
  have hq := vrP _ _ _ _ _ _ (to_uint S65.v_i{hr}) h_z7 _; first by smt().
  have hr := reps_w _ _ _ _ (-524287) 524288 hq _ _ => //.
  rewrite ?ix2 ix1 hx ha hs hr h4 /disjN /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z7); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by smt().
  rewrite gpreS_65 1:/# (_ : 48 + 640 * (to_uint S65.v_i{hr} + 1) = 48 + 640 * to_uint S65.v_i{hr} + 640) 1:/#.
  rewrite bytes_cat 1,2:/# h; congr.
  by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ hvr); smt().
have lh : to_uint (u_lea8 _sig (W64.of_int 3248)) = to_uint _sig + 3248 by rewrite lea8_at //= /#.
wp; exists* Glob.mem{1}; elim* => m1.
call{1} (phk_w_65 (to_uint _sig + 3248) (bA_65 + 89088) (gh_65 k u r n) m1).
auto => &1 &2 [#] <- -> -> hs hL h4 h_z7 h_h hp /=.
have hw := iffLR _ _ (g4_e_65 k u r n) h4.
rewrite lh e_h hs h_h /disjN /=; split; first by move: hw => /= ->; smt().
move=> _ mem safe [#] h hf -> /=.
split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
apply gsig_e_65; rewrite (_ : 3309 = 3248 + 61) // bytes_cat // h; congr.
by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ hp); smt().
qed.
