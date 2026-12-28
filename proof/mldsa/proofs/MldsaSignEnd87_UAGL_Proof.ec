(* The signing function of ML-DSA-87: the hint and its weight, the encoding of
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa87Sign_UAGL.
from CryptoSpecs require import Keccak1600_Spec.

(* ------------------------------------------------------------------------- *)
(* the hint and its weight                                                   *)

equiv i7_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.i7 ~ Skip.f :
    S87.v_accept{1} = W64.zero /\ g3_87 k u r n /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    vr m0 (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416 /\
    vr m0 (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-6283009) 6283009
    ==>
    S87.v_accept{1} = W64.of_int (b2i (g4_87 k u r n)) /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
        frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192);
        (bA_87 + 163872, 8); (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1.
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_w := at_w_87 g1.
have e_wm := at_wm_87 g1.
have e_ct0 := at_ct0_87 g1.
have e_h := at_h_87 g1.
have e_n5 := at_n5_87 g1.
have e_n6 := at_n6_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cW : cov [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] (bA_87 + 88064) 8192 by move=> y hy; rewrite /outs /= /#.
have cM : cov [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] (bA_87 + 144384) 8192 by move=> y hy; rewrite /outs /= /#.
have cH : cov [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] (bA_87 + 136192) 8192 by move=> y hy; rewrite /outs /= /#.
have cE : cov [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] (bA_87 + 163872) 8 by move=> y hy; rewrite /outs /= /#.
have cL : cov [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] (bA_87 + 163880) 8 by move=> y hy; rewrite /outs /= /#.
have cK : cov [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] (to_uint fp - 1360) 1360 by move=> y hy; rewrite /outs /= /#.
proc.
seq 1 0 : (S87.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-261887) 261887 /\
    (forall j, 0 <= j < 8 => vec_at Glob.mem{1} (bA_87 + 88064) j = wz)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (hs1_w_87 (bA_87 + 88064) m1).
  auto => &1 &2 [#] <- -> h3 -> -> hs h_r h_t /=.
  have h_t7 := vr_nrm _ _ _ _ _ 261888 h_t _ _ (iffLR _ _ (g3_e_87 k u r n) h3) => //.
  rewrite e_w hs /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m0 _ _ _ _ (frL0 m0 _) hf cW).
  split; first by apply (vr_out m0 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r); smt().
  split; first by apply (vr_out m0 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t7); smt().
  by apply h.
seq 1 0 : (S87.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-261887) 261887 /\
    hsA Glob.mem{1} (bA_87 + 88064) (bA_87 + 128000) 8).
+ exists* Glob.mem{1}; elim* => m1; call{1} (hs2_w_87 (bA_87 + 88064) (bA_87 + 128000) m1).
  auto => &1 &2 [#] <- -> -> hs hL h_r h_t7 hz /=.
  rewrite e_w e_ct0 hs /disjN /=; split; first by do 3! (split; first by smt()); apply hz.
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 _ _ _ _ hL hf cW).
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_r); smt().
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t7); smt().
  by apply h.
seq 1 0 : (S87.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-261887) 261887 /\
    hsA Glob.mem{1} (bA_87 + 88064) (bA_87 + 128000) 8 /\
    hsB Glob.mem{1} (bA_87 + 144384) (bA_87 + 128000) 8 (kv_87 (gr_87 k u r n))).
+ exists* Glob.mem{1}; elim* => m1; call{1} (hs3_w_87 (bA_87 + 144384) (bA_87 + 128000) (kv_87 (gr_87 k u r n)) m1).
  auto => &1 &2 [#] <- -> -> hs hL h_r h_t7 hA /=.
  rewrite e_wm e_ct0 hs h_r /disjN /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=.
  split; first by apply (frL_F _ m1 _ _ _ _ hL hf cM).
  split; first by apply (vr_out m1 mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_t7); smt().
  split; last by apply h.
  by apply (hsA_out m1 mem _ _ _ _ _ hf _ _ hA); smt().
seq 1 0 : (S87.v_hint_count{1} = W64.of_int (vweight 8 (kv_87 (gh_87 k u r n))) /\ S87.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192);
    (bA_87 + 136192, 8192); (bA_87 + 163872, 8); (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1).
+ exists* Glob.mem{1}; elim* => m1.
  call{1} (hs4_w_87 (bA_87 + 136192) (bA_87 + 88064) (bA_87 + 144384) (bA_87 + 128000) (kv_87 (gr_87 k u r n)) (kv_87 (gt_87 k u r n)) fp m1).
  auto => &1 &2 [#] <- -> -> hs hL h_t7 hA hB /=.
  rewrite e_h e_w e_wm hs hA hB h_t7 /disjN /=; split; first by smt().
  move=> _ rr mem safe sp' [#] h hw hf -> -> /=.
  split; first by rewrite hw; congr; apply vweight_eq => j hj /=; apply gh_e_87.
  split; first by apply (frL_2 _ m1 mem _ _ _ _ _ hL hf); [by apply (cov_sub _ _ _ _ _ cH);
      smt() | by apply (cov_sub _ _ _ _ _ cK); smt()].
  by apply (vr_eq _ _ _ _ _ _ _ _ h) => j hj /=; apply gh_e_87.
have hw0 := vweight_ub 8 (kv_87 (gh_87 k u r n)) _; first by done.
have [w1 [w2 w3]] := hcnt (vweight 8 (kv_87 (gh_87 k u r n))) 75 _ _; 1..2: smt().
auto => &1 &2 [#] -> -> -> hs hL h_h /=.
rewrite w1 w2 w3 hs e_n5 e_n6 g4_e_87 /=.
pose m2 := storeW64 Glob.mem{1} (bA_87 + 163880) (W64.of_int (vweight 8 (kv_87 (gh_87 k u r n)))).
have hf : frameN Glob.mem{1} m2 (bA_87 + 163880) 8 by apply fr_store64 => //; apply fr_refl.
have hL2 := frL_F _ Glob.mem{1} m2 _ _ _ hL hf cL.
have h_h2 : vr m2 (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1
    by apply (vr_out Glob.mem{1} m2 _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
have hf5 := fr_store64 m2 m2 (bA_87 + 163872) 8 (bA_87 + 163872) (u_add (loadW64 m2 (bA_87 + 163872)) W64.one) _ _ (fr_refl _ _ _) => //.
have hL5 := frL_F _ m2 _ _ _ _ hL2 hf5 cE.
have h_h5 : vr (storeW64 m2 (bA_87 + 163872) (u_add (loadW64 m2 (bA_87 + 163872)) W64.one)) (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1
  by apply (vr_out m2 _ _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf5) _ _ h_h2); smt().
case: (vweight 8 (kv_87 (gh_87 k u r n)) <= 75) => hle /=.
+ by do ! split.
by do ! split.
qed.

(* ------------------------------------------------------------------------- *)
(* the signature: c~ || z || h                                                *)

op gpre_87 k u r n (i : int) : W8.t list = MLDSA87.BytesCT.to_list (gct_87 k u r n) ++
  flatten (mkseq (fun j => MLDSA87.BitPack (lv_87 (gz_87 k u r n) j) (Params87.gamma1 - 1) Params87.gamma1) i).

lemma gpre0_87 k u r n : gpre_87 k u r n 0 = MLDSA87.BytesCT.to_list (gct_87 k u r n).
proof. by rewrite /gpre_87 mkseq0 flatten_nil cats0. qed.

lemma gpreS_87 k u r n i : 0 <= i => gpre_87 k u r n (i + 1) =
  gpre_87 k u r n i ++ MLDSA87.BitPack (lv_87 (gz_87 k u r n) i) (Params87.gamma1 - 1) Params87.gamma1.
proof. by move=> hi; rewrite /gpre_87 mkseqS // -cats1 flatten_cat flatten_seq1 /= catA. qed.

lemma gsig_e_87 m a k u r n :
  bytes m a 4627 = gpre_87 k u r n 7 ++ hbp 8 75 (fun i j => (kv_87 (gh_87 k u r n) i).[j] = Zq.one) =>
  bytes m a 4627 = MLDSA87.BytesSig.to_list (gsig_87 k u r n).
proof.
move=> h; rewrite /gsig_87 /sgE_87 -/(gpre_87 k u r n 7) -h MLDSA87.BytesSig.of_listK //.
by rewrite size_bytes.
qed.

(* ------------------------------------------------------------------------- *)
(* the encoding                                                              *)

equiv enc_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.enc ~ Skip.f :
    S87.v_sig{1} = _sig /\ g1_87 k u r n /\ g4_87 k u r n /\ UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\
        UGhost.safe{1} /\ sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    bytes m0 (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    vr m0 (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009 /\
    vr m0 (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1
    ==>
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(to_uint _sig, 4627)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list (gsig_87 k u r n).
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_z := at_z_87 g1.
have e_h := at_h_87 g1.
have hv : forall (x j : W64.t) (o w : int), to_uint x = bA_87 + o => 0 <= o => 0 < w <= 256 => o + 1024 * w <= 163888 =>
  0 <= to_uint j < w => to_uint (u_leas x j 10) = bA_87 + o + 1024 * to_uint j.
+ by move=> x j o w h1 h2 h3 h4 h5; have -> := at_leas x j w _ _ _; smt().
have cS : cov [(to_uint _sig, 4627)] (to_uint _sig) 4627 by move=> y hy; rewrite /outs /= /#.
proc.
seq 0 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(to_uint _sig, 4627)] /\ g4_87 k u r n /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-(524168 - 1)) (524168 - 1) /\
    vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1).
+ by auto => &1 &2 [#] -> h1 h4 -> -> hs h_ct h_z h_h /=;
    rewrite hs h4 h_ct h_h (vr_nrm _ _ _ _ _ 524168 h_z _ _ (iffLR _ _ (g1_e_87 k u r n) h1)).
seq 2 0 : (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(to_uint _sig, 4627)] /\ g4_87 k u r n /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-(524168 - 1)) (524168 - 1) /\
    vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1 /\
    bytes Glob.mem{1} (to_uint _sig) (64 + 640 * 7) = gpre_87 k u r n 7).
+ while{1} (S87.v_sig{1} = _sig /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(to_uint _sig, 4627)] /\ g4_87 k u r n /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-(524168 - 1)) (524168 - 1) /\
    vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1 /\
      to_uint S87.v_i{1} <= 7 /\
          bytes Glob.mem{1} (to_uint _sig) (64 + 640 * (to_uint S87.v_i{1})) =
          gpre_87 k u r n (to_uint S87.v_i{1})) (7 - to_uint S87.v_i{1}); last first.
  + auto => &1 &2 [#] -> -> hs hL h4 h_ct h_z7 h_h /=; rewrite hs h4 h_h h_z7 gpre0_87 h_ct /=.
    split; first by apply hL.
    move=> mem i safe; split; first by move=> hh h; rewrite ltc // /#.
    move=> hn [#] -> gL g_z7 g_h hi hvr; have e : to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hvr; rewrite e /= => hvr; do ! split.
  move=> _ z; wp; exists* Glob.mem, S87.v_i; elim* => m1 i0.
  call (zpk_w_87 (to_uint _sig + (64 + 640 * to_uint i0)) (bA_87 + 112640 + 1024 * to_uint i0) (lv_87 (gz_87 k u r n) (to_uint i0)) m1).
  auto => &hr [#] -> -> -> -> hs hL h4 h_z7 h_h hi hvr hlt hz /=.
  have h0 := W64.to_uint_cmp S87.v_i{hr}; have hi' : to_uint S87.v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei : to_uint (u_add S87.v_i{hr} W64.one) = to_uint S87.v_i{hr} + 1 by rewrite uaddc // /#.
  have [ix1 ix2] := ix S87.v_i{hr} 64 640 _ _ _; 1..3: smt().
  have hx := lea_ix _sig S87.v_i{hr} 64 640 4627 _ _ _ _ _; 1..5: smt().
  have ha := hv a__sign_z S87.v_i{hr} 112640 7 e_z _ _ _ _; 1..4: smt().
  have hq := vrP _ _ _ _ _ _ (to_uint S87.v_i{hr}) h_z7 _; first by smt().
  have hr := reps_w _ _ _ _ (-524287) 524288 hq _ _ => //.
  rewrite ?ix2 ix1 hx ha hs hr h4 /disjN /=; split; first by smt().
  move=> _ mem safe [#] h hf -> /=; rewrite ei; split; last by smt().
  split; first by apply (frL_F _ Glob.mem{hr} mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_z7); smt().
  split; first by apply (vr_out Glob.mem{hr} mem _ _ _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ h_h); smt().
  split; first by smt().
  rewrite gpreS_87 1:/# (_ : 64 + 640 * (to_uint S87.v_i{hr} + 1) = 64 + 640 * to_uint S87.v_i{hr} + 640) 1:/#.
  rewrite bytes_cat 1,2:/# h; congr.
  by apply (by_out Glob.mem{hr} mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ hvr); smt().
have lh : to_uint (u_lea8 _sig (W64.of_int 4544)) = to_uint _sig + 4544 by rewrite lea8_at //= /#.
exists* Glob.mem{1}; elim* => m1.
call{1} (phk_w_87 (to_uint _sig + 4544) (bA_87 + 136192) (gh_87 k u r n) m1).
auto => &1 &2 [#] <- -> -> hs hL h4 h_z7 h_h hp /=.
have hw := iffLR _ _ (g4_e_87 k u r n) h4.
rewrite lh e_h hs h_h /disjN /=; split; first by move: hw => /= ->; smt().
move=> _ mem safe [#] h hf -> /=.
split; first by apply (frL_F _ m1 mem _ _ _ hL hf); by apply (cov_sub _ _ _ _ _ cS); smt().
apply gsig_e_87; rewrite (_ : 4627 = 4544 + 83) // bytes_cat // h; congr.
by apply (by_out m1 mem _ _ _ _ _ _ _ (fr2F _ _ _ _ hf) _ _ hp); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* the erasing                                                                *)

op wipeL (m : global_mem_t) (rs : (int * int) list) : global_mem_t =
  foldl (fun (m : global_mem_t) (r : int * int) => u_memset m r.`1 W8.zero r.`2) m rs.

lemma set0_E m p n x : (u_memset m p W8.zero n).[x] = if p <= x < p + n then W8.zero else m.[x].
proof.
rewrite /u_memset; case: (0 <= n) => hn; last by rewrite iteri0 1:/# ifF 1:/#.
elim: n hn => [|n hn ih]; first by rewrite iteri0 // ifF 1:/#.
by rewrite iteriS //= /storeW8 get_setE; smt().
qed.

lemma store0_E m p : storeW64 m p W64.zero = u_memset m p W8.zero 8.
proof.
apply mem_eq_ext => x; rewrite set0_E /storeW64 get_storesE /=.
by case: (p <= x < p + 8).
qed.

lemma wipeL_E rs m x : (wipeL m rs).[x] = if outs rs x then m.[x] else W8.zero.
proof.
elim: rs m => [|r rs ih] m; first by rewrite /wipeL /outs.
rewrite /wipeL /= -/(wipeL _ rs) ih set0_E /outs /=.
by case: (r.`1 <= x < r.`1 + r.`2).
qed.

(* every global object of the function except the matrix, and the counters     *)
op wreg (g x : int) : bool = g + 57344 <= x < g + 163136 \/ g + 163840 <= x < g + 163888.

equiv wipe_87 (_sig _sk _rn fp : W64.t) (m0 : global_mem_t) :
  S87.wipe ~ Skip.f :
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)
    ==>
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ forall x, Glob.mem{1}.[x] = if wreg bA_87 x then W8.zero else m0.[x].
proof.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) => [hg | hn];
  last by exfalso => &1 &2 /#.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
have e_s1 := at_s1_87 g1.
have e_s2 := at_s2_87 g1.
have e_t0 := at_t0_87 g1.
have e_y := at_y_87 g1.
have e_yb := at_yb_87 g1.
have e_z := at_z_87 g1.
have e_w := at_w_87 g1.
have e_w0 := at_w0_87 g1.
have e_w1 := at_w1_87 g1.
have e_cs2 := at_cs2_87 g1.
have e_ct0 := at_ct0_87 g1.
have e_wm := at_wm_87 g1.
have e_h := at_h_87 g1.
have e_c := at_c_87 g1.
have e_mu := at_mu_87 g1.
have e_rp := at_rp_87 g1.
have e_kr := at_kr_87 g1.
have e_mw := at_mw_87 g1.
have e_wp := at_wp_87 g1.
have e_n1 := at_n1_87 g1.
have e_n2 := at_n2_87 g1.
have e_n3 := at_n3_87 g1.
have e_n4 := at_n4_87 g1.
have e_n5 := at_n5_87 g1.
have e_n6 := at_n6_87 g1.
proc; auto => &1 &2 [#] -> -> hs /=; rewrite hs /=.
rewrite !lea80 !trunc8_of !store0_E e_s1 e_s2 e_t0 e_y e_yb e_z e_w e_w0 e_w1 e_cs2 e_ct0 e_wm e_h e_c e_mu e_rp e_kr e_mw e_wp e_n1 e_n2 e_n3 e_n4 e_n5 e_n6.
move=> x; have := wipeL_E [(bA_87 + 57344, 7168); (bA_87 + 64512, 8192); (bA_87 + 72704, 8192); (bA_87 + 80896, 7168);
    (bA_87 + 153600, 7168); (bA_87 + 112640, 7168); (bA_87 + 88064, 8192); (bA_87 + 104448, 8192);
    (bA_87 + 96256, 8192); (bA_87 + 119808, 8192); (bA_87 + 128000, 8192); (bA_87 + 144384, 8192);
    (bA_87 + 136192, 8192); (bA_87 + 152576, 1024); (bA_87 + 160768, 64); (bA_87 + 160832, 64);
    (bA_87 + 163008, 128); (bA_87 + 161920, 1088); (bA_87 + 160896, 1024); (bA_87 + 163840, 8);
    (bA_87 + 163848, 8); (bA_87 + 163856, 8); (bA_87 + 163864, 8); (bA_87 + 163872, 8);
    (bA_87 + 163880, 8)] m0 x; rewrite /wipeL /= => ->.
by rewrite /outs /wreg /=; smt().
qed.
