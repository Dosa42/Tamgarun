(*
UAGL ─ MldsaSignEnd87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignEnd87_UAGL_Proof.ec ◇
║  kapsam ─ 19834 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5a56633299d36c96e7a67377a7933083e2d0a4724feb9a2944f2bd83c2dab648dc87a39b3bcc2a7e82dedb19bb9d027000e480b589a96b50334f769cb8b3aa07
║
║  a3533988bc579fee6ff619eda65dce303298e5df23b1fee87d0c19e19d528966540d4cdc62334ffe40881042191d291fd316a89a011cbe2acd479dda935aaf5d
║  bd1110c6dbd4e60cddd2e901e668fb1f89f4157356085c734d9f237d506d6303281a14d537c1ee368cc9d17c7f178f2c91635b749a5e74d7b76fd9d09ccd4462
║  3784703c5256c036dcf210b609a2a9c178dedf5f8fc40c8c87b2f8b26b9e0df11319223f1fab72a77e515639afc0c69e0030d524c0bd1d1f7ab670912ac1e145
║  4c0f82b3d0773201793fd7a56410d44fa9a7dc38ddd5d6a1211cd98e8cf582bb269264e57bf90322c86659e6663a6712c0947c2d65c44589e0e59536306f2cef
║  e77d039c13512a47dfbe34cbff4d4eb761a9e13106b8594f3c80074c715369c5a3931b992e3b8df86666ec19eb78d48d482afb597f02a2c5903169fc91a2ec5f
║  5bc3b162a38af495b1ff56e774c35d1476a88c2b1b8890b02af3ddcc1aafd1c29d3c35014275e6bfcd9af55aac35494a081030fd2a684f5931da0224d7fbd670
║  348cfb1e92daf9ef15b810b023e4183e9f5baf50c72704f4d6cef567ae753def9f013dc73da8e86b938a6efaa08ac723d4cf7103ac822b92499a4dce742f8a87
║  614426fb1a93015a17a70985115492e09b15cd6645521bd86d19fb979f6c74bfb5eb57b4d52e75ccee9ee2c0ce17f51e04701deb1277408eb5160ad1223ee16b
║  84e955e93d8d326c301de0d998bd1f2cd5a2c20a24958f7bc8c1595451c67d08b57ac8273b438a9373d7535f1e22acd2ad4e12092f22347dd6927e851f2dab40
║  c9ca12d48c4942b891c50c405d19487ff099c025f983cdeff2ea727164a1281539b29c9fb506cec4c4b16ac3479c0d31b9f4501e0d46dee1b42080c883d976a1
║  af47b6471f71482e56234fd6f4ada070d3623be38acce5d0e801228538035ba76c9278fb7292c989421b101ab108463ad951575400bc20de5dda44a7c78436a3
║  0e5b4213d26fe4f476341b2f961fe4d7301c2730dd1f3fc9397b2c48c1cbc9fd9e870223098e7010435ff54ddf8ed7b2dcf1c5df51b3bec136cc0db351ddb1ed
║  73a326b719a44d173b5d3e072000294d3d40e0fbd1007355198f66bb2bfb6f80b9ed68739917cd0312f749391c833e928b08271984b1d986cd83b3468de5bcdf
║  747c1d3b9d6e4230ee6211230164ab655a6ebe02dd10572af217a87802c0dc760a3027d9ce693b2c68ce019b03f8d3e48f1802657aa3399d12bf9271290e8834
║  2a8d19bdca0c52a9dd8cf1fb644e6458335c510ca93ec44215415611b0af93e04ae4ce6ac7c988c7dc48fa40ee13979f4b7ca96b5d720f18225dbfbe99deb5b0
║  05aa81c6bb6eb589db93eb92c6377dc54a2c3a20a042d8a0c9f41f3c30a758b6c962fe6093730b147af32c005ce600c9830a38d9b3b4f0ecc23f2206469837c1
║  ed695b76e7e67dcdb25dd28bfefde3607d37d6081af7eb63327ad6a0e2163f31284c72cc2a81d9c224099230f9ee361473949e0665e877510c8d7c9e673ecad2
║  427a6c0ed5372ab76772226ee4248e664373724fcaaf7fbaeb6590c5a0b29f3dcddd05f2aa3bf8bf9040fc769650f14561b6d8c9702c2c392f4753fa6c5a9022
║  b116a5ff0422c67aadb2b25862d80b93208cfc655d8d9d4693f3e7e5b1cf52a8c4e4e6847dfcaac11d66076a8eb80b465afc7f78e3a0c117ab8708c1fbcbcb47
║  1720c057c80341f0a5b553f38c0124122f42f3f0c05b4eb5860f4d97e64b8d51f55b79b4b83b0f8f07fc68c22004f282d7bee40d924340a6e75a22253599432b
║  080a873cd9876fe89cc8612dd1981c0a27129569fc38c691b103e3989af2c20902121d3c9ffd4a995a218976a697b8fb1cfea263ab093c53a913732d07e2eb48
║  839ea15779912bcd791aca54e07fee3bd7cf6ac6dbaa732d6293423693b15e235f518d45ac44d0f241e84f0c63e8ce30bc69e9e5f7402844a9cd26fad0ad2aca
║  385673ff2d7a3273ab475081eab7246c7bcc29024f614577edc92557e671941b83bacd7e4d9225f915e00e38612ab9c06ba17d8738eff5136783ca8c449784e4
║  0c23e1ffeefc67a713b56b42cfb7fda83ead6f8395e4f0ef61a1b0e6dcf30e28d9b64288b775600464c2546fdae0873795445a034fe97cfd2191ef2ed86ccb83
║  0f6e0aee9477f36fbdc3150b4857a1193dc3bb00e665229b812c772181931880c501d96928ee1a235fe3f28e0fbcfff87dc91e63a3494312a8bb3ee73a3a06fa
║  dc83ec58753134bd60ee6b92d157fdc581313e711c5b6213473f7a5b989c5d1492b0db81fc35fe5d048a1b4773a9129062778cc9d54c580c7defd19a70d8a17b
║  5d6bed96891e7d726149de34fb52a2b1a3e64046ca71700e131705f9ea72fa05885aa58ff22e87d3155c623db7673b3681804c8ed09271314fadc310c67d58f2
║  00248315aa9b78ebd947deb012bfe63ce58cbfd14bf78b09c58c684d918c7c39867c03069a3753148ab2c0ef47a6688dcff45df7b85b8543a08de6bb68fb61cc
║  3704d95b461ec80f63102c3d13f9f1b75f19090aa23b6a2b4abd5806e1f658f90079f13bb2f6a004bda50b6c88c594b77d3065ce3a41ac9970df86dc50a0af60
║  f430d1257874096ddeefb6c570170c24de22f36932d7453b70e7fd7cb5a218fd69bb098936ae1e59670db8be3b9f515357953f56e1db2143d31cae501ba7d93b
║  fa9ff7eaad75c950b88568885879ea778506a708268fe813ce717eb95a65c4447758cce223a152ec195b300a999ef78b98ee92789479cb7790ce2b810ec9320f
║  f39b88baa707e7f2d60f1d2113ef35ad447eed71f3043d2bd16b9c783d76af7fe6a668083140154f02627f0f73f5c6db250ee907bc14fce308c9fdc005b0fdda
║  3def1e1a742e0866eec3685a141e4afe6382e769968e495c1569a259564cf62eaea4249bb12fcb27c5735c1387f045c0f9303c0d90f44b3ee991ecac63fbf3cf
║  42f46f46dbfe189b0f4d04ac86d17435e4696b17ade9c9f8e0dfa1df1307e2ffa1476a389dbfad120b3406d00af66787b3ff17545bcb2dd0d56ef9f065033bb9
║  675b8084c69f955a46570faa83dc68fc46e667b979238055117a76ef7ed1100a6cc12a66ea44747cd3fbdb1dcbc15dc6f0d81e48747e94c454ae630380e6b997
║  a13e1cc07a5637de575c92ca36d4ef4d6c9e53241ad2dff35aa771edf9a5d616118503110a9d7c9753451addce3dbf48537d8e1a366db9cf69bd92f69339f47e
║  1fba991b4770de7cc26e88927a42964913cabe61aa52edbd01719611beffed2060b60b08b9703b1e001b17539ab9fccccb2c531ffdda3929500c7ad38908e3f4
║  d9c9f03cba9b859b0d87fc2e8907e14a1a46f019022b7654097cb1a5e392a8c129a63956dff7c70cb427ca1c035b0eef27973d8d7bb671581257772f15bfe1fe
║  bb554545a7f93854487689c3d294a1afc97bb5b95a0289b21b89a72f94d0c9bf5d3967d203e36278fd1c61bb1be838bd6354bf6276a877605b16ff6866281c2e
║  17626ccd3bbd23662cd75bef70f15f39447a6e20caea81331e27281cf3e223697038c65c45ddd10da94a1b1b64629e78f5ac9102790543daf90163d84c7b9038
║  5faf6223fa7149cf0c200202daebac1ee874c38fe5730ae7802ee43cac00f6ab36fc2219a971976ebb7b6ec670350aa520ff6d7a28eb07fb394a94bededb4111
║  cac209dfa751b6546ba2091d69b7cbe35e6513d3c803a50bec12858d48b813db967b284f617e9f44e9acbf86bb070d053ed6d7b0c48620df3aa87ce6923511ba
║  a2251f4fb8cbe65c610e087d0247b27d7d13310dadc49c1d65cfaef3b2dd13768e43ded3e750c38c9ed8f33553e9ecf9bb4ce2dbb4fab0cef6be0512716186b3
║  ef337ae3d6cad4d6ff68f2d276591ef94c385cf780a7d85ee8d994c3b1716fbdea41db45ef2e425e966449b8253b73ddd2a7dbca44ab055379b39a0de5e2688a
║  a5613671b74e542f4cd63982ae26e2e259f72eb5e35dec6ed3200bc0ac5030698755f656d2d5c9aa2d0c2a483df4e4ecbbdd928cf8c57f37ed7a40a3920103da
║  d88597fad963667b2e4eeacac0e7b95b71da7b9fea57a4d81a83dee11bd02d9e11ca23fd6294331d421f8811e59b5eb2cf07ead2a45625dd59fe9e3c6415e7ae
║  309f1f83dcda011ea14a99321000ac1f8998d66dd7105a069ac74976c2666c98c96f570ded6f78984ffd3bc2a78149f49861a09fd4ad8073f21fca07f8f5103c
║  215bcf4f2b22fe816c7ebf3ab4cca29b08c1fe4dd3de84a87e427850dae2ef5f2b7b9650c53715b2bff523e499ccdf955e19dba500db46101cd00de045bddcb7
║  f2b036783dc97593a9f82f1826f4dccc01dc6131e231cfd53e02e7e6fc3183c8fd346f343f340594e9f0176e4ef870931da8756c209c2d72ad8b5d67f477a61f
║  46393c94382f0b097cfbffd2f0d37b7b49cc5feb4bad098b508f3ccec48936106159b2230edb8ab247e0e468a2379f41db3eb8bb51feeb9a21b4697212227245
║  c423738e7d76141b67d6c63cb300617eb2d79d81ef044eefc1f53daf1b7e87d57c1185dd1466935a47cfce0fac1a1a99a77a4bf28a4a7f2bb1eb33c851823135
║  e7bf82120fa0c6a014b0d7683c33198b5434c7c9b7f8a727df4f6004219e31df79bd3c50aa3122392820f3074dfbcd321a25ef1adc75debcce591d2dda7a5625
║  0a7a5867124612dd5a6b5ed746e6a51470a4d41283d0a8fa58510e50f22ab74805fd68f17a1378c0c48395825f63177ef26e60ab2c653af2fac025b741054bef
║  6b74f65d686ff3aa704b975719f73f5c4d0b5fb4dda123733450077cc78c7539c24799d83cf0a46cab38a2b850e4663dc2ae73c53a30a3bd20579f67ed3a1a88
║  1f14768da2e878564db04770dcef2089cbb87da78216c4ec6aba9515f411781c62e3397694009406109397c0295d58c31cd44c8321c962bd0fd44ab1bdcb099c
║  ebad6b35fe61a127b7e5692ff258534e7f25d4811d2419c93caea406e2765d73497c90ff3658553d331463041f37a5e93a54823741f6c81e9f0e4a2efddc859e
║  e706a9818cecfdfd88e2ae7ca3236c51c008c73dfd371e098c243fc830e70c7ff9d782aaf79a00f737844bf4e845d5b5a71c5ddafd29fe6efa5a7a93110d8362
║  814c987db995a24847e22ef4dc5138c61891fb5f38edc913995bc1d6209e366b677c9689815ee236a32003b97f2cfdf84b021669d68533d9f970eb0c7390597e
║  1140447c382c2bd76c9ff8b0551a10a85c409eefebf4990cd2a0e61027f494043da8d7fb80e1ea3cea861754a9c30c7c8ac6f2f535b8856e77490e3dbc65b25a
║  03be25d6d3176884b208ca445d3a038bca164b082986b614b544e62f330e1e4b1a7a7857bc070cfcba346616417826fb79fcb5107fad64017b49d871b4b3554a
║  adf83cadf034c8aeb1d5d6c2bfe811924142fcb44dba11651b78a8a7733ae42b40b7bd9b9a6b339f2b675e7d4c84a1ef9dc2e77a88bbc4358aead33e74c77bcc
║  32a8781e0da4f5db53f829b4789d9b6fb6a52c43682c4fe517e834f166fd38690ed7863116750843010c642527cc26ae58381d0dbbbc9e7fcc23239b36bc9208
║  37307169056edd88d1d77ac24105a558c6871b2f0f0944b8f9eee14f86b711261ed35ba5ec9b93b2ede98c8df01adf12c281236fc46f88d753f98c2a4cca0d57
║  073ae7db6d11b4531c32902bf2769b6b8eef108c7df959ee5882a321b7aeaa0b36bf6f62279d1d405fa5f4c23ce614f4af868aefa7c9808ba028bc88b4fd3fa9
║  999535eef0aaba23eba455dec96c14db63352e231b8674c5295e73e48ac40d69823e5716391786e7f8d176bbeddb76bbc81e6d060b08b8d41d3ea356094195f4
║  887d42eedeb721a145d5a797d710fb3168eff80bb368b232c7c89685c4dd027b8a7c761efce9381f8268a4c537839eced8be13db0458ada79058ac4ef537af0a
║  e162550bb2874fdfacd3842b8942f4d5d2ae19f9fadfbb88fda10a1d909e272293513f4b6d8865e768fe6c0eee42511010d57fa89f44b89ba36b51c95ea026d1
║  5f073b096a1e139f1e001e74464c39732ff8cf8276df0e9053aca30539f24ecb272a64558e204aa246131dee524f1efca5a86e230ae557b14aae2e54fa97829d
║  600302e8c933c70035d044c700c2df0068430b5d730c003592aef78914d864ccc421e0d0f1165d825d9724c57664861d51884167c55ad6eee0943b373f93f120
║  816b34063742d8390575b5c401c5009b2151adcb5d9e311188e3793794b7be877e9c6e4322b8b119ffa8803ff11eee7d0aa62d188962c1d803a4a1b9968c2c96
║  2c7fa464e2a98ba00dcaea4c13eff0b6e359707041eff199e23783bffd5ac5d2024074e9080d0bf138e76ce61026775e57c872256fc761f671adc5df2ec1edab
║  2c3b617a7c8a9ab8d45d5e8cca040f32334151bcd3ec777e9aabc2052442546c6d94ceec0717515a66828d9496ec050f224c757bc8e905131a277fadbddeed00
║  0000000000000000000000090d161b242e363f
╚═══ 1 ═══╝
*)
