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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c728a0873541e77d3249c35c2f27f1aa263d63460739e2965da884aadb025e9f8641a9922a566f6f593a371fea728439a786cfd5bfc7c61572244c38b11ed109
║
║  d43f2b369ca668c55ccbf96d00e561f97db9d87e9751e2722d8f6ba01dc02182656acc4dda6886783135336eb101a1ffde395e61fcbae92f0acf9c25121f7f1b
║  e760cce8cd37cb1cfcc008ad17a3c2bd291f65b771ba0d3f1775956e0e3826b990dcf4101296a5bbec36275dfecc29c49ec255dcc8690d3c6d121ba1d8551d5a
║  df5f8591efef1f3462f0e4ef7c5da97f3d7e5b48a2f4627eb7409c8d9b48e45a11e3111fdf471faa7450479c50fdc722b9bba6f306bd90f1817cde360986cd32
║  40893e7727fdd7eb9ca75f7faa77b9a82087927993c77e7f7755e1fd976ce1511095adf68715b9cd66df4c5f5c926c0f7f7d4aa266c29e8d2cc693a24e3ac788
║  299c5cf6996b65ade2760d5b012bcc71c2c87dd393700deea72879945fd7c28a7c232bba898cd2361419caeeb0695db43f4cf44bd4a20fceb8577fb4439419af
║  ab27bab0ccb19708b4336bc2212a37500cfb36550b04f5f96b193e6a74310dfe657c7fe8d26df7191c02d56cfcd498fabefeee4a97aab4695fb08f3cb3a9998c
║  e4bdefd718f13d9b35cfbd1b97f0a78e2360d13018f95aa866274d24de73fab9d2dae88d2a10c00070a6412346e36650f929bb5983d3d93bc59943498a187247
║  0b77dd77461d2c849d61fddf1389bdea2a1e80a2b21672e5ac1b5d6611d32b2b7c1d2531a13897bc8640855b7d75e7da74634f5fa294620b75d15061d4c900c3
║  00f280f5849bee393762862cdb5fd8c48c6fa7320944d11082f82c9d1fcf1e2761d4ddb611d6f408a84e2c1c8fef2d8a6f56510dcd24773ee3f292edf13aed73
║  18c28fa66dbc6509b1ac0d13f82fa7ef3526323e0e1bbd241c763786a5d7a76e850dbde9922d37816c34a16285227c846c25dc107eeed25e97691cfe9bd9fc61
║  2bca595cffa6264d047d63cf22628e7595b80afc2407b1c665a62ebb3a5590e72c9d050cb313de41355607d9a46f105256fd0fd5ba8ca8dec7a551385a93b0df
║  b741935129ff023d615d8b0d2c0833b18f8663e138530c78e0e898006f08ccf3fee7d4d0c63e12eeec61fda7b1552774149c4b95c0d554f4b9540ea0e2937b2f
║  2a3bddf4d9c4c410f7b134eeebfb88700029c908a9ac09494d6784852bcde2cc038fe2423e2897184ae66dc28284fe1d7dc484fbbba98b4fdde1a5e3a272ca0b
║  08a31b3489954e5a6522273107dbf451c10129e97a2a26035702515e88eaeb069aa62c76d55648874c732ed59bba63f9ef4d8488782d5f5956a1bf1ef160c907
║  0924389cf455f250705be2a54a61f85bcbdbd866d7400b5ea4113f52ae876c6c64b927ea4c42b209168ac720ead57f59632c5906dce67d13325ec9f4e0900f6b
║  09d6c9e9d115d60919e3d70b4110dcefb8e76c6e6ff35d6c4f05607b155d903cf840bb3f70113a6cd17ecb3f50d5104d726efaf45c9ade771fd34f4b4abfc7c4
║  7f15bee731cc006198be09d35d2091b483d1aa9aa17eb5e4a945a4b0a56091e3cc313222f21537fafb053940a966ab385fcb4c2b64e4bc91f492c76d076bbd15
║  e02eb78e8c139635c6fdfdb3008e435b0ac652d14f222b769751cc14edfc279600808bf0432c2d9f62c60e2ee78c7247c001f35f87a7c713a1e0120d87dbe0ce
║  95f4591fd2324cb5ccd3e5f343a2cadb2346ef9cc44f01fb9b7b7101e6d7762e6e349d647bede3e21034a7b345a14776fbd4693869121bc35a0363c2b1c09fe9
║  04ca1ca53ea444cb7b52643f630ebf4ba392ca70d7cdbc58f6f1a0381d0417d7ecf8e22f550cde6f801eef89bb72d31da14420bc704e66f628dcb79d56152fce
║  8142ea6323fa862e14ea8e4db5b1e20e56e941a23b2bb7dd0efbaa550f47af24adb4091a7ca0ec4e68c9ff54a0d3043e204670ab5d0c729e08103904688a987c
║  5b449b720903374cd97a91263d229b805509e2d9529dfeab8c384549765c98db1f646b046c7ceb1c543452d4aa207ced7063fff9fcc69ab971804a58886c5670
║  1ab373c6e48664c88af28542cb0e0e2e47d3f8046a065e7ca6b8c8969e0d39e95290ff2c2a2c7ee85a5e2e23303d8ca61d116350b5bf2d51e4b59379640afe2e
║  81312d9f54c2b2e8318a349b94b2c18ae2171b1dfec238f3d512cfba766672b26979e6e4b61216b8f64347cd0d6ada23cb6a1cb05611f0719d82a469bfaeeb49
║  5890faa1b67e4c233d533579ad27c5d216a1efc019df3a4593f985286ffc63bb6fa3760297fd4702ca77a081d0ca87b49c0938e39f7ed970256c9ef522555192
║  307bc71881597d399d7eb6dd67f68b36fad9866fa490a80fd98538348c120067fd79c052f480c6976987d8ffe3895f8e537327a5b1c7d5b54cb52d61590617f7
║  bb299aa4f86d36599797aa44311fe392713cfc5e22df3308cc8258162decb20c04335b448fa3db6a4c0356a42daa68dc86288e4f9c161b85cecd9fe9dd2b64d6
║  d6e03225d3aa531f8a176c6b3547d4f8ef9fa2ee92c141e1392e2602e6031f6fbf3daff10dbd9770dabd6b1fbb4db0c87a62d707572b70cf48a4a09bb2229c62
║  ec7de5673750ec3dd0ca46fd9a7e199ca71ef6c08303e83287a278c6153ffb4ec89c19496dc7b9770c7e47a2a7d18659934cf02ee38bc0242c4920c8067fb902
║  0a533d1218b0ea8bf644db822e6ec5b65411a0b620a0a388c58e479c39431a3d08c12571898b6d435e432952d5a33574cd100386ac6ec248ed6361c3142151ec
║  545dbf5ff1e420acca2e0e7d58954d0a24a400823ea8bb60faa1b466cfc294b41cf0c7b463162b9cc99ed4c0945da80f971ceee2df23c69daa2474034662e1c3
║  1371995f711b5b4e2b17fa5f258df961dbd4685fdf11463f7d4db44ce4c4d6d91438d4fcc4a1f21804420c30902f49978a6671bcaf13e54d828b17a0a9060f13
║  b559f74d5b69ef2e7b6abf02576544709ca9847dfe980dfb4ee72c40251a196f76115b46f595825ec8dfeb20512f354b710fbb6e6434cc6ff43ca40bb820c2a3
║  1b0811135b83637b3fd0d6b9e3983afaf928539b873fa6e5d92b28ca2a8427c1668406f6e15a79f0f3bef055a07dc1cc2cfff1a60e7ac9f434f63fac6493eb40
║  c94636985e902f8389793787bac2774eb55abd34306e732cdf6578276a5c9d882aa3764cb191ae7be2885f079063f5952f28c50c86e81a04a113e63141ef0a56
║  c95c293650327c177159b5d04536510aadf3da27067c58355427ef5bd66572bf5877adba7a36942caf819bbd1e0c9223e723b627ba07d6c3d6daa603e955b82e
║  344b431b7cad3851b9d5792cf1285c0071acbd5cc30925bd705974c15321eacad33d301598efebcbc5168f3d2db5a57c522695cce326aac1300aebfc94d2f199
║  fb6e9a5785c3780321e96197c18f87fe79b3aaf8bfd65fff69beda0dc06ff9403fcff9c3f98fbc712c166febc9dbac25df0fd37f049dee2ccd9f15c51957a482
║  4969d9f431b80765ac12d1cba680e89cb8ec203765623c8b1083bed3739d01a23437f418b35e951381a0c003810ccafe01d9f59efcb7b09c8668dc0b9a709067
║  0e1ee99bc1bc898faf43cf0a8bc6ceee934925318bacb3acd2e71e15130da520a3f1396e0167b4aa45568c38e0829641a5beac2a706e2f1c293d72d2e5734d71
║  a0784f71826b953943623c582abb011fa2a3914e94a7c367327037af105eb76bc72fb117dd74ff43be347db0be2ca920d632865938a2aa0a90100c02f765b448
║  e036c54fc48fcc8805b60f31c9a7465f97562a3f12f173d91c9aa0bfee91e9871234c6a3d451c2da185cabb9e7e51e7650f130e76a3d39ac48fd955912bd668a
║  cf16c92d91f0d98ce5167ad92b04bea38837729b10fc9d0151c0b72fde0fc92da66f20526aa25df562d80cc93e3bd30ed3c4ec68ead0223bc3ae281793700cf9
║  120c86d18901606cdd36c409fc9b828a12027ccf91b14a9ee06a1f19b65fbaec78714136525439dbff2cc5c3b6bb7a8bc539069b830abb676e1f25240912941a
║  a9cb63a040d711047f6c9e41ad0a6ea71ac7a4ba9586de9f041df2bd7e055097a64b37d04b8fa99043aa9b2542faec8eb42778bdb8730029f38293e9213eec0a
║  4ee588a4398c452412c954fb3209598082f1413dfd0c9fe5ab8874bd94ee303b8afaa8b0a8d473e0884c98e663c382cd883c408572904d1461975b45c67c49e5
║  fe6d33e52e00a34e8c1f8c61f5c9e99eaece444348ff7f21391d4f7c9bceb8ef931875ceda9c840578521c247d09a32700bb02c7ccbdfff94ae3f566648beb65
║  d19256194888b73e37e03e014e3f273efe75dbd2749bba5d2567c2c009ebc0f7dc148bd2278e1a927c7384fd5c9b2817bde90d094e58bacf1c69864e23b6f816
║  41a8cd10052e372d7cbfa5457a05870e452fde22ba7152b019090da3a426ac526ccd95ab82e306c0835406915e6ccfc2cee3df205db61e616c53058d2441d835
║  4bd591f28850df9ebbedab7d38b1edc08c6e43c752c24daac39563208e3bafee616fae4ef2e1737243602be0d99505a98226548707fa43c3e4b616cd30960d68
║  53508c5932d863cb950c60fe1191d6cb576bc5c1a6226020fa478c2fff2306540174003d8de1a40362e5b80d697b642bb08e78610e549c10f3ac30221625b360
║  4ab871266a1f81adae7fa78d18a90f3d2bd63a913b5e76e7a62bfe157dc95f72fd6c10ec66d1f5c439dc101822d968c213e9750550aef5686aec51528af137b5
║  555d412f590b2b40a8c1af79cdfe2445836891254f6d8b374137b320f271d485adc2da70b365ed2ec8decf6556d32ea71e8178468ce4ecaf34d5b27838a2e79f
║  54e45dfdd5f15192ed3119ff842cba659910607695912d8f0d07c6e324b23a5bcfd91c1703cef4d4d34258a311379448ce9b640c7e88c206734ff85c7102bfcc
║  11a4e9d15ed5856f6d8e42c8e937d8fd96122485e42ebea89b603e2fa55ade8e3fc602f921ceae1c0f0713938ad563655f91676d038c8d2ece359b713c3af007
║  c50227fef235934e42d02ea87eb94f7bc536b0d63b7d4526d54e485a2d7bda1557a31b28aebe1eebb7778893c56700641246d6ad3928bcfd94cec1847e23a44c
║  1ff1d87587caa1b795e8b05b81cded9c88f3dd333c5493337cb00ed771f702e4e3027bb576688df502bfffcfee85849121ef9774823ec09f766de3b5ea5b353f
║  91f7ff0d3a19dea04fcead46f69ecb110b8c4bcb1821be66be510513d2fc1739c8bc07c8058644052f41421b7e7e19885be42a9ea4a18cf06257ae098ae173fb
║  cdfe4cf4bbd58d54113bbccfc603605d5381a89b0e847a2299a0823884ad7e4969ffa6e42654cab05592241311b04f558d73271358c9456b04e768d1571a42a6
║  673c2c8820ae26c1286c4c15596b352b3caefa5c386cfc1a5dad04c90e0818705a8ae6f723b3a3826c0c1d05767c0fa1866e445d1295bd9a4ea1dc49d4055870
║  fdefde61b8d277ea58cbf47b5a87a4afa75cabaad78853d1c85b4dc98c09671e584d689cdf1114a5a407800eed3348af2826a9b478365cf5cf2f75d3c021c676
║  4b3f1d92b9d24030ba3f3fe12c5c5d56fdd081fb1146a87eb3618b41c6b0201b5552b64af23af9a5ed8d55720861b69ed59c10b997d37515629be82ca3b75d47
║  06567d5ec5a06e3bc39f2c698e965293e7e5eeea8fca8666cc5f2dee5d9f6e575314431021fb70084af8ad95dee5f7345365f69daebd547fd92012810a03013c
║  0ad94f4f5ad41f9b0b089f257781c10bdfc83716a08e9b8d990fab697ed6a7c1d7d312717dd4dd641b7bd4bd263c172c83d649747484d091b9f75d3f92ea29cb
║  7d369187e4a33b320409095d2f024dd563bb927c01d45bdd140bdb03bed7845322f6c122e6f7d4b8ec12bb078c858b0bcabc5e37b8bf385674fb0f93772507ea
║  42b1286f5bb4fee3466a4fa9adb663fa058f57d050fb54a7f14f03651190f29857d812996ce661149472cb478d9d28ce33a0128628753226f2aaff9747a7918f
║  f1a0496ec6da6946b7c8e2857c48d3a1d872b7556ecf012f75ddc9d287ae6915e07e9b92a3827c1c6fd1e403b4a08b81df771700292a758fd5570c26d2879508
║  08730e60b9f8e406e85743b2525149129d8e348740124ef8eac3710a0c8fc8ce8d7409b8164e2619a1d2b95f2aeeaa4a4de90180afe86d3f062ddfc280b067f9
║  ab06916b884c05a751c5413d15662989e8c8b724339515a9cd000419eb7687a20f7c7ea0a11dcb79072ed18678a2581b9a4956262577a8fc8915d9e5ceaa355c
║  a511dfd5c27a6ed6ec81fca8086aa330772c8e0f1f9938e0ad21b3107b38291645028d89f2f796658b439b3bd9f5435c22dce88854f0cbe2107904adc3f03ff5
║  a5f7a4d9cbee129c7ed316a6d0395b71f6506e53bf7093b5b5be085f8dd4636927a18390c50963f72abba665bd2dde3ea3227b6ca292116dd643a58c09f8a766
║  2030414a7c97a8ad1322315171b4c9f1182c354d5875909dcfd12645656972b7ccdd050f11183e405d6374cfe2e9085288dfe72f80acbcc2da113a40777a8b9e
║  c1c4d5000000000000000008101a222e333943
╚═══ 1 ═══╝
*)
