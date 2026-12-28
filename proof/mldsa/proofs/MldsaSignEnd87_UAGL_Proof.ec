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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  29065770f85e9be87d9b414703c748b15f5f4c54ec025cc167f1cf9ac05b63f7e2e7bf3c9324799cce2ae0493e3325e2e770f11bff550670f4f8d3e354c52400
║
║  4e5b7a2009754310dbccbebd51b949ce624bfc9708d1d1371c3ec923755b9d01573452ee3f3509cc064f5d46f01fa215a5fed44eab77c19f6caab07845bff9c9
║  97494ab5d9890c5add6acfcb17994c6eb42f0aed4d97a195ec5286f74078157709a76e132ece39fbf23eab555c18f457d87d4f9bf5c99cbd7d75d7ee9bc03f98
║  bee08d28d44454e6cb3cb042a414de9fd53713a648b2f3da52b7f4281847900fffbec01ba5beadd198d0202065fbbd8638caf12ec60f98bec0a57ae8ec8e4b64
║  c386975e737d7fe6a55a63e7f62db4192b010de40ff3e5da077c0baf6015ad2076bf026334468d6e35fd8b4b4852d6808e739e53c6ee263171ab962dd3bd1731
║  013a9eecf66b939efefbecd35f81ccf26355d2d8080c8a355b0f9f274247860b86ba05993a747d93de6a07de83f176f29af8fb7b9d1e183e9e3f6ad6d3f9bca2
║  533cc46d66a21cb0c2598e6fc07ed6dff510f01e7c508502b6f92a1681cdabc13ed363c996e8c924078dcc01c9a654ac2f790694f674f2230d70e84d0064c614
║  52d8de5cf14e83ba5c2d3a95927a94dcdc41ae2a992c9ad49ac4158bb6349939bd2f1ee24382578b63899b495bc95a3c23bfd61a38dedeb8ef62fda2da98796c
║  a80c3f66dbefbe464945344689a96ce9454279c6ec59ca7c309d4fc20c9ffc9d6541548abc56af5fdaf5f34b9a5f79d6163dfb0d2c270363c0b6b65cd2ea8a60
║  4cd54c3b995c7f828743fbe82f70f5f30c8dc14cf65484a8f3c9c13f4f3241684bdd9e31f156a2535e953593853729bd95a1569058dbc637d16290c5d20b9c2f
║  8b27f861ee6d2cbaa6b3c4f9c883c972239b38cfed3bb84281589378ada2999a81f2711043a97559f959efe055969c896a60e1ded5a3b3c2899a0ae7c7b08b3f
║  de9e1d4258a1a53d884e818abe992c6aa910f873bda6b508dd08d6c77b145e9b436fe36010727cc18481969530fc5e6d7352a46f649781637ef8e38b0b4ccce8
║  54e63212e2b069375dec6553706044dcc2621a5271b99dc02bc6caab4c77cfabe9886da5f3f738f88c15ee35707f00ca3289b9b68911b9050e20c3dbeea5ef67
║  eda48bf5d501a4461b68af9aa01bfb78160c073853b2aaa8ec063a26d9173a6f11187961e8a641e0c5bcdb6eb096b3b5ee90e4292b7773719f35f52460b58204
║  2738dc39bf558b0ff524024af2d343c1664dbcf895bd4f11640c9bc4391b905b9c40eb95276ce0ae71f75084942c7e38c5056f4548d30779cd89756f0bbb1444
║  8ede64b5528c68c87df590bcc799d488e1dd5c5de5f4075aee2fe5b19730fcc26c67c6cbe600dba99f685dc913de3b1b52d139fc42559de97bec8d11dec7e3c7
║  c27808f66aec912097bd3279033abe99934df6f7127334b30cf8a91aa8d963aa6f3882c638f073cfeeb9a5daa7fd0a9c48e6e87da1d853b0957a14e9a67d65e9
║  ac1a7caf13433446d1e728aac17e90b740c59127773e34109ddbf8e53d9743339f08758c86ea3ba4cb2abd1836db5f8e478310a173e7da0189035d0a200ae993
║  c04ccc7d1fcc448d509d19a9527b15376b5a0f044ae1c10d473fe354d009f9e8b22ec9fff8e7ce5aad46b9162bbfe21def03a081314d5b405bf13f0ad3021d23
║  37bb69c5d5b4d26b8a40588c5cbd143e51294c06e0af48f037d6748013e4b99932f437ebc440cb0f42330a0358b45d42f2000c5a6a5bc74dfbf33656a21d1934
║  e14543393f90da0bca7b01be33b4fc54bedf040fffaee79c3eba0b02ab228a762e758ea538e5ec958f1bd0460d7f26e3cd6bd00a3bde311e1983f095a79c595b
║  a8da6dc5337d9e6c1d78300fab7937feafdae69b8dc4dbe069781a7d0aaaed60ae3f8427ad0f74a901fe689b5717b0f71dbec26e862f2e64e315b13fda7feee0
║  6817080aa9fab1f79e3b11afcd16d8aab356d3620c7a0bbf98bac67193e89d57ddb75a5546d54868672f8eb87b9bf01ab1a3c7f7947ef70eb9c63e2a6f046d01
║  6382d860d67697da4899b07db329618f591f447eeb9ed28543b22e09a9d607ca33ade7fd23aaa6316d5fd3108ea5cd1f52e206ef9bee959167da3958bbc883f6
║  1e7cdc2b5646e197cf3dd8de6703182957affcf41bee6a8367770ab1ccb861e525cd652bdc5ac9c3e1d89f06ab6226685c9ef3f65cf415ca16cdeb80e8a2e387
║  18a59f7631341761292f9811812da94ac7551023bffffca068eb341afb16787af49bba2ea3a173db0f724a859643da35b01537f3abca503cb98ff4cb145b512d
║  2e4beb01f0288322696669d24dca98d0d164c1dc42311e6be21cece486b84af86a87fa4074e4b188424c6947eba2f67b4a4270d63c6fd3ee565e4bb43b46f1ce
║  1dd2f7a893769209e8ea3a5423e6de0b0c12c2f132541a3f81cf1a46964891477940063cc5bb778f999f780b479cc81ef5757cc7b177306c42932ae53582eb27
║  6036619f8f4c21c70137f13c255e2444f19b8d1ddec3aaeb81db00f37174945df13251d1bfba6b8b7f510dfc9592074c17b24aa93f5ded6beb9d0afc64b542f9
║  01d5511c3b29c69577f78fb4d2f9e68ee8d0586da7bfde79889092af6284bce8594778d320b38123a27892f6fb5eac3f274535bb749d25cea184d46b975888f3
║  2ebdf69ea7e76e6525e02cf80a8ad7108247f72868a73cb1191f03d37b876438097285bab5e6888e32c88a3853c91e567ce07e2e32fe8ea72cbda553a5b0e7ce
║  64c85136e20dfee900f838eaa537e676d1c38d48ab9a75aebf95b29f97a8e5fa675255b0c1493ed976642e0c236486ff566674c6e1f40ba309cd9d2fb2182ccb
║  2797256d987b9bc5e60292e446873f93906f98c5a047ca069abb2ed4f1bd08e3a55d5f552a1085ad24c54df11fc37eb066ce39c2427d5d9d7057921aa28be06b
║  cb3f387d60f5807e3e385c5a92b1bcb27b05c7dadd043088977cc96e32aa1b5a148cd51f7310563ae0d69335b06bc4766f1d3cfb1eb1d84f2775bfefa606f6b0
║  2a804616bb1e4e51e9c3bf1aefd4a81f86ffab9970c4dc0f5721a7c3e3475ae7bf22705a25b9b66dd74d4836c6d4efa7b3045ab7df476b371ec6bba89784e168
║  e75aa6719f94e79dcf50753871837268297f9ca292e75969906e005198a80b0221f8bceff02432cbd4524364f64abda7cd944d2baa27c427e630957163481f09
║  b2373c4d2eb11074a2c4e98b691c962994643b0de4f67ac1edb6097883a408c57814d57297bab1c3e5a104661a9a0d42a5451bbff12271cf4f864909ee505054
║  b2458a918f2106b257e3111688090fd789146ca9831a0a22a6b7e264dd1aea349f7d19a0c0841bf71b14a11e7f1137494437b9bbeb02700ec64f78b8e7e91836
║  54bfb4a6e402466a72c3abc015611c784cea780bed3ff2812cca69701822fdca29a27e05fbd9eb79547dfe1db6e02798910e6b720a4a09a15ea645100cc1079f
║  b79e6f5fd02fd93a385b7362fe64aad29ae11ca66f2bba4f7064e7a48e09e5d08ae324780f382ab537f375124b204c3f2f928e615f909fdc8c5f980f4d3a5782
║  f219f7818da7d29135bca2646388f1342a0bd52ba31fe5faa7a632cc7125eb8222113a9e8254c39e87fd852367952cdc5a92dab6256665fcdc381512d61330cd
║  bf17467033721a888672755c5815574119c92eb7783ec0a2fd75404e911804725793a9457fc7312d1919bd5baad13993d3ac9177c4e26f01bb059bedf7818c91
║  d5d993b49cf93fefec86ea9b19e2ef9d0e920f06e106c149daf1475b393d3e49185491a9f67d6a69750e000a72124c69f009065bfb574dfba98a77c742408252
║  3d82969928f32f8c4fb1e9c5850e29c96b618ea4507265b41ae474911d9ac0f2154aa4f2351e6d5682b4d42b3a4e4bde7451324d6045931800c9798397f7e09d
║  8b198ca7ed90f4a2eb1fb3acdee3286108bcaa97907c34753a70a0e937754752fd0fb696423d053f713dc69fa5728afe0fd150c935d59e61f6699d3e181316cb
║  6be8589d1375d6a66a3ba73bbb59f943294c95f86ce4639594b10daadc36e473e0e2a6a66529611c41cc75f00ab6e6b17bdc91b79696f03de8b506402a92710e
║  69280727c05ff0bce1680546a4ebad62401dd2b8232d73fcd889c5c9de12d7dfe19d131178b992016880b910c917da33b7b8628c5556bea2aef79bb908ee210c
║  30c62f36843a44e55c71f523fbe4272b95cc1f811cb0dd2c6b3f1cae58713306618ce01eef1e7c6ed67352f5f5f00d6b9b4b6b7b3c6cb1671fe0f7e62e291686
║  488f032458c52548b57d782b4eb12e6449ca058012f42376f58eff734ec888060fb8c377b70c68e3c53a98049c8c41ec1d37cbdfedab96d49b73f91fd1abd900
║  9f0c15e3432974b94b74931f0f8ed60a4e471938cb2375f98ccf7c4b5cf93a1bf74d3b22e01afbe7b19c24f1b9fdafdb03bd49dd36e48f413bf3c62a75da6d7a
║  bb0fd11755ea97fe429b7dc6df3fad0f3cbfbaa27235f8c9fecf11f03a61e305f1a0fbf4a31ba02ba1b08831823ce1c2d9021261f2ce956e005177a73554ac49
║  01248f04c6ddd691341eb34e96625e2c2f2d51b1710995c5e67c4c0dcb1195a1278f3f4466652cde269292c3de99d59ea40eafeb410591c6fddb8face6a9933f
║  a72106b5545f1e9fa22bc6ba6e657d6a9ff9be4b4563e3d39af83429fa63c5e4818b9589d9db6ac17df100a90c6ebf6091331b14efd79fa1f7d7ddcaabe8331f
║  d747adaa24ede725291d4c9da8e1e93d5799533e67c292bab646ea1ab30d11232c10432c4ded98e98143f1f7ee6c8173a22e1939fc5bac49e230d299f8858b3b
║  1c1620a423f9594c8df69d1917164dc6244c4033334b7a6a4bbb72382d3bae36fa9d56a5ba1a485020f9d629fd4fe89b89c8c14b53421b62864ec9c846a597f9
║  9a21b22db00499ea59e90fc0d09cbbda4f09a752a0b2610a3704fa9a705a6eeeaec6a20aebff35a4d08698a8233875951c7edc2fb7e6e692fec71ee414654577
║  2da154d80f623fb1859161c869a8c51e00b3a3de89ef38d6468d3956013bda259686e569658cbf9d11357a3a4d433f1a6c9290c813c87fbc3d5ec709f7c5f619
║  dacd6ea3f2fd247dd3ffd898429f182b0d2221eb44ee41895097b3b7ded8ab8fb97754d9f0c8841627a1e98c749d7fa73342774914ceb24f7b96827aea9dfe04
║  fb94f760a1794243204b2341b327a627dd6b9335620a473fee31214a453f62f9c8a29d138221bf8d5a71d030e5921be71fe8583b8e8d13a03e0de3f4bc6db80e
║  1be725950995d5d35ca13c5740789ce485d72d57016cdb1f536343ae2b920e309180a3aef5ae10c231306020fffacf16eaa71fbd1416ac57110d3143b39c219a
║  2a5c9aa7986e6182bd072e7ac619be935741d622a9ef105b604ef687d90ce4f4979c512958d7ea420f99a1bf46ed739c4cba538027b7e41361cd55e67c9cdd48
║  1cd593d628ff658e2bec9ccc78c882329f73c99914808b99e9b345495bf09ea95150fa0a97a08e11f4c7e625759e1870c900a027457059b44f5efa644873e474
║  f5cfe530119cee1ed16a46fd94f66b6082bb6395d05ce9ced959bc43a16aacda313a185487ef5498b111b92233962ebbdaef5c5fafcc6b73f3ca7ac97195fdce
║  2a8136af582643e8973993d0946605401f5ffa9b83c193a328096befc0f5eb34e3d5a97bccbadddeac813cbc95701f81cd1774a4855642b1af8adb9d2bdfa920
║  1d9f94101e1ca97442953f94685b64b38a93beb6f95d5fd4abee5affb3384b111fd135280d2037fbee59b7f2a61886353faa33c37f6696a3610730d5416adc8a
║  8f263e4e14144b6dc15b9228e53f596428cb7ba577a206a6c8c12e6701f29524fd3d327b499bf04d555175f8acf1c427c2c7260b3c52a5bcbf836a9c826ca046
║  e406d095c523a043157875673b4a8f3650cf70e464a43a5c7ae95ff7bfe2e1c51dfcdcf251142fc7ebb3a7fb8cd6c21b49c08fcbafb4af104e020cbc9dac10ba
║  66223d7c7947abe8ca62fa425b343359f2d613016acd26fb3e67a40cf98a5ed2e395c291825d757b8eda51587d19324e1879425d95a1b9df608b0152ae3995d2
║  c6ade9959130176ac35c1065d213d8788f54a8889550fa98533f93723b10f2db8b1981e1b4b3036dca7e44c07e6ff352d2a893a29cfbcb0023d8c9f1c1669889
║  88ac65defdb336e28ebd920a01b3ac69e46c7213888c5ac6ec6781817d2f4191b5eefb1c408c3b8d5a5eb1e1b6b0081ad4ca1f84828dafd8ddfbd7b4d36b9683
║  08ab420f2c372751b5cb350d2eed4436dfd9a2907d7c76d4f0a22b25d4ac190ebe1b4e34a4c1813b603eeba32cb7cb6ee8904aae9409e7bed60b49639f78f5f8
║  3a7287161008872fab0dc3cf4f1bb9d8cdfc62de84bfd91cf4f861511c4042039d049a2d04253dded075fdcdf37bbd6e528801ee5b7c9b46fcef79bb7fd7ebbc
║  0327426dbcd3f0fc11214b75dd3347b8c2111618506c7a8e97bed9e30001c5ef02181f4d4f5f929ca2a3b9e4e60a212a2c686d7c12454a707991a7c7dcf50000
║  0000000000000000000000080d111c202d343e
╚═══ 1 ═══╝
*)
