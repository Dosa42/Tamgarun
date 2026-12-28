(*
UAGL ─ MldsaSignEnd65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignEnd65_UAGL_Proof.ec ◇
║  kapsam ─ 16579 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  04f3c128b6e3d4555f3bf450c78a9957e4af047f3a1ecc1c083b519ddc11bac434a3c11b6d68245f40fe8646ba3d3841dd40ac0948808cfec830a7c472900303
║
║  009469d8606b8fe137cee7e4ea81bed99275973f14fbb724923a7c339f8141a90149f9fa9dab7b0d612242d37c077306ed2e8195e9b078974f189a52df9953e2
║  6fba6975465ede6aa635d57f6ddb3c17e8ae9e36e8e258d10bc2a18eaff9ebab7c3a079c7818e4f5aaa7eed1f34be3c26497934947bbbacf759aed9f2fa2bec5
║  7a111caa0b9277415103d114cd20150a57bc06cec9d2231cc6ea59a3118017d304b6be3af2dabe3b529b49890457c74f14027437d9df1957d22f4ae529f044da
║  9fed6a7b8e50098eb702bae846b96c90878449e777cb0dbd2108fb1e065fb5d6641e5df758a90d497b4395548a30852f51dc9e9c98ac4a3d20d545e3a01cd1cc
║  b52b725e1a0f171111b8590f16365113684a5ef43c3a705afd1d1573f20aa189aa01e98ace45a5de87128d3161a53983abd854d89898304cd9917f19399eb213
║  23fb52a97fc3e70793b951b03b4d95a63d60ed730cc2915c693dc0d0e9dc77a6825ec4326d11d750645a713a3237e6228ac3823831ad670b522380cd1c527326
║  f013afb05a80b6fb33e0cb23c63f378febf0eff8f8a03d39c838e9093e65890a331a8c8f8506b91749e47fe4926ae5c5e1b86ff67e91d8cdda049db22305892b
║  b4f7d6455ef0042d6fb2d8c777ea4b7a72a0166aa885e4d2d31dc4493922448c74f452b01867aee71a66d9637e0d0f00b68c8f915de674bb033b2b74aed16471
║  1b64f16a85ff360ad94af69fb76451ee00e18a35fd1e2b55510858e7c740c024b4c30d109ea9a166d126eefa619ea6f81880defac1d18825c1ced0b3c89dc8bb
║  50c582ffcca6477056847b0933420a7d08b1754000c608f00aa61e74fe111eb2be3276434cc105d94a828f2796247feb6ed603fb825f1b9b5b0906ed353c4b4f
║  72e48750510d50855b73e2b737b512a7de3e55aa169587fa6afe8c4ce746c61996132aadecbeab09a2150e9be51d92f0a2998312520c051aba86df7d1bfd1ded
║  307b518c3a29d2c37b6570710c030af81f6b6dff118605f9ddf0498421b2a66ee27ab3fbfc131fa04659597fc8b528c676e8b215dc23eb00e2e6980fb9c1a484
║  3399eefc6e6307e7626d6edea846e5f20fd171af7092fca22a0dddceaae44d7d5678eab5ac300a16ccf2e6a7448fc983cd2d8ebc37412148e2ec5db0d57fca20
║  5bd67ea764c0fa599100e032d2b82351b1229b0105997bdad4d97d2816a82aa532ffc72ef02c1bb3542849e1ec47996d9a8fe5863d2f641bcbcc5ba3668d9e88
║  5f0339d1e3e72177d4dbf79cff2968250f350c60d7ca131f955be2bd54483e61b8b4856952420663a152bf46a0a28fc56c6454524e531d0ecd2c2eceb646d3d9
║  b6a84e185d03f5b407514b99eda103f230753ec092cf6dbf38a2f39b6bd0d2dfc6fa7d97d509259e30c443dec11f2b7bdc5ff1692dfac704fc25a6156c6d34b5
║  cb621143708b70877d75978c99ef86b4cbc4c3f73d6ce306c3d0cf23ff5daf6b9fe608759e612bbde2b22ffa693985a851a0f92163af8870f6b752566ae41cdf
║  b8b48bef6e3a28672d119330fd8366c63ab331404f42aa3cb9406d2d24e1b65e318891351ab93289fe05597641359b92d92ece4f4016564b458fc27125c30c3b
║  656e02aaf57c713717f80c77707b231638970c0c210d3ca4918a9649052a565e9cbf5401344ff3deb8448e2da82d907047b853be1f987d42a9a437756c17a4e7
║  ff6e91d3b90052e780288a6c28a58f6284faa012233f88a100c08db39a5e0a8bcc688d6b160badb3c9989ff9fa57ba28200c1c0175fb2e705e5f50d8720d88e0
║  2e22f72e5488a02973fa0df0a2b3283a60f8fca1f5b0fd9ce67d4204d107c211af238cd462774393160fe43f8b967185ea1c23093d746d9128cc051f5338f164
║  396742ffcec8570a9ba9127e0230603c53083cd9922572ca60aaa56414d9a3932a9be85320ec06efaad9d10b6a3781c0cdcff54af553bf4bfcb9c2fc4302caff
║  2da8a76826184f7b500568dace39b52160f61b44e1ab25f5ef4568d3afb4948fade18433e37908f0bca80ac35019185a22ed73b635c3c0c8a392208c498d8a8b
║  76ac27d88a76ab2bceed79d1d95f074851a74f43c969acc5524db9bb53ca8ea1e424718561955b273355cbaead85951bef4d8a69123db81304d47815ea984924
║  7b67038a24f9649e3b622b354173ee3203277a5e4efa1f6f185e2c5f686a0d214e31fc346202dd8ec47cb6b38c9d94411aa952e6b34761640a140f6a41affffa
║  753928a32dd7ecac3db2487608b2744f47a884ecaed8f9327c5f99097105460f6b89e996c6caa2ca2cfb433c3f62f639e65a1422c70a99835bf4f3e61b2abf59
║  d87cc2700c178810e877e11fa03d619845f2fed2b47ac94f82a26d77ad6661a3e6951a80262ab9b492c2af9f0b11a405fee385d33e2ca4f86cde74494881cadf
║  005a09c23adf4331082be73b93ec0097a23bf6857e06d386a20ecb1963eabe0c0260111dd0995278111304bea4de85ebc60a5a7489e6f818239269c2f10a765e
║  b376990398ec0c435602779af7cf970d1eac9f3e28082fb94bf2abbe97c292656a14b7dca404e6007f4e705a67a1cdb071566f2d409973f5bc629baafb1ab77e
║  98432a0c4b05849a3657eacf3c1b84904ded6f50c59122c581f642481ce420cf30d1637acc1c2c287921887f37578ccb8c8eab4511da0af83f34a2f54a1e870f
║  3dfb95f89cacfeac39a3ba61beebeaf559eaa535ab705b5d02e48fc1b4b5bec6af91c291fb304f872e0b342e8e107bcedc49a6356c42675333c158d71004bbc5
║  7c02e2bacb97369ff3b05d69bf01c17ae47d48292b7e103b7a3d9f99b94a75e9a82113c065907b91e9e824447dca0ff6be00fc23a64a0cd8e11d5e5b998ebb2e
║  666cfe93188d692dc270e7082516d53d4a3e379ae52eddd19e6b39676631a087e7cc048deb28159928585a7f7c3c264a3cb74a119b8096a419d44e0d5c306b6e
║  890bcd048dfb3dc3790338a0874578a2f833201216f45d8a8bec110b40c7c680d318e13b9108cf31b61e3e97ed8fc768a33c5a05f926d68ac3b3073b7b5f207b
║  a04758501f7ac3910b72bf2df379cd25ce87ee0d082d43480c435314b290653057e3672778c70287b6433a5835a03a59b03efe9507f4c7659fd4a2cd20e6aa81
║  93f0f26b6a103e2f4b706fd3f2210aaa8a3b52002615c1e31bb9653fe5ae36abfe6b06985b29171626b9b67726dd478dbf1186e3cf9dbec6890772c0a99acc6b
║  c30c766e03b0f996d046c55745a6ed696ff953cf9dc6c03b2dc920817db72c321a8a25fde5b51f945088aae0925331f581c62ca3b00afb602de6425ac4312466
║  ad1f26ef75b9fe640667932b76efe25961a820afc7e8ecd8224c9e024bec7a0cc6d4b18e2b686677c17857a97000827459d51d206f67c8bd81f5c845ec55bdb4
║  42f235c20f67d4c1dde3649916c63fdaf7647c85ab03f2f5bb6ba71d73b86646ef26288a80c637bc4e5e81e81473760acb3c2b721982a6654131901448c3bcb0
║  a8464ba5a4942662a56277b803ab16d68fa8bd90bf9f6776ca7bb5c9e74a6ed29f4109481f0bad8fc06da07da284c0bd3902bae882e1f992a078c3c9e1d482c8
║  5b421f9912b8baab56a54bbec656b38be2c42bc115df8c5435fb8203439498da6f9fe47236ed177ff20bc63631a5cbaedf882ed628433e4500e1cee26e5fc122
║  49958f470688fb7893c4fe058a5401c1bc6f1d7bfebe632986518c5d2d5d84469fd20f48d1f45c29c9bd24e1e1d7f98e07f90c6cd6ca494ff851f096882c523f
║  70a6a8cff1939ab5c79ca0f9318e90d9bd282a622c82fb56d823548436e971546f4c4c516f8d232111e463bd444b167067f16bb966abff819e23bcf86ed5ef6a
║  aac0e164d06377cccae2d1eda494c2e0ac5d46f6ca430b2a29c6ad17cf68ea4cf87a2663761349fe8b410b7adaf90c3df5ecf8936376aebecfd81f837c6c6cfc
║  4af70e7ebfa7da79fbaa9cf19a75a5d325acf9f570dace037a8d42c9989fef77c0e766270b836c7afcea891cacbc6441919d319417b2152b7e9280b6c32efc3d
║  f0923075506ce8f10ef453be2b039b516ac7e7300c16c24c5da12548b92994834126609e3868a1f440e6d5504bf0154584744c0e4a6d5fc3fa46bc49bb235584
║  7cf58e475b93b862ef7c520f41f8c974911cce215dba5628fa0018c920b7d60d4bf36fb796c553da05ade782ae62db751f94945e405f2ad477696ef18bd6e34f
║  b4e22d758f2f484f96802b4717149a07a89e8b43c328fe6cc7c299c0e2c66b243d0a23362b011b4eb29b6791bc1c97c19f7bfc37c828a9e2824645151fcb3505
║  39552ac84f141eb3c3a9345c16102bd4376f2aa21c0c7e2d30348460f1560bc7167dc2d29cb4f19e22809ace8e86dbdcc18ed7ef9d57709ec63ebb33df1f57cd
║  b91241bd65f0662d33530e0361060d0c8a8ddd72e9ab13dde2668736dbddb87db807a29650bf6d2a502d0a85f00f11bfc316e598a2ff5f441d786cdbd1d2fb0a
║  3a8db59e5bf43ee199c57d2f31ade23e359e22b66d7d537e532d90fbfb2a560343d54579dc2b91d45a2d1ee39d52b961d97eed08d889e041c0c3d2bae532a55e
║  dc3b1284a6924636677588b47877d845d6ce4aec867e4121c3120c168797ec14c48a2dcf1d6357483f698b618ba38f5b80801ad6b35de784bbd278285e532ec3
║  ef0cc73f7919870d0ddbca5cdaf32954040601f30ac45176553f275d2c140b5487cc82dab06215c5d042c17cf5d9164857487351526f6dda2e63521c7ca8c007
║  2a42fa0905e280b57d33aee986babcbbcaaf5f42ce3e978ab1d257648bc5e83c09eea1f53c52a6a94876e818313e67c5c5e89c2462d88a14a541131a00616042
║  d96845f232e1afe784f8bdb0c626fd3c2bc1a7cd1aa86c00af8e369218b28333fd2dacb980e4f7e8b0be6eac4132e146644d62c16dbb638e66f52047218bd5ce
║  fc69c63442bcfbdec6e81106187f43f9d8aa3bbbca55403684561ec0a6d9b374c61cd299b008beb4f2fafe16647e5c4a21a81e4915633ba9bad0021312ab7a82
║  5acce716e06c49165543726126e34953fe9ec935c0f69a3b44d8c618370b8065d1a83ab370e6bd2bf7826f4f74b8197a984ca11d18a2e8b41c29e20796ca1024
║  2a6dfe3bb45a96072c2698cf97cd87cbbd608f02558dfa59424e42aaa331f0fbf1ad81379884fcab361228e8c2c4ccd59bbdc81f1fbeab734e25b9fec0e862fa
║  42c81d78b46bccaabfc3673780455583ae5243779b7c9c6e6e0243280a5ed2b74fdbcbb6aa2b8fee54cd760d3bb3859ebec32083a373197f0a31262a9f4316b9
║  cd61183343c86db6a8a87248c871260c6450efb0345e069fe11a034c61ed7c213e0f9f153ee183e8aa8421f3dc8b7d5d9d66afe2aedcbef167dcc6eac8aaf123
║  dc2520f421a2cc8886185c7f31a707df41f7e63906771262845100e8dd051d3b6740153701c7546a651d7855d05bb5bcc0f24ee95410e20ee5ff16d9932addcf
║  fdd61f507b46047ace15cc2031c958e5adebacbcecbd4518596fab8ec290f8755eab99442717f736d25ea2630e3e306bd4aa0a571b9a05dc436a9c1ef2fcfeb2
║  51f22058bc6c7a89a0f6bfafcd850ea74dfb2ca9516c89752436781d13775fc013978b5182a38bb3c1b12b25b357fb8366c2f3c39f0dd12e84e410cf1ce3dbe3
║  a3916e65ea1177d37c73af532d9f0a5cd1c1b8102864ea93c4592f3f6dae8a15e3fe150f40755ce679e7cbac16106b4aecba8bbf5c310e50b4e70e20722b9272
║  b0855f468ae97bb5e969f3099d0327b965c182e43c10fcd75419ffe7897ec62e6305a3617964b8d375e076ef0c740fc9ec8862843d39fad6d7052f2a9b68612d
║  261e551de6a8f2c05f50eada941a07ba9fb47f401e218c49036e772f4df84e59258e1a9789c4be3a945f7c5537707941ed9c9eda594d91b2d18d5fd679fb40f9
║  a4be2117f83c8827c952378c6487a9266d5ce0c63e73d61868cf0f7e9699491c0a531734a9e09e0798163767f02689e682a354bad1c454a491676b3d891da477
║  6b98a7497540f4f6d8be407dfc57fc797423971ff345460943fbc3e2594513645a43fa009285d2496ad8fe6137491846270ec6cc84b09c0ed511569df27e0653
║  de9e37f0ac2dc1a7676d0710eb2c7d58806c9f24d9c277853565c7115fb8f10eca04963aada964291ce31dd8b8c2d85f50d38494962ebacca10241d36e1904ec
║  41134766d968d4ee26945c2a8befa70eec1b7fb58a308ba02e4bc8f61761e995f42646b1824e2ee1e73960a1e6d63909f310bd63ad3032d073b1f732601657c7
║  d0725cf67f54c2f7d2cc291cdcd5c9e75de56aaf8c9dbfc2e73c8fbb784c6daee182cdb4551d49e4625ce16b7aeb7d244104186f4c787a85ce5af7ebdf2b2ae1
║  01020607105d788badf35765747dee315056acb0d9ee1112161835606ca4c5edd208273a7d7f91e5f407091923284c5166696b799b9ca1ecf92e363e424f7492
║  b3c5cccd000000000000000a0f162021293944
╚═══ 1 ═══╝
*)
