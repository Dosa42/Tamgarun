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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f06d530aef94e00f9371c8d509e501584c03e740d7b3da555ba612c8b7d2e9aa8a7f4e4dead7da6c067e92af69bf6172679be1fbf549db091432aaab0ac57c0d
║
║  deff0c01300f18b21aee1883b684180a541eb93937c3923ba0b61a7d807393b40a4242f150113a630df997dfb5c985c1d9f0ad3f88dad8a16cabcf33033e4a9c
║  7e86a0cde08764295c901e712b04c0437a6892698d987f98dac1a7bfb0ec03c4ab8bdf7327d4f2d71ad4d63f792a0f42082dfafe1d205ba30485019d6abb64a4
║  86cf20becc30607afbf4f7da5659253cdf626eb32e6f2d2340c8f8f87e8a7f8aead8fadb290c3ca4422c7b51bad0ceed56d00a34e1109ca0b51c263c57a389e4
║  80e419cc8392df17216feec8d555a2d6e5526fe16ea32916d38c255bda519945b8a155a1bba82de78b83598b5be241cc1336e452d26ea4cec0535b4607096ff5
║  6edaa6927717beaa5ed17ac62d7c3d8f32a515bf6fe4e900d00a9dbc3ad96281b5c94250b89b8d7ddc4e0a5349345a6481a04404c39300b72edbe8d16f02f736
║  9fcabb8f3f63d36c24da2c717c3adec48330c5ec6d9e6bc40e62e9e73c5011b6a9b028809cf898722d606428767cec89015791f952ac8dae6c6aa8ceaad65bc0
║  fa136fd6f048ba32548911248a94430cc75eea56511d5226d68435b7f0da66f598c00984a1b441fc19498a993dd8acebb782c48c3de30bfa5d655a3511a2ff51
║  73300b41f5c704ab5ec6f4edf617b552ab5cc4bd181e8d7d6a1aab03f99bd560a693313e071ba30a6023a36a94187925dd6d0777ec25f9d01583f30874ba365f
║  2bf8ece93e3485458c7f3299fe071b2bf76779b0ddfd5dac37844aa3c361fc43afd934e5f702badd9871ffa2673a9e19c256a566e1cfdced7d5b407d732592cb
║  b2374f2036b1a2e04cb8ac8a39efcb5a2a876b79a42c725ba27a5ac3529b235f9f10f7f9180160a9324e0841504b418fadb0c56e3ca20f6aa448bc963c314c61
║  b54eb821a3337933e5a68da7d0fe0f4988af5772019db499d615bd2738bb9cbf037b3bd9d548f30164b0048578625ac23ce7f867b67574d9606049f3f4311825
║  37f1f6d9fee726bf2e6049ea168569b6c6989765c00282e5890326dabbf3c3e6b9d24e4aa912ceca1834266b887bef24d221485ff79f1b4aef9218c9d2d4ca02
║  c86dfc423c078ee6fe5586639b309958a340d4537c673a3706afd88b72392e3b896d41388ff4b2eadd4d9229915ebe2f4b5ee4dfc0ca9a5a87e9e5cf28d8ddd8
║  174d295ab0250810a5e5335425041d9972367ef5ac8eb51a2b041ef6cddd7fdf3005d999a482ff93d76555445168a66478ff370f90401e415643dba0677bbeed
║  590510355734ba98f4b350c2c04a8f3e1ea0c1fb5f51048f0abe98774ec42ace7d32a6d221ac54283ec0539b7afb636ee6bf4906727e346baafeac9f07f40464
║  d021ec63142196006e9f85ea15cab3f32cdbc2f94c5237deb875fad60fbd72f876d64d8ed11534339ba38dda5ba3ded1aec0fb5dc5f17f8092a514d6effb6b41
║  bdb54dfba6411c169d25dac316bd29c4370a757d6112f75a1605da887cff9d2dc878cff03373abdb440d23adeba7d1a5404cf226db7a5d3d236c8db4225c579d
║  56b4e41f3c79a39b9c2e061c8c8c55b13288dcad64ea2704417698a1f1938b2e1486ef01ac31957247758e2d509b1b28994dc76954522765df3ef75eb87db15b
║  6461a213e378d74e2919d6ed43b6ea622ecee066ade23b1867482c45d96467f4b94616ac194639f313b2948ce627bde8c9ba3dede6195995b18d11b8b7eb867a
║  b2b8d50033b2b4a031c3ad827667063d1152afee35c9288594cb463a362f14d06342ac9f937e229395492e42f05f32c8cd833ed29aa89553a43c78afab422432
║  8b60767417f4e2e5618b1ff4da3295d89aa8cf938a747262307ff729a3d56b186b78f4224e6b805aafb2abe65cef0f5d8940e01f8b13057a0f4aa97a238d627b
║  3dec6a6969f60979bcabdf5214c62ecba99d36710122c21a93562fc72e3ddcb08cc3a918a0afd0d5cedaa9d41ebedf98b892adaaa67442514a0ceeceeb826228
║  4b6f1aff7c912e2fdbab68cc94538634f3164a6802edba4345c492ec8037bf69d46e2c03142b35d478a0508bd8220993f93c4deb7d3c047b44152cbab11e1c0a
║  0a457c4a2da35bbd677ef31e777674959d30b416d633473617ac5a04749107a0b307859e1038f7c1a1c70bb4bf1039cb7ee766e9624f26fdce883f7ec476b17b
║  cb79e253f820589475c9effa27da3518c0cdd253f76e2de684104bf18ad31cecafae6e5bffe61953b23be7587b1c7b1561c7478462c848396601810851c67a95
║  629409a86dd594f9ef3f1770123afa2a6d99c14172db9c5d0cf6310d569974ef5c8774bd1e3312ed8145882a1d0ed9c89f832cca66f996a9dee22cd9731e5c1e
║  91a9d85a588922956b3f1f1a6bc1f7dfe0b4e74940a37de4ae8a9f58cf5f81161dad0cea26bdc37bc531239d6f92367629d285b201e98e2a43124e824d217bcc
║  23bbab4e9c48688ef517ba263e14643f2cae59e4695bb2458da381012108ffeabeba737bd2cd8b3ae3188c808c6ca6a332969bf5c52d439feaaa341a6b7f7723
║  c14d37628def86a56b5d0f8aff6342a2d25449fa90eab096f5140c4361206a02ac7b674527400a59c851b03d669337ebcab3b463ca2d3c3460daa0762d4ac23b
║  3dd8c7f9b11c1ae76125565d88d3bef6ea0fbbd81da5305f33c12baa8eab99841a4e4c4561b6dc168f7cb77f5bb440f1c356047bd609db77e7cbfbc205c9a1e1
║  bc14a7e5187589eb348dbdb33b7d5fb3cd4969431cf1925abfeb325e0c477cba75f1cc7448644f99ad0db5e2d0a6068d6a6be4ebfccf243215bee118fc9a4533
║  4af465b3c04573494f2a499d5bb9885d00e25f2f2732dced434e90409befd896d925b3e63ade49bef393ca28ed7f0426538e72edc0410a76a0d6d2311cf23f16
║  207edc56e8061a9727a0d0881f4bdaa2255f9b50a88d328dd7fd37d1b5496c1d276c5b57df351b4c362c5c22ecdf232cb9f8076b6b49756ee80248256b3bd32c
║  021aa54734b4e2a83ade269f8a74700da7b0326ca6aa2ba19936b456a70271c8b8b6b8296eed0f445f253a0c2d3bfdfa8cf0e29811c1df43953fc2c03cc2fc07
║  765a6edda32f35c42753d37fde761bc78d80e2e1f017a68974607ecafb12ccd2e6d9b4c05a3c3c58d123b2fa063f5300903b8ef2443d4294804939888df3f1dc
║  7f81ad09b9d92d4270afaa3416d903701461148ae42aa5e12daa222d9f6713588d3883244f4314a6d3a62c929f9339a54fe1e0038804863e9f163737129bf4c3
║  e8c42be10acac6bf045460502857e7af91ebf1cf9c76e34324c417a61ace6ea907bd3c91ceb70f6b5e130403603c8ee07ab06c94547e2b63a2e9aee4849b9da1
║  f02adc01ef673a3c5fd63e49027d284807361092c818a957415d168653f5709d0ab6912b35885e2d9e1ebb014c24f9f9606fca2e7596e5b9b3a7bf2645926564
║  8062acc3a509be9fe7b3578406b445d5e0db7c36cced93304112fa32b49f1b81033c19050a946b852b75a9e34cc5a12d62c441176690f6e52787a820080b1e63
║  b531d43e260748798832fe582b0d04108f8c99d3767546ac46568c2b40d86e8062649e6375e614938f9a69c70777ed17ccf7e08ebaa5afbec0dbea63c3f6dba3
║  6762a68fba7f40c9da4dd3804232896f87be91b7338fe47a7afd381440c9b2d51b10831d4715320d5a06e3d0a6b3f6ca4830141dfa9e76b71424d3dcfca70aa4
║  3e5a186fa9dd315a8b3c01d2752f07583736b32b9c5ae5288aa68a8f8db2be3940ee6dc820291b0b86d6570514e472753c674fea5503662f2fb78f87e128c072
║  4fb4ea12c5324961467d81402b6fb2b6af5158bda053ab26f199fc80e16f0dd21b4a125c15f95db08e41ef433768ffe6d292865ad63a682250bc2fbc6b4a4566
║  18026f42c0f71af4d70c91891a0946f3f34c0f8f92390d56060b261061a873694ec46237db6f7ee2818629e8114cd86316bb395b7dde5d82d542971b93ba73a7
║  ec797efcd0660168aea9c39126557baee7fe09a180315f735dee38786a40fab6dbeffe3329ba4c43acebaf93fe43f7376504b9511dbe563958df9e6ea28425d9
║  47531c411642f6dccf2b4826f64ad3abefe58e640c4cd54e877cc669110152e955d7644bbfd48a410e561c5a035ed2247630bc2b1d8392038baa7554dea137d2
║  82a061f758c27d85e384f60f780bd2f2744609b69c4faa231c40c492279bd150f87cfb361686026089febd4c7a0bd687234c8d82aef3675b6cf80e2617e08e90
║  d8a0d1ccad20b59b5ce7f916233ad14f4181e4212708f1f20ba83f6fe51fed5bdc4cae8b4355fd1b602350ee04b1009a209396804c402549dffae20a8d7cb589
║  5afc8c85c73372aa24b02b2b71f252608dcbdbabbd570b5ef073e3eff8a1743479fd53e69f4151c4109d15a531451465825653c19447e59fe3b788959ac82844
║  3a49758bb91f8476c224de505175d8835ba43b60ae4c5c31bfd88dd1e5b7d170a449606f05f7fb7e47db25419c7eed6cf4e6dfbc79b611d55d008bbd78168514
║  81182a99da6b0c9a510ce2f1d6e0e08b3bc83b39aae581c5827f7ee841c0b4a7d425cd23491960e33b6c9f9bcf7ded8bdcc7d5bc8fb02fa90b146d8f588dc800
║  4bccd3a51f28e802c960f3f35e72ccd4ad817ba2bae9d0096176c579d868c9015cf44def391a0ebc5326c7ad4b8545ff86932997ba90778d2941abf7c95a23d3
║  1e704f2e84a0c9aee2c0782ced1e2abb0bf261bd80ca045fa81daf9d4f62b6ba06155a5160d33e3f9de061306c3a9e4d816928a4e34562924d1937932c4004b5
║  5f0ec83f47fb5bc962e4e793ffbafe3d3a88a8ec67482f8fee4012e01d5f17d9c966f9df29f5bca183de1717a1d31825e1e1eb9f14343fbee8d6314527050e4d
║  ebb2a067631ad4eb44a79485edb1d2f8c89f9f07ed2a10ec3b41e764b13cc918361fc8bb5573d910708aa6421e8cdb93e0cc263bfa1e325c4e9cc6f18a0f2859
║  fa971b0ab0fa0d7625cd0cda5cf4ee358a1c9f87cf94783b00ae160d7df25704f433a9ba793de4f48cd47fa8d9a5f6f7dd65b0e801d09797bbea69e6931467b1
║  62886ca3b9554d8995f733f689df6409adaa0b5cdb6fb500c5c8fbc8fc60a9ea21a39a0fddf425e10a8d69234114c0d533c381e1c74ee130e0d7ca9594223613
║  69c7045481a990d25f9504ca996b3d691f3f24a81a55db03e5515bcce832434a62ee0020078e87040cf5926d332f6ed5bd21626ea76b1ccc9084fc8dc6c3b9fd
║  0557fd58560cb2e9adac4563eb7a0e9e05a48b80ca9f008f123d7414637ee7a9bc355161abd62e8d8b610d5abe025fce05d4cddd4fe24a24d895ce52b84b9dfa
║  a243ba4c1d751fb9fb7e791b2601ca449af0ddbf5cd2c81aed896628391f08281643555603b7e840daeda05fd80f34f8737637f55afcbd95e4d2949f63bdf137
║  ad3637f5ca3412b1e4c8d4885859571d0580b05d375220247da49cdfda8d404c26c46285aaa9b63ffe84b382211f3f231d14d9356c704b35c5fceff5728ce50b
║  f639fa3eb8f902922356d9b2425e3e93f32b41b8bca9ad5e32021ae5cf6640ab5e7baa1c9277fe812e1d1fbab50babc16322b5e5e77ee75c300720fca8b5a6dd
║  9466e25b2a3412f37d7e4011bd654950b7eb8450a2f47aa3df683d15ce2009731f3e45b01be6b270efdcc8199b71af86fedd1a864605cea78d72343d71196ab6
║  98c545e15bb26ae9dc76d7f8fa31e62b05e6f1bd851d1f005c090537c9f74be2391e789a7811d65929320f42b31fed59f060b83f39cc75bae811bd0835895450
║  3cc0ccad8ca1163dd6c77c15ca719f0b71fbf15a9b4a59fa39a84fb170956779b256bd35e02ac529a935a53d515e362ef47597bdf7ef4591e9c5d57b891ac5e6
║  326b24e12b29fc509e801d4a762d1c0ab57327421a4acbb8d758e178e9863344808557375e12b50be26182e51db93c4f306fc699d734becd7fda94704497c14d
║  d94ad83fd83db5151a89ce82d3db6c45b75b5cc421eed697e56ab1c7de10e669d93a5e745b71ff70c44bbb83c116a4ff057024510f3c3f44b4cc45c27062a0f9
║  a53f0784aa39eb3d43ab0ca11d39ec8e5d1ff66e463b495fbadb8c871883a9ebd8937af21055e9f8a4af71dd0a8d2f3106ff3d721f2a523c7a16c19e61ba114c
║  af281a942e5559182ca6ff10dfe3d679dfd97836c3117efb02faec892ebe5c98f4ca547bc300d983930f04fdc8792d39ee36d15e46242697e416c6ac1816dfcb
║  f91c2ef81ed4a2f2d1c4db3ec265317ae2904d63f79d3e0b154eb4b3c659593c3b9364be7d6ff147d996857151cf9a514bbdd16a6fd1fdef65049ea94043cc19
║  9c5708522098827e5368528a81d349f9d7467f7c87225200f77b743e7bf8eb073cb7f4db2421c57071d45f12fc077ba2a42f8742744a785ebbb89b4267b004b4
║  0f284555617fd4dcff002c343e405ed50467688184a2a7effc193a3f6b76e9fc3e4966acafc8eb5c5d89aad8daef1f3b5abde8ebef09133a809899afbec1d6f0
║  000000000000000000000009101920272e3540
╚═══ 1 ═══╝
*)
