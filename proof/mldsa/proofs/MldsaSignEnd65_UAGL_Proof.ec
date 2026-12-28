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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  16a6660af2078848d173f2fa57069276c3997546ff7bae8fb9a6a38429a6cd298c022a4c6ddd36cb79b374e96b457e955b6b6517d8db588313ba0011503bcf01
║
║  0c8f06d1adf023e939054dd1466d8fe86315c12528182fccb0bc8b132bdc5b9cc8c5dee71c5a15562bcf37592fae9681a415a56b8d45e2ede6ff81c6701296cc
║  a095191ec48a99b293117c73fb24ed50522f3b409e6e783646e1cf6a4ba07e454a31199ee2bb60890f657a8f5ea758e959d84d6367ce592f34777eb1219a4a6e
║  f0d901ebd5c39eddeebcddff945b0ad9493308fd5f90f92d7bcdc14bd82cc8791306db5f875d89ed8a6e61ba7332909f19a7502038e4456f6543e007dfaf50ac
║  31e9d5ddc70cd65c92cf538eda6dde767781cfe3b348778f39c59cf873eb43f328687a8a99691c6cfe1aae897bb870338d959598d5219fbaebfbd9443376ba3f
║  af987d8921af481e94e43e02934c8d105189790c6cfd7728db8cff31ee47abd9878a8a3877476e36f410bf1889e9e9f0d718284cbcd9823a3fc54e4da3ae5116
║  412e4ac56ef7f0a401d0a626720e5a4392999cfb07c4c66d94c314a852988e86fa6cbf6c757e6eab0ef2950cd03bece30fe11dc44c8c3be6fadb05664022e597
║  34f01e618bdb56e7e174b934d6877c7f0e72946301598efaadfdd6f92f0f72205db364777ac73f0dea6201abb9afadd6fb23ebe227b9542aefebfbb7242733a6
║  23724acae99a6efd47bf8ef6d32ccbf201d1318223d8ded64920bd1fef83648cf34810dcdb74f9feba7bc5d3c65f2880d34331940097b69484ac35222f0ff83d
║  b7f1a8b73b23a9d3706127cb972b6ec0d1842b32bb6b87b224b041913ef85729f3559a0be5c5b6a4d5e7848e1061ba85aff1a6806581903be5eea935d5958dd7
║  02e7dca21afec8ae06d65a8090cc54b70a168a01b4054960f58250da42b5472cd7ec8d06483b4319a823660190b58e30415d91616b930db583e8296b18ebebb1
║  4776166d69f57dfe337ddaab4fbb4b28184dcadc983343598558a85334ffe292a3213a5dff7208df833c59ab10ba5631a7fcd60192aa3f3bbefa507ce9147cab
║  bd17c225a17effad55c44018baa3f88554f7147bb4d3f2e67294a27bfcb425df621ac084f2c3bd817224df2927551f8c46982edd792523daac2f36f42a168551
║  b5af2126923546605236731c898987aa432937c58b7067e666933b97b59a0160d76a884485b1d2aa36415a4d23c3909a6c734b2dc5341c61a7bc2d9137f4a299
║  3d273abbf23f8a1f37114d3667d849851f1196f82f5e77cc765543630c507b1033bb3b6441415d3a48c4616c562e17708468818d9649cdd05c8d457b7dead8ea
║  ebd3a5d8be39031fe35b8305d97913aea47c2adb266a302e22ec4ce04fa8eee33173e53f36f3508683c5d5e1a9506efe146987dd5b7f64953b69ef1ee98f098e
║  168730568873e76fced7ab9504a5af114f73c52b9a7f94c8aa3e3013c7fd68e7577a757d0427921a1a0c408d7e7fbf3d6403713119dc35f0f9c0a51a7ad3dbdf
║  e9bdef34d5ace7ef780684c6a1a232e0722c4d54f609ef0855020bdd2dfc190233b0dcacb4187b015b4ec3165372375debb558fbd5756c9e07a28e9e101b3482
║  194be208f40163761a76b7f298df6974f958366462df61212581e5fae24bde1c5834ab43581a8b9d48a0803cbb1e2ebf09130dda64f2eccfd34323686174e3a6
║  f33e4cc54907567c6673427c1d14cd853a9a9899ce73c214ad6609f370b8bd7eb91e87bfcb64312ae518fc5158f096471c35a18230f62cb12b5044c18f9b2e81
║  a8779438bb1bde4316021144ca43d3283e1523f3265066b52a5decad3e49fa4a097fc17675c81ef9921cf89d855691f4e63cc955f46dfbc34fb0d442ac4456c7
║  d22e8b622dfbe61e126ce5cd4bbd2c1bee723ca6222c84e75ba215d5c1eeb2244a749164187ac243f6608c06b5708c38b1c0eb8cc38d28de889c1b2136400cff
║  eaa432bc0829f00fa84f22561f371db0b244b26ccdd61fdc4510cdd4809f218ab9c8ffba2a9ee284ea78a0047b209aa61f183b2018c23b55c7a3955275799db9
║  ebcc54b6917e2b5151fc6d2735700e689c5b4642f984822b831b96717b4708ec1d93488db4e531e3b2cc60f574f572befffd5bf3f6356db3e70cbf7c357c1f3b
║  189f5cc6c645d0bd9cda53eaa1dfea5bd03e22178763a39b5d38077be08fb0c494f362a3ea3471ff4500e48c63c20ab38962d1132d71affafac8fa0f494183a3
║  6bb321c386f98be02e79afe20dd3610cc6a4da834578b011662ee3ab839c6871f512fa32dcbc3576c6e6da2c085002d9e99a185051d4fce4dc4a71dccee7fec8
║  00fbb072cb6364f1ec2ebd21139b1d2889437c6377074eb0ca9cddbc3dfd7b7a15b89d46fc9f3718ca891b9f7822292324ce89e42b6bfdd0614111d43d9c4838
║  a5502ac688f70c6631a499ae33f15675356f851e4c0bec5fb9f3e3e0c4274332256d3ae5ac66d230647050fea5d188894c210bb0897bd940524aa03e9494d792
║  ec2fd2a9a23ab183c52c57d83ebdf85777f778c6d888e8f1f6efb323ea637af9bee3fb5014c5153da84c283d7b9cba3cbee34e823cd2906eddaa649582ffb837
║  4d813e45c77d8a3cfbc0ee142a1eef0112aacf9836b405fc4fdb59a8d896b45f9cbf18dd0330b0c17ad1d752a23418c99b88c621ded456d5a37589a8ce5f2764
║  43094d1826f0fee665c08bb4cd4fd656e64dc59641a86368e26caaed7bf3fa8b624148049c5af9dbce03054949fab12b3e99de06cc073a428ccb8b4381af892b
║  6f8bb861fb87be700ece1ab56f075a3c632ee86d102ffe12fb5db7d1b2d567c1b80f69d01de5968e16ddeebe2e25eea595e0dad93550352f12340c895690ffa6
║  91a4195bdc9d006afd26a65169c47920b2d1c50279570bce722fb8a4ff433242d70a8b0861145923e2ecd74069f5f291cea4583a64365614fff312f0211305bb
║  ebfb3e589a13ee357729c3879a6a67c2e4711ef8d9f40a26903e00cafe398091ba8383fe864ad82bf4efa697fa8a2878b889ce7161aae5f4447ac22f6638fa8a
║  f47592dc86d57f318a622268159f93a94ec0f88efc7391b042dd023106096f7c1296b8cd63221f915e96fc06d88bff08499185650e450ac3a1c5e7969f275b71
║  5390079c736a7b96e1eba0149c02f01cc1cb4fa0ca70c535a8dc24f2fa1c6de020d11af10eaea99f186bf22f8f1dbc25f5f104676bb3799a8049d8dd28097567
║  743b35dec096f8d3d61eeb774720966a3dbf23b553dfceb015f1a62bb0806335f7ef2d1be1494b203f891b62ee0d21373f865d9389f58a026f8aafd292a32c51
║  5275e38673c81c397fa9d7efb1a16a3cf235479445e068538e6a05cc5b1e1fc0a2671b2cf619511a67e755ce0ee3ab02ae8c27283bfcbbcb41635f3bfc6a9928
║  504c9ebcaacbc85b1c3eee6d87acb7e7263727444b9fdbd0daf0dd48a77126d785335899242075425ceec50951b050f1ac2b57068af71bd5997c72d74eabc593
║  b1f14a896cc66f5b3667ab55eca76b8db252cec2b744d12bebac432dfb22f549b5cf1d48bd74b67b7c660fba12e48008e371e6e85a1b2b4a2791c450cdbda098
║  4cb42bad75fc4f29faca6cf949d242edfb4e446b5ca0f86c0aa522824efe9d0cbafcc2624e35e1af4080ae351557c8886a0c20682aa6dfdb328399a34c2a5ff5
║  269195ca6e496df31807a2ee626a1dc74f2b8f976216464f4b5944d1fdf63a5a18ce546e17301b033482a2afb28bdcb2579c8d14ef4844b6b3a698148af2c00f
║  c04ddbc62ace5a6397a67d8aba72534a3a9252386c4e7ffe64d3c579744198898daf7e70c9626155db7e8114ec8f4f3c349c3edd252fad706d34b28a934d2c24
║  ed24107a27203329acf24283e67c5bf1ccc6bd63a1def05bbe5745c3b6c5c1adb1634edf8c8a802c8be74390bb035a1f39f4581ace2c2c1466d9d70042fec770
║  69ecf66ec8b5fb37f42756eafa03048210c2a454ac7b90699e9618080d65bd06ff762c002649d71f1c7285564306778984630dc8c659be497deaf7c1a86825f3
║  bf6878352516deec052d97318b065a1d6bfa71ef2a1569f6803b2f25a796750b64f8692667f7ef3fd146875b6936760b368208d39bf9411626517c27247fbe3d
║  6a90cf13aae4a784f9bee605f3dcd56fd9ad0333577e7cbc8af07be8a04d05bfc7a428246a5a064fb26786f11b7d251acd5d45c5e59ea4456bfc35d79d3d794b
║  6f57f60571da1f4d54df3481093cae78d0263a031e4678055d926a0a8417b23b2748c58a0fadd33126360b6d9d77c083414e229f0bfd02c9c53fe112de6d295a
║  ddc05bcc9e6574d11770cf82f11c5f8c6127432b1d6350d0ba23e7c3a96a75141eaf551e21d7541126686150837af6fea370a67b95e3fedf54dd305acb273d0a
║  0f54d62b04756ce8d81431b132acbdd452aaffa7bff6e2262b8bf7fbf9f9c41334bd6a43d4444b1fda7983dfbb6cf843d40934f424e32df444b9de542ce4fd24
║  cbafb596245f7126cc6caac0f12a7656560593c773a38523b9cf2524a434735530c1e57152502d6c56712ccf03f9c8f43af17e9e98862ac6d56d04b1ef06f149
║  4a02be91e300feb908811d579485a73aa3de964c267beae5caecdc5732b322b3fa88385571bb943b079b7ff24c9d40cca835d26b69fb8a1580b9afc21a2a754b
║  43ae9afa5491b1551b94d02fa57517c3fa06ec94dea9041c2a8973189351644e7002bf7e2465a80af214ebff255ebe6e778eaea43b7b5bc98cfcf3b5aa90ae35
║  a89ae5ed41941550facd5989ad77c9a39eed65cfb00db0ebddf377a13e51186e05b2b7203436acc86652402759cccc97eff0422d74af8753bf9891e4aa91a37b
║  0b0dec133e83fc23f8bf7bf932198645413cf4d2d6f0a5c7092559f9773e7c0a49743e4483a987f5f4dd372f5c53a8592f3ac506e2f3a4c9a28e71aa7382bc7c
║  d3203fb3c3d06928de65d76c4f0dd349a4fdb1734cd41c2e42e16aa26726af63b528209f59a274b5feeae772d4f928844aeb0472f25e2677cabdc0cbac23680f
║  4b3ded1da648e997d1b6d41065aa078e550e811b6f377fb97afec781ed9d61c74be6b0bf8602357d9f6f7e07f4240b8989bbb98655349025795ea5b7ac7a8c1c
║  7c032285d95ce4a010bcc4297c1ba4a4b68aefbd32fc655e73419882e39bc399b151328bb4e060d34ce3f5e069ff40054a1cd74b580cc5a9fcd6401f4285e0af
║  cf736c84fb6abe8ccbf851c7d82970fe647280cb47faa532b1887b5e5a3acf6f28757676de457826cb55b9d4c885952b8b9868848c6349dae7ad851d8e6a72ab
║  9c14f65fc6a8b5c18607ab89386002322d54be95092e955944a248bff45531997f77aec0cfe832822940a3aab569dc00b59b956715e1f9c13b581fdb0dd5e02e
║  bb8ccfc12e9b57eddbb5385817d3a2dc1915ea52f79a9c8642c6cdd323268946856e68ad03d03e04c0013dcc4bece30ad1d3c3c0c7aee466adf4362f675b9fd4
║  d7ebcb375ed58453ad498489d115ff1284fb047fd1088437e01a684f2c6e7e899e87b2305f68723916264158bc6d0c8c22cc8100bebb36106cfc2b2381dc165e
║  2744267e8cf236e4934de670b9968554cb54bb4e093618a79c76e0821f7be65c9d94e55b91d672a2ac6af11a7c0660c7a354df1bd1ff9191f9509b5a382b47e0
║  f56a0c9d6db6ea5699b0a122942412b55e1866ff6b7588ee855e8cd792afc391d4bf9971cd06636d775f35a2605a1daea3344fe92796f8e60f148ec2cc89d916
║  67b34cc46f2699f7fc7351450fbbf630dfae3b210c6affcd0c97d862fa37218d38da55feb60aa73a08e22d6878e3bcd9df753213c0f41ec6ea8ece1c11f12c14
║  4f36c36d853b4ab855770211ee5929c9a726a14b3abae6a67af7669847dca1c6c20c834fc2d1e65927fec0217650b41a1d0ca40662a029893abfba17551e3057
║  4db8383ef75de544cb6792beee9454b03204cdab2a1bb1029cb3b34f9227ff3b5d68d771be31743fffeea4921716fcf9d49a1357ae19e2f2d417f0d26ba07380
║  da5ded47b3c8dfc890ddc64663a2de2b68554bce8f850e87827f5d276cc97bf78651e5a56ffdece9d516e12894d2f22e9c7d8493d3ef268d004c52d836404bf1
║  711e9e27bf738fc90fe21c575324e76892ab2186c7c54f188af8374598feb0eb928171fb908c5772b4482cd606e3919492556e573426e7285194104ec4ae71d1
║  d3ff357197dd62a707f9fb44b6fcd320635acf480a70530fd329ed51d5a546cbfbe40dd0a0c77af057482ae378384ccea595e4530e497df7feb8c71df5fd0bbb
║  52705f841de7351c70bf0a9e1c28e1327ef073e70f64050dc188483ff51dc11705f8198ffa45838802ebe04efbdbf0a210b522472b6e3ae0f6e71c29cdd7c862
║  99d85643d7894a0369bf18a4c1ea809e637f61fc5c09a8332fb179ebbb54fb24e6e779990d4fb42424993d3d798de7e37ebb2e6b4c5f7cd2086d148a047d93c3
║  0c13324a688ea6aaabddf2081d5799ba1652e1f1fa0e959fb5b9dbe2315abcfafb03192f6b6d757c7fb6e31b2d71819aaacccf8fa2a5fd000000000000000000
║  00000000000000000000000b10151c212b3337
╚═══ 1 ═══╝
*)
