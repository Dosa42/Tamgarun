(*
UAGL ─ MldsaSignMem_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* What the signing functions know about memory: the places of their global
   objects, the pointers they form, and the values that one attempt after the
   other finds unchanged.                                                     *)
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
require import MldsaSignW_UAGL_Proof Mldsa87Sign_UAGL Mldsa65Sign_UAGL.

(* c + d i, as computed by MUL and by SMULL                                   *)
lemma ix (i : W64.t) (c d : int) : 0 <= c <= 65536 => 0 <= d <= 65536 => to_uint i <= 256 =>
  to_uint (u_add (W64.of_int c) (u_mul i (W64.of_int d))) = c + d * to_uint i /\
  u_smull i (W64.of_int d) = u_mul i (W64.of_int d).
proof.
move=> hc hd hi; have h0 := W64.to_uint_cmp i.
have ed : to_uint (W64.of_int d) = d by rewrite to_uint_small //= /#.
have ec : to_uint (W64.of_int c) = c by rewrite to_uint_small //= /#.
have hm : 0 <= to_uint i * d <= 16777216 by smt().
have em : to_uint (u_mul i (W64.of_int d)) = to_uint i * d by rewrite /u_mul W64.to_uintM_small ed //=; smt().
split; first by rewrite uaddv em ec 1:/#; ring.
by rewrite -{1}(W64.to_uintK i) smull_of 1,2:/# -W64.of_intM W64.to_uintK.
qed.

lemma lea_ix (p i : W64.t) (c d N : int) : 0 <= c <= 65536 => 0 <= d <= 65536 => to_uint i <= 256 =>
  to_uint p + N <= 18446744073709551616 => c + d * to_uint i < N =>
  to_uint (u_lea8 p (u_add (W64.of_int c) (u_mul i (W64.of_int d)))) = to_uint p + (c + d * to_uint i).
proof. by move=> hc hd hi hp hN; have [e _] := ix i c d hc hd hi; have h0 := W64.to_uint_cmp i; rewrite lea8_add e /#. qed.

lemma at_of (a : W64.t) (o : int) : 0 <= o => to_uint a + o < 18446744073709551616 =>
    to_uint (a + W64.of_int o) = to_uint a + o.
proof. by move=> h0 h; have := uaddc a o h0 h; rewrite /u_add. qed.

lemma at_leas (a i : W64.t) (k : int) : to_uint a + 1024 * k <= 18446744073709551616 => 0 <= to_uint i < k => k <= 256 =>
  to_uint (u_leas a i 10) = to_uint a + 1024 * to_uint i.
proof. by move=> h1 h2 h3; have [-> _] := leas_poly a i k _ _ _. qed.

lemma cov_sub rs a n a' n' : cov rs a n => a <= a' => a' + n' <= a + n => cov rs a' n'.
proof. by move=> h h1 h2 x hx; apply h => /#. qed.

lemma frL_F m0 m m' rs a n : frL m0 m rs => frameN m m' a n => cov rs a n => frL m0 m' rs.
proof. by move=> h hf hc; apply (frL_2 _ m _ _ _ _ _ _ h (fr2F _ _ _ _ hf)). qed.

(* a fact about a region outside all regions written                          *)
op sep1 (rs : (int * int) list) (a n : int) = forall y, a <= y < a + n => outs rs y.

lemma fr_store64 m0 m p n x (v : W64.t) : p <= x => x + 8 <= p + n => frameN m0 m p n => frameN m0 (storeW64 m x v) p n.
proof. by move=> h1 h2 h y hy; rewrite /storeW64 get_storesE /= ifF 1:/# h. qed.

(* consecutive copies into one array                                          *)
lemma cat2 m d s1 s2 n1 n2 : 0 <= n1 => 0 <= n2 => disjN d (n1 + n2) s1 n1 => disjN d (n1 + n2) s2 n2 =>
  let m' = u_memcpy (u_memcpy m d s1 n1) (d + n1) s2 n2 in
  bytes m' d (n1 + n2) = bytes m s1 n1 ++ bytes m s2 n2 /\ frameN m m' d (n1 + n2).
proof.
move=> h1 h2 d1 d2 /=; pose m1 := u_memcpy m _ _ _; pose m2 := u_memcpy m1 _ _ _.
have f1 := cpy_fr m d s1 n1 h1 _; first by move: d1; rewrite /disjN /#.
have f2 := cpy_fr m1 (d + n1) s2 n2 h2 _; first by move: d2; rewrite /disjN /#.
have e1 : bytes m1 d n1 = bytes m s1 n1 by apply cpy_in => //; move: d1; rewrite /disjN /#.
have e2 : bytes m2 (d + n1) n2 = bytes m1 s2 n2 by apply cpy_in => //; move: d2; rewrite /disjN /#.
split; last by move=> y hy; rewrite f2 1:/# f1 /#.
rewrite bytes_cat // e2 (bytes_frame m1 m2 _ _ _ _ f2) 1:/disjN 1:/# e1; congr.
by rewrite (bytes_frame m m1 _ _ _ _ f1) //; move: d2; rewrite /disjN /#.
qed.

lemma cat3 m d s1 s2 s3 n1 n2 n3 : 0 <= n1 => 0 <= n2 => 0 <= n3 =>
  disjN d (n1 + n2 + n3) s1 n1 => disjN d (n1 + n2 + n3) s2 n2 => disjN d (n1 + n2 + n3) s3 n3 =>
  let m' = u_memcpy (u_memcpy (u_memcpy m d s1 n1) (d + n1) s2 n2) (d + (n1 + n2)) s3 n3 in
  bytes m' d (n1 + n2 + n3) = bytes m s1 n1 ++ bytes m s2 n2 ++ bytes m s3 n3 /\ frameN m m' d (n1 + n2 + n3).
proof.
move=> h1 h2 h3 d1 d2 d3 /=; have := cat2 m d s1 s2 n1 n2 h1 h2 _ _ => /=; 1..2: by move: d1 d2; rewrite /disjN /#.
pose m2 := u_memcpy _ _ _ _; move=> [e2 f2]; pose m3 := u_memcpy m2 _ _ _.
have f3 := cpy_fr m2 (d + (n1 + n2)) s3 n3 h3 _; first by move: d3; rewrite /disjN /#.
have e3 : bytes m3 (d + (n1 + n2)) n3 = bytes m2 s3 n3 by apply cpy_in => //; move: d3; rewrite /disjN /#.
split; last by move=> y hy; rewrite f3 1:/# f2 /#.
rewrite bytes_cat 1,2:/# e3 (bytes_frame m2 m3 _ _ _ _ f3) 1:/disjN 1:/# e2; congr.
by rewrite (bytes_frame m m2 _ _ _ _ f2) //; move: d3; rewrite /disjN /#.
qed.

lemma rp_out m m' p P lo hi a n b l : fr2 m m' a n b l =>
  (p + 1024 <= a \/ a + n <= p) => (p + 1024 <= b \/ b + l <= p) => reps (coefs_at m p) P lo hi =>
      reps (coefs_at m' p) P lo hi.
proof. by move=> hf h1 h2; have := vec_out m m' p 1 a n b l 0 hf _ _ _ => //; rewrite /vec_at /= => ->. qed.

lemma rp_outL m m' p P lo hi rs : frL m m' rs => (forall y, p <= y < p + 1024 => outs rs y) =>
  reps (coefs_at m p) P lo hi => reps (coefs_at m' p) P lo hi.
proof. by move=> hf ho; have := vec_outL m m' p 1 rs 0 hf _ _ => //; rewrite /vec_at /= => ->. qed.


(* ------------------------------------------------------------------------- *)
(* ML-DSA-87: the objects lie in the 163888 bytes from _sign_A on; s is the stack
   pointer inside the function, which has 96 bytes of frame                  *)

op [opaque] sgeo_87 (g sig sk rn s : int) =
  0 <= g /\ g + 163888 <= 18446744073709551616 /\ 1360 <= s /\ s + 96 < 18446744073709551616 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= sk /\ sk + 4896 <= 18446744073709551616 /\
  0 <= rn /\ rn + 32 <= 18446744073709551616 /\
  disjN g 163888 sig 4627 /\ disjN g 163888 sk 4896 /\ disjN g 163888 rn 32 /\ disjN (s - 1360) 1456 g 163888 /\
  disjN (s - 1360) 1456 sig 4627 /\ disjN (s - 1360) 1456 sk 4896 /\ disjN (s - 1360) 1456 rn 32.

lemma sgeoP_87 g sig sk rn s : sgeo_87 g sig sk rn s =>
  0 <= g /\ g + 163888 <= 18446744073709551616 /\ 1360 <= s /\ s + 96 < 18446744073709551616 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= sk /\ sk + 4896 <= 18446744073709551616 /\
  0 <= rn /\ rn + 32 <= 18446744073709551616 /\
  (g + 163888 <= sig \/ sig + 4627 <= g) /\ (g + 163888 <= sk \/ sk + 4896 <= g) /\ (g + 163888 <= rn \/ rn + 32 <= g) /\
  (s + 96 <= g \/ g + 163888 <= s - 1360) /\ (s + 96 <= sig \/ sig + 4627 <= s - 1360) /\
  (s + 96 <= sk \/ sk + 4896 <= s - 1360) /\ (s + 96 <= rn \/ rn + 32 <= s - 1360).
proof. by rewrite /sgeo_87 /disjN; smt(). qed.

(* address of _sign_A                                                         *)
op bA_87 : int = to_uint a__sign_A.

lemma at_s1_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_s1 = bA_87 + 57344.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_s1 at_of /#. qed.

lemma at_s2_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_s2 = bA_87 + 64512.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_s2 at_of /#. qed.

lemma at_t0_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_t0 = bA_87 + 72704.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_t0 at_of /#. qed.

lemma at_y_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_y = bA_87 + 80896.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_y at_of /#. qed.

lemma at_w_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_w = bA_87 + 88064.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_w at_of /#. qed.

lemma at_w1_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_w1 = bA_87 + 96256.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_w1 at_of /#. qed.

lemma at_w0_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_w0 = bA_87 + 104448.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_w0 at_of /#. qed.

lemma at_z_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_z = bA_87 + 112640.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_z at_of /#. qed.

lemma at_cs2_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_cs2 = bA_87 + 119808.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_cs2 at_of /#. qed.

lemma at_ct0_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_ct0 = bA_87 + 128000.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_ct0 at_of /#. qed.

lemma at_h_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_h = bA_87 + 136192.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_h at_of /#. qed.

lemma at_wm_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_w_minus_cs2 = bA_87 + 144384.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_w_minus_cs2 at_of /#. qed.

lemma at_c_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_c_poly = bA_87 + 152576.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_c_poly at_of /#. qed.

lemma at_yb_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_y_backup = bA_87 + 153600.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_y_backup at_of /#. qed.

lemma at_mu_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_mu = bA_87 + 160768.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_mu at_of /#. qed.

lemma at_rp_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_rho_pp = bA_87 + 160832.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_rho_pp at_of /#. qed.

lemma at_wp_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_w1_packed = bA_87 + 160896.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_w1_packed at_of /#. qed.

lemma at_mw_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_mu_w1 = bA_87 + 161920.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_mu_w1 at_of /#. qed.

lemma at_kr_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_K_rnd_mu = bA_87 + 163008.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_K_rnd_mu at_of /#. qed.

lemma at_n1_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_dbg_iter = bA_87 + 163840.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_dbg_iter at_of /#. qed.

lemma at_n2_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_dbg_norm_z_fail = bA_87 + 163848.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_dbg_norm_z_fail at_of /#. qed.

lemma at_n3_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_dbg_norm_r0_fail = bA_87 + 163856.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_dbg_norm_r0_fail at_of /#. qed.

lemma at_n4_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_dbg_norm_ct0_fail = bA_87 + 163864.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_dbg_norm_ct0_fail at_of /#. qed.

lemma at_n5_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_dbg_hint_fail = bA_87 + 163872.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_dbg_hint_fail at_of /#. qed.

lemma at_n6_87 : bA_87 + 163888 <= 18446744073709551616 => to_uint a__sign_dbg_last_hint = bA_87 + 163880.
proof. rewrite /bA_87; move=> h; have h0 := W64.to_uint_cmp a__sign_A; by rewrite /a__sign_dbg_last_hint at_of /#. qed.

(* s1, s2, t0 in the encoded key                                              *)
lemma us1_87 m a k i : bytes m a 4896 = MLDSA87.BytesSK.to_list k => 0 <= i < 7 =>
  MLDSA87.BitUnpack (bytes m (a + (128 + 96 * i)) 96) Params87.Eta Params87.Eta = lv_87 (gS1_87 k) i.
proof.
move=> h hi; rewrite /gS1_87 /skD_87 /= MLDSA87.LArray.initiE //= -h; congr.
by rewrite (bytes_part m a 4896 (128 + 96 * i) 96) /#.
qed.

lemma us2_87 m a k i : bytes m a 4896 = MLDSA87.BytesSK.to_list k => 0 <= i < 8 =>
  MLDSA87.BitUnpack (bytes m (a + (800 + 96 * i)) 96) Params87.Eta Params87.Eta = kv_87 (gS2_87 k) i.
proof.
move=> h hi; rewrite /gS2_87 /skD_87 /= MLDSA87.KArray.initiE //= -h; congr.
by rewrite (bytes_part m a 4896 (800 + 96 * i) 96) /#.
qed.

lemma ut0_87 m a k i : bytes m a 4896 = MLDSA87.BytesSK.to_list k => 0 <= i < 8 =>
  MLDSA87.BitUnpack (bytes m (a + (1568 + 416 * i)) 416) 4095 4096 = kv_87 (gT0_87 k) i.
proof.
move=> h hi; rewrite /gT0_87 /skD_87 /= MLDSA87.KArray.initiE //= -h; congr.
by rewrite (bytes_part m a 4896 (1568 + 416 * i) 416) /#.
qed.

lemma rho_87 m a k : bytes m a 4896 = MLDSA87.BytesSK.to_list k => bytes m a 32 = MLDSA87.Bytes32.to_list (skD_87 k).`1.
proof.
move=> h; rewrite /skD_87 /= -h -{1}(addz0 a) -(bytes_part m a 4896 0 32) // drop0.
by rewrite MLDSA87.Bytes32.of_listK // size_take // size_bytes.
qed.

lemma kk_87 m a k : bytes m a 4896 = MLDSA87.BytesSK.to_list k =>
    bytes m (a + 32) 32 = MLDSA87.Bytes32.to_list (skD_87 k).`2.
proof.
move=> h; rewrite /skD_87 /= -h (bytes_part m a 4896 32 32) //.
by rewrite MLDSA87.Bytes32.of_listK // size_bytes.
qed.

(* one entry of the values of an attempt                                      *)
op eZ_87 k u r n (j : int) : poly = basemul (ntt (lv_87 (gS1_87 k) j)) (ntt (gc_87 k u r n)).
op eR_87 k u r n (j : int) : poly = basemul (ntt (kv_87 (gS2_87 k) j)) (ntt (gc_87 k u r n)).
op eT_87 k u r n (j : int) : poly = basemul (ntt (kv_87 (gT0_87 k) j)) (ntt (gc_87 k u r n)).

lemma gz_e_87 k u r n j : 0 <= j < 7 => lv_87 (gy_87 k u r n) j &+ invntt (eZ_87 k u r n j) = lv_87 (gz_87 k u r n) j.
proof.
move=> hj; rewrite /gz_87 MLDSA87.PolyLVec.polylvec_add_iE // MLDSA87.PolyLVec.invnttv_ntt_smul_k //.
by rewrite /MLDSA87.PolyLVec.nttv MLDSA87.LArray.mapiE.
qed.

lemma gr_e_87 k u r n j : 0 <= j < 8 => kv_87 (gw_87 k u r n) j &+ (&-) (invntt (eR_87 k u r n j)) = kv_87 (gr_87 k u r n) j.
proof.
move=> hj; rewrite /gr_87 MLDSA87.PolyKVec.polykvec_sub_iE // MLDSA87.PolyKVec.invnttv_ntt_smul_k //.
by rewrite /MLDSA87.PolyKVec.nttv MLDSA87.KArray.mapiE.
qed.

lemma gt_e_87 k u r n j : 0 <= j < 8 => invntt (eT_87 k u r n j) = kv_87 (gt_87 k u r n) j.
proof.
move=> hj; rewrite /gt_87 MLDSA87.PolyKVec.invnttv_ntt_smul_k //.
by rewrite /MLDSA87.PolyKVec.nttv MLDSA87.KArray.mapiE.
qed.

lemma cz_87 : Params87.gamma1 - Params87.Beta = 524168.
proof. by rewrite /Params87.gamma1 /Params87.Beta (_ : Params87.gamma1_log = 19) // (_ : 2 ^ 19 = 524288). qed.

lemma cr_87 : Params87.gamma2 - Params87.Beta = 261768.
proof. by rewrite /Params87.gamma2 /Params87.Beta. qed.

lemma ct_87 : Params87.gamma2 = 261888.
proof. by rewrite /Params87.gamma2. qed.

(* the four tests, polynomial by polynomial                                   *)
lemma g1_e_87 k u r n : g1_87 k u r n <=> forall j, 0 <= j < 7 => infnorm_lt (lv_87 (gz_87 k u r n) j) 524168.
proof.
rewrite /g1_87 cz_87 MLDSA87.PolyLVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

lemma g2_e_87 k u r n : g2_87 k u r n <=>
  forall j, 0 <= j < 8 => infnorm_lt (kv_87 (MLDSA87.PolyKVec.polykvec_LowBits (gr_87 k u r n)) j) 261768.
proof.
rewrite /g2_87 cr_87 MLDSA87.PolyKVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

lemma g3_e_87 k u r n : g3_87 k u r n <=> forall j, 0 <= j < 8 => infnorm_lt (kv_87 (gt_87 k u r n) j) 261888.
proof.
rewrite /g3_87 ct_87 MLDSA87.PolyKVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

lemma g4_e_87 k u r n : g4_87 k u r n <=> vweight 8 (kv_87 (gh_87 k u r n)) <= 75.
proof. by rewrite /g4_87 /MLDSA87.PolyKVec.hammw /vweight /weight. qed.

(* the part of memory that the attempts share                                 *)
op vA_s_87 k (j : int) : poly = MLDSA87.KLMatrix."_.[_]" (gA_87 k) j.

op [opaque] cinv_87 (m : global_mem_t) (g : int) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) =
  vr m g 56 (vA_s_87 k) 0 8380416 /\
  vr m (g + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
  vr m (g + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
  vr m (g + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB) /\
  bytes m (g + 160768) 64 = MLDSA87.Bytes64.to_list u /\
  bytes m (g + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r).

lemma cinvP_87 m g k u r : cinv_87 m g k u r =>
  vr m g 56 (vA_s_87 k) 0 8380416 /\
  vr m (g + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
  vr m (g + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
  vr m (g + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB) /\
  bytes m (g + 160768) 64 = MLDSA87.Bytes64.to_list u /\
  bytes m (g + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r).
proof. by rewrite /cinv_87. qed.

lemma cinv_out_87 m m' g k u r rs : cinv_87 m g k u r => frL m m' rs => sep1 rs g 80896 => sep1 rs (g + 160768) 128 =>
  cinv_87 m' g k u r.
proof.
move=> /cinvP_87 [h1 [h2 [h3 [h4 [h5 h6]]]]] hf h7 h8; rewrite /cinv_87; do ! split.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h1) => y hy; apply h7 => /#.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h2) => y hy; apply h7 => /#.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h3) => y hy; apply h7 => /#.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h4) => y hy; apply h7 => /#.
+ by apply (by_outL m m' _ _ _ rs hf _ h5) => y hy; apply h8 => /#.
by apply (by_outL m m' _ _ _ rs hf _ h6) => y hy; apply h8 => /#.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the objects lie in the 109424 bytes from _sign_A on; s is the stack
   pointer inside the function, which has 112 bytes of frame                  *)

op [opaque] sgeo_65 (g sig sk rn mu s : int) =
  0 <= g /\ g + 109424 <= 18446744073709551616 /\ 1360 <= s /\ s + 112 < 18446744073709551616 /\
  0 <= sig /\ sig + 3309 <= 18446744073709551616 /\ 0 <= sk /\ sk + 4032 <= 18446744073709551616 /\
  0 <= rn /\ rn + 32 <= 18446744073709551616 /\ 0 <= mu /\ mu + 64 <= 18446744073709551616 /\
  (g + 109424 <= mu \/ mu + 64 <= g) /\ (s + 112 <= mu \/ mu + 64 <= s - 1360) /\
  disjN g 109424 sig 3309 /\ disjN g 109424 sk 4032 /\ disjN g 109424 rn 32 /\ disjN (s - 1360) 1472 g 109424 /\
  disjN (s - 1360) 1472 sig 3309 /\ disjN (s - 1360) 1472 sk 4032 /\ disjN (s - 1360) 1472 rn 32.

lemma sgeoP_65 g sig sk rn mu s : sgeo_65 g sig sk rn mu s =>
  0 <= g /\ g + 109424 <= 18446744073709551616 /\ 1360 <= s /\ s + 112 < 18446744073709551616 /\
  0 <= sig /\ sig + 3309 <= 18446744073709551616 /\ 0 <= sk /\ sk + 4032 <= 18446744073709551616 /\
  0 <= rn /\ rn + 32 <= 18446744073709551616 /\ 0 <= mu /\ mu + 64 <= 18446744073709551616 /\
  (g + 109424 <= mu \/ mu + 64 <= g) /\ (s + 112 <= mu \/ mu + 64 <= s - 1360) /\
  (g + 109424 <= sig \/ sig + 3309 <= g) /\ (g + 109424 <= sk \/ sk + 4032 <= g) /\ (g + 109424 <= rn \/ rn + 32 <= g) /\
  (s + 112 <= g \/ g + 109424 <= s - 1360) /\ (s + 112 <= sig \/ sig + 3309 <= s - 1360) /\
  (s + 112 <= sk \/ sk + 4032 <= s - 1360) /\ (s + 112 <= rn \/ rn + 32 <= s - 1360).
proof. by rewrite /sgeo_65 /disjN; smt(). qed.

(* address of _sign_A                                                         *)
op bA_65 : int = to_uint a_mldsa65__sign_A.

lemma at_s1_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_s1 = bA_65 + 30720.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_s1 at_of /#. qed.

lemma at_s2_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_s2 = bA_65 + 35840.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_s2 at_of /#. qed.

lemma at_t0_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_t0 = bA_65 + 41984.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_t0 at_of /#. qed.

lemma at_y_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_y = bA_65 + 48128.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_y at_of /#. qed.

lemma at_w_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_w = bA_65 + 53248.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_w at_of /#. qed.

lemma at_w1_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_w1 = bA_65 + 59392.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_w1 at_of /#. qed.

lemma at_w0_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_w0 = bA_65 + 65536.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_w0 at_of /#. qed.

lemma at_z_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_z = bA_65 + 71680.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_z at_of /#. qed.

lemma at_cs2_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_cs2 = bA_65 + 76800.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_cs2 at_of /#. qed.

lemma at_ct0_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_ct0 = bA_65 + 82944.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_ct0 at_of /#. qed.

lemma at_h_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_h = bA_65 + 89088.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_h at_of /#. qed.

lemma at_wm_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_w_minus_cs2 = bA_65 + 95232.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_w_minus_cs2 at_of /#. qed.

lemma at_c_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_c_poly = bA_65 + 101376.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_c_poly at_of /#. qed.

lemma at_yb_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_y_backup = bA_65 + 102400.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_y_backup at_of /#. qed.

lemma at_mu_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_mu = bA_65 + 107520.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A; by rewrite /a_mldsa65__sign_mu at_of /#. qed.

lemma at_rp_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_rho_pp = bA_65 + 107584.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_rho_pp at_of /#. qed.

lemma at_wp_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_w1_packed = bA_65 + 107648.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_w1_packed at_of /#. qed.

lemma at_mw_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_mu_w1 = bA_65 + 108416.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_mu_w1 at_of /#. qed.

lemma at_kr_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_K_rnd_mu = bA_65 + 109248.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_K_rnd_mu at_of /#. qed.

lemma at_n1_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_dbg_iter = bA_65 + 109376.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_dbg_iter at_of /#. qed.

lemma at_n2_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_dbg_norm_z_fail = bA_65 + 109384.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_dbg_norm_z_fail at_of /#. qed.

lemma at_n3_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_dbg_norm_r0_fail = bA_65 + 109392.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_dbg_norm_r0_fail at_of /#. qed.

lemma at_n4_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_dbg_norm_ct0_fail = bA_65 + 109400.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_dbg_norm_ct0_fail at_of /#. qed.

lemma at_n5_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_dbg_hint_fail = bA_65 + 109408.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_dbg_hint_fail at_of /#. qed.

lemma at_n6_65 : bA_65 + 109424 <= 18446744073709551616 => to_uint a_mldsa65__sign_dbg_last_hint = bA_65 + 109416.
proof. rewrite /bA_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__sign_A;
    by rewrite /a_mldsa65__sign_dbg_last_hint at_of /#. qed.

(* s1, s2, t0 in the encoded key                                              *)
lemma us1_65 m a k i : bytes m a 4032 = MLDSA65.BytesSK.to_list k => 0 <= i < 5 =>
  MLDSA65.BitUnpack (bytes m (a + (128 + 128 * i)) 128) Params65.Eta Params65.Eta = lv_65 (gS1_65 k) i.
proof.
move=> h hi; rewrite /gS1_65 /skD_65 /= MLDSA65.LArray.initiE //= -h; congr.
by rewrite (bytes_part m a 4032 (128 + 128 * i) 128) /#.
qed.

lemma us2_65 m a k i : bytes m a 4032 = MLDSA65.BytesSK.to_list k => 0 <= i < 6 =>
  MLDSA65.BitUnpack (bytes m (a + (768 + 128 * i)) 128) Params65.Eta Params65.Eta = kv_65 (gS2_65 k) i.
proof.
move=> h hi; rewrite /gS2_65 /skD_65 /= MLDSA65.KArray.initiE //= -h; congr.
by rewrite (bytes_part m a 4032 (768 + 128 * i) 128) /#.
qed.

lemma ut0_65 m a k i : bytes m a 4032 = MLDSA65.BytesSK.to_list k => 0 <= i < 6 =>
  MLDSA65.BitUnpack (bytes m (a + (1536 + 416 * i)) 416) 4095 4096 = kv_65 (gT0_65 k) i.
proof.
move=> h hi; rewrite /gT0_65 /skD_65 /= MLDSA65.KArray.initiE //= -h; congr.
by rewrite (bytes_part m a 4032 (1536 + 416 * i) 416) /#.
qed.

lemma rho_65 m a k : bytes m a 4032 = MLDSA65.BytesSK.to_list k => bytes m a 32 = MLDSA65.Bytes32.to_list (skD_65 k).`1.
proof.
move=> h; rewrite /skD_65 /= -h -{1}(addz0 a) -(bytes_part m a 4032 0 32) // drop0.
by rewrite MLDSA65.Bytes32.of_listK // size_take // size_bytes.
qed.

lemma kk_65 m a k : bytes m a 4032 = MLDSA65.BytesSK.to_list k =>
    bytes m (a + 32) 32 = MLDSA65.Bytes32.to_list (skD_65 k).`2.
proof.
move=> h; rewrite /skD_65 /= -h (bytes_part m a 4032 32 32) //.
by rewrite MLDSA65.Bytes32.of_listK // size_bytes.
qed.

(* one entry of the values of an attempt                                      *)
op eZ_65 k u r n (j : int) : poly = basemul (ntt (lv_65 (gS1_65 k) j)) (ntt (gc_65 k u r n)).
op eR_65 k u r n (j : int) : poly = basemul (ntt (kv_65 (gS2_65 k) j)) (ntt (gc_65 k u r n)).
op eT_65 k u r n (j : int) : poly = basemul (ntt (kv_65 (gT0_65 k) j)) (ntt (gc_65 k u r n)).

lemma gz_e_65 k u r n j : 0 <= j < 5 => lv_65 (gy_65 k u r n) j &+ invntt (eZ_65 k u r n j) = lv_65 (gz_65 k u r n) j.
proof.
move=> hj; rewrite /gz_65 MLDSA65.PolyLVec.polylvec_add_iE // MLDSA65.PolyLVec.invnttv_ntt_smul_k //.
by rewrite /MLDSA65.PolyLVec.nttv MLDSA65.LArray.mapiE.
qed.

lemma gr_e_65 k u r n j : 0 <= j < 6 => kv_65 (gw_65 k u r n) j &+ (&-) (invntt (eR_65 k u r n j)) = kv_65 (gr_65 k u r n) j.
proof.
move=> hj; rewrite /gr_65 MLDSA65.PolyKVec.polykvec_sub_iE // MLDSA65.PolyKVec.invnttv_ntt_smul_k //.
by rewrite /MLDSA65.PolyKVec.nttv MLDSA65.KArray.mapiE.
qed.

lemma gt_e_65 k u r n j : 0 <= j < 6 => invntt (eT_65 k u r n j) = kv_65 (gt_65 k u r n) j.
proof.
move=> hj; rewrite /gt_65 MLDSA65.PolyKVec.invnttv_ntt_smul_k //.
by rewrite /MLDSA65.PolyKVec.nttv MLDSA65.KArray.mapiE.
qed.

lemma cz_65 : Params65.gamma1 - Params65.Beta = 524092.
proof. by rewrite /Params65.gamma1 /Params65.Beta (_ : Params65.gamma1_log = 19) // (_ : 2 ^ 19 = 524288). qed.

lemma cr_65 : Params65.gamma2 - Params65.Beta = 261692.
proof. by rewrite /Params65.gamma2 /Params65.Beta. qed.

lemma ct_65 : Params65.gamma2 = 261888.
proof. by rewrite /Params65.gamma2. qed.

(* the four tests, polynomial by polynomial                                   *)
lemma g1_e_65 k u r n : g1_65 k u r n <=> forall j, 0 <= j < 5 => infnorm_lt (lv_65 (gz_65 k u r n) j) 524092.
proof.
rewrite /g1_65 cz_65 MLDSA65.PolyLVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

lemma g2_e_65 k u r n : g2_65 k u r n <=>
  forall j, 0 <= j < 6 => infnorm_lt (kv_65 (MLDSA65.PolyKVec.polykvec_LowBits (gr_65 k u r n)) j) 261692.
proof.
rewrite /g2_65 cr_65 MLDSA65.PolyKVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

lemma g3_e_65 k u r n : g3_65 k u r n <=> forall j, 0 <= j < 6 => infnorm_lt (kv_65 (gt_65 k u r n) j) 261888.
proof.
rewrite /g3_65 ct_65 MLDSA65.PolyKVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

lemma g4_e_65 k u r n : g4_65 k u r n <=> vweight 6 (kv_65 (gh_65 k u r n)) <= 55.
proof. by rewrite /g4_65 /MLDSA65.PolyKVec.hammw /vweight /weight. qed.

(* the part of memory that the attempts share                                 *)
op vA_s_65 k (j : int) : poly = MLDSA65.KLMatrix."_.[_]" (gA_65 k) j.

op [opaque] cinv_65 (m : global_mem_t) (g : int) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) =
  vr m g 30 (vA_s_65 k) 0 8380416 /\
  vr m (g + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
  vr m (g + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
  vr m (g + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB) /\
  bytes m (g + 107520) 64 = MLDSA65.Bytes64.to_list u /\
  bytes m (g + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r).

lemma cinvP_65 m g k u r : cinv_65 m g k u r =>
  vr m g 30 (vA_s_65 k) 0 8380416 /\
  vr m (g + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
  vr m (g + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
  vr m (g + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB) /\
  bytes m (g + 107520) 64 = MLDSA65.Bytes64.to_list u /\
  bytes m (g + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r).
proof. by rewrite /cinv_65. qed.

lemma cinv_out_65 m m' g k u r rs : cinv_65 m g k u r => frL m m' rs => sep1 rs g 48128 => sep1 rs (g + 107520) 128 =>
  cinv_65 m' g k u r.
proof.
move=> /cinvP_65 [h1 [h2 [h3 [h4 [h5 h6]]]]] hf h7 h8; rewrite /cinv_65; do ! split.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h1) => y hy; apply h7 => /#.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h2) => y hy; apply h7 => /#.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h3) => y hy; apply h7 => /#.
+ by apply (vr_outL m m' _ _ _ _ _ rs hf _ h4) => y hy; apply h7 => /#.
+ by apply (by_outL m m' _ _ _ rs hf _ h5) => y hy; apply h8 => /#.
by apply (by_outL m m' _ _ _ rs hf _ h6) => y hy; apply h8 => /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignMem_UAGL_Proof.ec ◇
║  kapsam ─ 33360 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a05d256ccfa908438e08525739c0cff4859895c5ab37b1f01491f73e1480f1c82394d39e1dc17967b0d6a74eaf6965c97c68522961d00a65c8d3d1e17057350d
║
║  7a282827cb7b5aaf4577c8a768364a544cd77ed7d0c4e9a6374602751448f3f46a37f745b86894e2389f8628a29bdf51acc78fe1094aa1b987450706d416029a
║  bcd82f0fe3e34a7b4a31582c1bdb23e43e4014bef55bb9b7e2358916341c8d8828f5823a33cc8f5fe1227ba4676a372b6a60f9fafcc17470d51debae7e2d4f79
║  72ec5c2675ca1802a92473586a4a16aa3a4df7ab84b4af41db62d9877f6ce423ade9025bb92514125148c108dd7aa19bf5ea5b0ac06e3d2f391c1b9fd3ca9d16
║  e4c3d926ca39258ffee9bc95a8a472c2ca0f93500b804eae2a50f8dfb6f5c7a34a607302c9608f9caf3fd817f674aef7162afd455b53ce532cff34156fe6892a
║  ae97f42bd9ff017a3ee9d329af0fd8fb8dc698c4d19ae275d919958f4392655350d28bb52fc4689a25277283705235e47f61c3789f8d255396f64c12bf138585
║  9e6913a52da3f8b5398eaab4924aef24a597d721dfb52c26fcb71e61b1dfce857dadcd83b044217f70bc90d67e599312a559e49450cd9c6024f20af505b740a8
║  7e897cc496286793a42bfb3368ed7ccfefa80accc6c6e1fda0dfcb6d3526e0a42394f48f40d4f4ccff43d96c006ce1016a242d29b6ec973e87c200149376e90f
║  92cfb95ccd606f3429f95f71635daae35f0926c97861595108e9cf15cb59a25346fbd3f2b7c9235268b4e2a526ff6f4932c87216e392f1873a703fd99ec92322
║  715c8a816bde63f6101a68c9a57f2a43c141c42abff8bd2a9c711e8ee7b06b6ed6361d87767e57f208e234656593225248d5f06230d72ae7dbe5813a3653abde
║  7cce8658762446e2753a24cf0b607030fc22b3827677f3557beb40097a120f08db49135ad08a6454f8daf9b72f59e5d569e313e8518989e3d298fe07d653f82f
║  0341703eafc07e049f5413a8a04586eb583c42fec56651c865a827b4dc2be0b9ecca783182e88ea386bda59ea81afab4df8342c6b4d55ff5b3eecac06d2f2d49
║  9fdbdd78ad3162db2f5b0163435facb28fa2150ead5bdddaa56cc8a6f00233595d16e07731e1c6afc56857c4074790c265b3d22a028721b88f4c2d7013d014a5
║  de304c1a454f59ccc2b9449b08221454d8e011ba552f84e5e9bde72bb079cfee8f437a041876e977f9fd653dfc5fdb0a4d96e91831da455641d35585627c0ee4
║  ed2528f7760055aa6fbe06d682c37a529f808aa2ff6ab081331281a48c1359b6980b08d9c756c5947a5237168a9311b4b4cf30f4df674dd6e76659a541dbd47c
║  7255fabb4b2c54b09718025e6c85cac2876f261068ecc2c7aa8db5de8ac2dbdcf9adafa4242de082314726ca176971aaa038de54aaeadd2e36ec504f77bad720
║  f532e98134fe96145b928f17881c14ff7977df380ec4f3c49d0c9968668727a820c618cac29cdcb3a11f99c30771a08c1c03be012f6ea33f9a5cc0c90f2ec2af
║  cbd03cfffa035aa7040aa6f617ba0668b85701cbeb86943dced4ded45e44ed466a933e4401310ede45fc3a62eb052d40fa830eeffb72c4298d2dab9fc2254236
║  a28c477934a982a5b72013e3eeb7dc6ce01759f974c36f99633ae99d4d9e65e43362e68d1354e1a494a0dafb9ef9e916c8ad5d2ece1d58eecf77127066022aee
║  6be52f0db29146be9b80529a96f40b6747d39806fef55d9f39b988877d1d8eeb8a296c1c87227bde66361edcd05e6e19e891cab14ca31c70ed23af46c6243f90
║  85301ae1317da2ae213c7448d3dc7cc49a0a9b46c2fb615a0686aa2c97fbb008c78e6181d5f85a05bab2c3b94b6649d36d84ddbf790bdda33c5f4cb0d2c16a27
║  51a6ebfaa0d9d8217ae250a9e92671c3c1e56b80c1d72790b9e87e33b4e054b7d109212952ec71a5383bc94ffc3bcd422d6d820687c916604045337ed6d24d65
║  eb592127c44df4f7bbb0f134955aa7d46a7c2621d42b2e7d08222d31128f07d97927109e947e008ce8f855a5de157a173b228b71b8754c96c08f8254378ec03d
║  62771498974cad304036d4b7324a88e4c69944094c89a19d3c7300ed62feb5e1916679514f3c00f0625da1766a6c61d5dd9703774ae5717115dc5b4567f25042
║  0e4f79631ddc9eef3b764a726d55a51da6bc12bf10cddadbd8335ad4a8f6321f3a9dc96008af21506d75026001a507b269896217eaab188a1aef28b489f5fda0
║  185a11c5d3fc9209e9a6bf432089d2982215084ae6b67305400c2984acaf7225c046c312c8e0849bd125989904bbd9025f1d54f12be3a1bb972e12b99b702cf3
║  6ff12040e597c8d31fdd8b887e6a48009d570fa917bfee43256b5a54abf64f382501e58a57c502e0331bba099e83d4f10d9908652afe129c299de1878db83971
║  8a46d6d1e71e7b853ca1743679bb55a8c93da3ee41820eb7c92af80fd29e2f8caeeb8ad0139758fb8b2b7dc69c22059dd72ee96c7677f9f6c5179ece86ec9cb4
║  2bede686e147560c8365c33ae990615efbcd8abca50c75f1244a1ecd52974eb4d9f2988393ee980eb93726836755dc263a17e605cac8e672af139e6f42da9229
║  e667511f203732e4fcb4ac161c3bdd26444e19a3e0766d94e9a929044f3e6e237afed6824adaeb0668d2ac6263f5122b65a19c74cc758caa928216328aa1fe8a
║  122274d08f5f963916b21ee5681c026b001e920e195ec236d6c2863720909dbb5eacd18614cf7498e64bc7c157d73f2c1b4bd6a612775933f82a32c1301ea976
║  780e370cccc42c70dae769399824e0f800826300044c677bd1ef3deb62b49974914eaec1d357b41397eb11126155eeb94654ab1cf2bb548fbd6901d4fd7451b2
║  db2b2983ccc4470a357e4f8fafbf5dc1dc217dfc543500c5a612f296c17ba017859158a4eacf761f0bbcd2d7b6b0aafceb8a12d6c4d9a65899fe9120101d7db7
║  8250091f3d609a1a7e12f6920610c539225a538c8e0d77bd68527c9be5b659bffa7b3061aad8203095e59a21e052d4110ffc206e3146f22686d287efc8e66fd8
║  d7fe8403bb87b5b2e49d1bdb10c80bbc3102ad97147d300b113d0ba4fa79cca31a45d28449eb58b0bcbeefd2502bacb5d7bf9ae9b7f231c74a1fd892f13632dd
║  54dcbe3201bc353d48caff564fe4c4ddbbdea75e19871fd6fa4bb2dae566b358c6336c8ac173eac2a3518c95b463813119968ca3a23722d3806731df727646d1
║  ea9706a84ce57af38ed0eb707a163c962e5c0f29d5f220e374049d1e4eab0b0b1b10ba1eca64a2fd65aeee280598c63ca663c8520f652c101ec373c00cac9dd5
║  ae2094143d6034b7a9221d1827d2c06989582279d764e6a057347167d4902ac37f0801563437ab2dc09fe41e82e7320ba2b7c06d0fbf757424e2042256b6f36b
║  f25d9b4e1bbef2f9b864bed80d13696446a80fb96ba415b17bccd0b9d4ee2fbba35ac9aa4886510a83f17c33bed5c62f5413a0237e2b5eb96b0a2c48be518933
║  c820224691173f05c58e4c522d3a33f3322f27f57abc0c0fe195b1f76865b6a0143547d577d684c80900caa261869e3f537b47b0f98d6f2c2deebe99f832d12c
║  0ddf3bfa6219d77e9a3d9029675ded68ba26d399257318012bcc3b6696514a4d1a75f21be2d80b11a0e2319be865203bad4c07a4b4868a3904dfb26082bb496e
║  19eb5afc2bd7e8564c938d6621f0abaf5f8d376a4d1c88ce80c50501b15cc807f65764b46c88471b3e20c716d8ce406598729c6db6f5b42da6d47ac20ba612d3
║  fecf076f4f71d0d54e0cb14d631142a4448132c2c8ae99a4aa26dc78a63ed5d51ba2ebcc783a6dccf096a0162d43981328b4eff70d72dfd7c429661cb8d433f8
║  9c94149d1554672b31bd56d326758dde98117a7402a166bf4beff6c3055c7f1d1d4c85275d5965a96544c6916cba5af53e41c2be92c78b7705134ad51282dbb6
║  add88491af38c4ceb41a11707b0fd4fe425d4e008a56ede237937265e5c6eec94993933e74802890f63b49649d1667d1e16210aa840aaf64221d166ba5ad5293
║  c05bfaa886da40e474c6e874a71e6f6a408322a0c84877c527296b4bb4af556418514505d51e1e68a7a831d5660949fef9430aa1c3f75a0eb5b7fa0328bc61ea
║  b5ed74f560837f56306bcca74e1a3324f680e3216f193db654a075971f571318ceedd4c063fda6b87ce04e67280958f47eae6c887f3dcab7622d2ebfefec6d24
║  0fb83efde88f95e2729df5a80cf22e210fbca01500b4664ae01300893482935d83ac42c24c818a4c625bab0f71cc6ca57e2dfade0aa704d959738491587dff79
║  6c86e0876d2c9b3ed38f0017f9fba6a3a3be51c985e9484137125c15ffbffa7cc525973b82b9c0e7c184e7550a4ac60a1c0f8493a2ec494e49ff83d4321717d1
║  2811d4213228590c2a90c898d2d95d429d07367560edf1cfce8692a27e434d860e44527f6fc0f135691b449b37dad98e04a55d3fb5fd662728783718bd49ad4d
║  75c01db19f28e94a89fd71aa7dd25e2ffd509a337bf9772a0da1b7451a5a8dc39534d1683229fcb9b4ee662080449ab8aa18f54d2db875d848f5f2e8bf9acd33
║  8e57a3f810ec84072d9c15f102e95dc2329a5ade8eebf3b196584a68d8e1d3aeaf479d663b9b65e92603563ff9f9ac9bc6c7828edf16ec4e2a4452f4c11f529d
║  73c258a1db814f2c67cf8d5bd267614c9352563b7d44d4efa66f0ac9603efb9626e23f057908a4329d52fd6b1d8ab3d3b4162dcb84caf5c5de59cb43734c12cc
║  d7cf1cb1ef2c1a6bb694d9740d6d9ad2b24b0f29b1bf2b7f5621d92df2d95e6efe04e27ee1ba8586d9cc36bc2dddb35c5ead5b2de6e9b08597f1c428705a178a
║  74d5974be91f9067f2dc65721ab698341f5d1b2ee91aa3ca762665272b63b4be5f93fa3b59d5e247baa55aea17b6ab9fd09a01cf4339d34d62b74c343ddc9a88
║  49ecb3ef62ff18201d01d44a4140cfd9e8b15160b6ceec6ff958e22f1077a79ad9f298db63e9a1e775f8b240c68b544696d9ee2116c7c1b6fdbec078d3385d19
║  ec9e7015a310b2ae2c53b26eb984f0627b3707c7c9651fec3b133aa3bff503e96e55600ecc01ac7322bda1f762cd41f769151d30b6e079c2f35ed0f797be3799
║  35a75d26cc4db4d0aafabba643998202621833bca3072dd3788fbfa8349f9ef02eb6aa8d181efca459858a8fbf96808283504461d7909e41ec3c7fcbccb3541f
║  62325b2766e6c8c1f552f15a945a31b4268c86a7cbf22da5036446be3287b62547a11cc3a2c03d449186cffea8a380ec3407acd42ab5db8f8b171a6f634d9615
║  ff90e5527aecc0d64bcd29b9ad5c7bfe014c230fcb818acdada1e023143192097f324390c8e1d925c76fc8768d5ec375e0df374670ecbf36fa28c212992b2c4d
║  2aeab9fa91becdd57fe4305cfef42833e6074fae09005aec79e84e0840569e6ef5c51025db10b658f413861df3f75a30cce505b78ede4cc366d12dd06ff7e130
║  0194c8e4c9deb268d9af7d49db469ebb2ffb161575a6e6f5e98518151fb9e072d79a8381e5727e349e337167f028936c7d919d874c94757965635ce16679c202
║  fadd090271eae21200fded88456d80226b14d3d4f6d797170b085f56fcce3ae36e5274f4001bdb21df5844677eca276b73fc78f012aebba0c2e72f4f25828ed3
║  8742850cb090ddc5ff269b3a2326a54cbdad9e0c41879d8ab7994b2712ca29c5ca46fc24ba84488f51bec38e65e4bbb6147033a06f591147f7e5a0cc2d0ff5ed
║  e4d7f881fa8ec950e798f3b15da20e1822223a17ea590203258a7f67e3d06c2e79ef6e7d59b0278f26efca5f1c9a29f7023814d371671a8ee1145f94c21595e6
║  aadf9e88a80a42e33f2a11fa7df2a6e7acac5620c538a133ae06ab9b01796059e0835e23b43406ec456df691bff77383af2ac82cc46df3aa9ccf5b3d349e7b76
║  76fb38f08cebe423d41b884f28b472acce994029b764d71f96db209cfff463dfb6db035c25a1cbd65c117795b7e9c46ad345afd07a8e750f41b7cc7b4207c9a1
║  9e44be54da5f2cb6c3bb2484b453210ce7f994f5d3a00674c9620ac1c15a36c3e36c427fddb0da40267d446718b123306c07432dd3e53d14e4ff5954330d5baa
║  c266ce0bae33177dcf55b423f35819157b4839bb0e6465307e7697fb16eb32dadf2ac1d638f10dfb6289d88e0bdf3d60cdfd30bb3d791a0a08d6d78dddceb597
║  6a0f89dfca3d9f816d51ad5c4b9226bf88c501164717a81887537af60157598dcbd8e82d032b3159e88c6f18754aac34f98cac46bac7538dc993e5ec0144439a
║  60bcf4bce1dfbef966176e406c43b792ea9fe28dd9d6baa488d76efdd6297536de75930dfa6902f262114f63c653b587ab285ab88bdfb0812d8c05a9800e4de8
║  f8b82750f2b50cf0d8477ee10c375e4b0f714c8062841a21e46eaf7db665cf6be6cf5d7b40bd9c6668e96850c1546902e3e265c0325dab470f156e9034760853
║  1a6cb9c2e793c00d2d2e32373a97b8bc062180879ea5ca0308a7be131c6f8ce5396f758794c5eef201121a275f6b85c600000000000000000000000000000000
║  0000000000000000000000050710171b202830
╚═══ 1 ═══╝
*)
