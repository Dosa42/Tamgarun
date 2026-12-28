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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a1333a8f513c2db941eb0f53b8753f954154bb175dc71fde8140dec9e561fd20c12f6692db060c7e5c90657e5135f5826e318af6d66b379226bdb6d1e00a7406
║
║  c368bc8598d5c49fd468557a567f3f154518ad85efa151b00457af3b4a4f1b70efc76a2da0d40912433a92cf752e5b4404880b0204db86e805407e6f4e32385c
║  4616b51e288a1db0354ea4826df7425241e5a830fae9959a745bb460b5b3dfc45f17db353a6849fd557499cb4dfc6e7612259b5c70195336b4c697f15b96dfab
║  38b32cad864c934cb97661dc93dacf9ec8836e0bc2e00ba965a571d46f178660bd8051d2000f08c2154e79d4068b8be3b8fd1cdd50ca05fcd4960fbf29d190dd
║  d7ecffbfe058a51d1352bd6f18f72a9cff8389cb8846effee6cf6bf8718f696cd8bff3af12534f26d50bd2a68704427742460869d0699d5739d77bf3da0baabb
║  e1495850d7d5e94ede199aecd1867ed7a05b87d19c745e61bf82f50dd917b24d9a0f6bcf442cb22cc3aa29346c182b769246a9677f923db32a49bf788f7802d3
║  94166cdc2399a9576d84c1ff3be71b1168aa9e05524b61fc45c5f007f39f674c8e8abefead3973557f10427aca53e37f315f37f06bef4c1e3d1a3a9dceb17f35
║  14431086c01e558b0120148410db6a66cdee22247bf98373a921fb65b5e6f377fa5ec6b52c4b84efb97b0807e043b05de78c4f87d89beaee6060dfd9c147d465
║  0334c87e2374959e68b09dcce4a9d6a7cc1c34d5a7ea62d3e71588ed5358e09df38af86f578dc3d7a14631a4e6dbed3246c00d37f4d3088b8430072cba9b82ac
║  16ec5bec79be8de8ef7ac5e9685bda17bcbae2e20f5acdc6bde987cbdf4d21f0671c0a063e558140a2579186d2847903fe0f50a2431bc08e9198850719957c9c
║  bdc2b9ebca8795c35469beb7750ede278f649d071b058914b4ff90660e87f9bd8b046035bf0e54c03993a4dc99dc3846959b58cb73a7ae6cb063c77438ecf16b
║  3cd300ecf70d080c5c0d10a6fb0a16306a6240688eeb6de1e7005a22f527c868a884146a2e3061843e844db0de407ba5d34d4b1164c9f4322e9e2a833aa43782
║  a630c4ab253ff6936e62e86666a0c62eb9f0a74b4b0982a1af23111e00e6ad67d3b4068d87ce560cd88d467e97be3e9f38939fcc61942feff9699cc95ad6e232
║  dbd4c8f7ec23c431b564d7a9560df3c068ebd1d92755961200648f9b2e8cddb3c24f4699c7bebd566190689e7582f1b279eaa46ebf745369fde28a30f931240f
║  47448f1b619c0fe9c918844f82c9875d8869e66f017c1ed5ea94accafbf91068d5ae5ff972bd6e8f253f8990e0231878cd83315098ee48faa7eec02daed0b891
║  7a4a89776efcf061c72ccf18907f898bd871de0628bfed96ecc45e467e4d311f8f15c653e0a3601ac3ab6acd94e57c91a4bc93953d9922060eade3a5cef9926b
║  4a85da67d3657f5eab86a740705dcafaab93581275391e6b2107e987040134e444c40fac3efffb91ab3399849457516cba1cf06a20efaa911b846e2fe09e8e17
║  b6790832db5216ca238e62d08155f68e8f310e63b902cd130a9abe096e772e622d3eef7d0ec5eaee30716c4320b30862af81d21fabe7727f2b2458cd353e66ad
║  48c8e0a63dece21699e165a91abc9a3928c8a52866150afec393008823fd8c3e1164f29b898e8ed6042ae2584d24a0681f0304747c11239150cc5c4a060b4e36
║  001cd37bfa7b2e68c5238f789f31b7362df9c32d85420b43036e644905d72b69b9c5cb0448e0d7c41fd283aaae5f0b952a70fb7d2c91d725ca9af3b5f11a0985
║  3088ea11fa916b8bf1a83e05b3f210f635617d7801e9c8b3f86126c86e14b66936f9ebd0b40b23e19c25e38e9da3f0c8342dd73fc5bda90ca89af380189325ff
║  e381b20e5737c4e687f3b16f6708777198f58015cff20b919d853bb530c8d5ef5d98d00c6953538374fb621a8c6ab20556d6974f8bb2eccb19a8b6165f12096e
║  cc5c4eff977296232cc24e77ac2f9b19c756d213b4c9627848fb1ae3bb072b2b660b81088a79d890486a63e3dc3486e1818b95fa2229aa51026cade849b39dee
║  296d3895024cb5a6b9a2b27c01c808089debc693eff31c3816052cf45fb86a4e1ad531396d26cfb05f69569e8877de8e321e2c8c4368e0fb244dc02a47918511
║  55969c70ce6b9a5306cc4c3348b355e415693e15c052992f011d79a229a0f7a4b6f0cde2ceb8afad94e6f8af1a5bcf0dbee9edcd40333435826de0f14470a9d4
║  7e5bc7b7ae418735ec1c136ac6bdc6e6fc8843184e87c3b3ded8d44decb38ab62fb9a44f28a079ba728e256cd4299aca8416e8765ec1df0fc68a0a23f8b16f27
║  b2ca8923eb23aec609983987127fdf94ba9121a726e0fba09eb67d92d0c28cec9e6e2c9ce85f6179e4b33ae6c7740c3655568ad5f068e4ea6543ebd0a212dfc7
║  6046358f9b084e6c9106ebedec5523e5db2591cd04055cd7608f7a64ffefc3df9f45e987507c539019a984741ba4fb5d1adce2a73e43cbe2a32428fe7493b823
║  ffe94d36552bc4e3ed95d1f0dffee6f46e0bdcbb4fc44cd61390a7da8e37a0488354ee171c8e6177bdb6fc120fda627a1efc41a5755e0e52caafdca8b6a3c635
║  869771b7b99ad9f566dab1a0363066640abb20eb1d9c6bf0f9d740e7d1e9f1443f1fa1abd2c2dcd23cb8189d281760fe552a64cbd7721575cb8dc75ec730f63d
║  9b639ea2e5d9d315228d93156e9287dd424fd9c72d2d5eab8597b74ad53bd9fad8a4906d9d94c27fd778b2920b07fa3dfb8ac1d005afd1cddd5e4ad0e5520e1b
║  f7c2e134e7d4764a4f19fae9dcc4eeadf93532285d4b7f797c160adf1999c584b71a9642249f0d8a0807175de9d1a73f7eb8c13cbe3ebc01ab99eb1cf37384b8
║  e1979b1f7639b824c981a113daa9fbebe3ee69ec9cc8735157d11fab0866b7c06c1c30b09e23d6449af6aff0ad6d594b937997d5f82ce1396dcf4910d976de58
║  e4140924f3c05f1a312807a8fc72b6f62968ef14a4bc3fb6b3ef9ad607402f8109997b71ab2d8b4f42238d23ccb4be7405dc118a5e240951a63648b61968c7fb
║  c924a4c1b12c9394a9c8c0517feec85e2559d09a67597a70be4c1f8e16c254391f37dede8c128186d0029e067da4fd1f9c2ae9d75e9e4d9422bb502c5f237a0b
║  c804f8b07307f9bff327dd4a0dac2fa0b75e07c42432c0066b740f9f64c3ff8a3f9dc42dd8f8f292280b17fce9f97bbc39c19dfac0561965e766ec8e36f3335d
║  4653b3946532e594112c9eec4808ab7c6c5b8a29b323f11d5bbb92cff84e636bf11348bea4ea950d74d38ec2b0ea0b364e8af2fbe9c211e6070f5e090eaefd2d
║  b34a133fc6abe9a11d93f7cd2a3d45ff7f40553da4ba9b6eb4cbe2035d99470937e516b4e2eb310ab0b52d141d5a2d332864932ce695051f79e9dc2e4b65fd23
║  054e09a2df375c2318ca49413353e7ce339b73e7efc9da5ae1e4427e70180d5e652cb77d828d6f9236544d9da65443742fc8c90999b09b30ab62043733ff5834
║  6625dac2c3412cbe13ed6259951966f7438094c290a5ce1139c1d8b2815aafb01af7de6bea602c27c84e8e8aecfc38001423fb536fd24835d82374dde0af06f3
║  2e45fc0e81d6ff7c8258fb0e9cae9ee9e924973da07bc2a8f8aed6e2128f57605e4a7b52157705a889e2fa34d6ee1af50113b85a0297a4533016ccd4ea97e6e3
║  169269887c40d36c03fbae96a950612d6af791d1aaec4ea44ee0cf97cc2ca55caffd191a554b739dff7ced74b39084195b35ea4207bf567ea858b9767350a790
║  1de2631e5e1046323d1237e29fe6c7eb9cc892e64d4906fda1bc026746430918a8c0ea0d3c8e6fc52a774cf3a06fc9ae54b694907e1fd2c1a93ffc2b089e6f10
║  aa6b62b296a4e9303c67cfb285afa4a6e637da3cc2c7d796ec90230648b6b8eb6ca4c430cc1c37ff1e853bf1e137e1f666ee604eb37a3bae4a63a42deaa626ab
║  1bf5f8502e48c235df383fffcfe4bf5209bf9df322303431f0fd97a43c97712d87d9bb28168e01009c2b4bbbf62240773bd8613c365c71f5ca984c1d2d040d57
║  503bdab05d44446e44512a1cc5d1420e4e8e6d6566616393a01988bf137f190e7b5f5f0aac6a9bfdce59462d8bc2a6559a2ff811ebaa0be21c3142d58e67cdaa
║  de8a4f0f207412e52eac0f17f436e560de4dd71f317e38829aaa4fc1fd0cb2c98ab578897c57c6db1e4523e74e666f7bb331c42d1381e552633b19b7fd5003cc
║  4fd78359210e98a5ffb154a8588eab84f3d72e3db083ed8ffd8ce7f2218209b75fec15cf462fabb8df970cead3adc9c8bc69c02881ffbcef5e2f1e2d5cc4db5b
║  3669e919baeb95d6c4788d0fd139f26774fd9ab956dcb5849b9c9899dfd6640855537422b22cd56de91ac7d68f5ccd114945a4567f0700187260636827c1bf37
║  023aa8290665f6b5bbede4674fa484d1587711bd2227ef777acf458639f377503b137f9a701a2101fe73b86d88fa8e59c4542672e1f5503bdaea91ab866ef820
║  8acebb5b676a63cc5f1691fa6c83f6eedb4ea32691fa27fa60b93a4fdb2df5d85cdb63fd8a952ae21f8b54622687a3b8ae98615247232ca763859c068b0571c5
║  9c830979419d9d65933477f69e0a4a462730535b155003d4aef8a926c6a272a37ad7471362e6e40186c8094d15deca9f8aa8523fca4c90d3e51d9053635a6354
║  19f0969b7e9c0b7c8c6a6f70fa80969600560a01a6cd81ecbf2a19cb3ac5580f6e2f18bc4e1eec87b2f86203ce943fcbe4babc4f2a953b1b1aa4b970fe26bd86
║  e8601fa778891a9095ae79c08a53fd2e901c7bb605732364e1a6ce744a124c623ac28d550d422a4611be58aed3f88db43fb954711f7b5b31c5c51eb700eb44b7
║  94b3c270999199180a093ff44a7df6b184bd7f428c62cc2ff26f918f5c98e218ea51f1505dcfeb9101521a2914de8501ccbf1cc597737f5cf8ca66e051fd5771
║  c11ad54987865f9ed93f6c93247a51e7b21373fb49ee7cfa10d356d95ed7a69308e7c78d2523da0a65e80002c0cad89ea2577f9789694bc0d84a183d2c236633
║  08e24647ccabc6744081172034e09a3771ff4c6993bfb80b7075791349d250359df111cf2bd7e4818938a383809ffcd8a166ae543943e177bccbc0670cca8909
║  7ef65757342eb720d67749d45a292395781da5858a9a202f9147d4e66284a65e860eb4e43d5157b4644ccca8b427eff491e018c4fb29ea9c695d2426d7e39301
║  9b01e24399bee5e924e486e8824658118872736bf46f754bf3dda49ceb49f785132a93268b78ea32d0b1deb2265e00bd396b911fbb9c20178fc1b630f834df7c
║  ab63851e7e2ce43b9183f9780ec9e0db027996785d2001274f65e5d878f88820d75736f802a8037b3f7695781680c784b521c1548566895127230c1444ca77ef
║  ecd26e38e064e469382143fac9c8ab51800fc9bdab325bf0d25ad97027b26da8581ba3410a8b64dad71fafb6ac23e3d041d0f4de466bfe762fcf9c7f5d7e1b3c
║  50fbad1c7bd3e0c80df1956af64fddc4b83674003aff9339959e2881d9226096f3fc1aaa3dfb395e9110e3660d11cdad035b7c48d5cd996a792452e7c18c67ef
║  c530f0674184c2a581e876019bfa37df315ec562d46e074c1eb5d2b120b22cd6e778083d3e88c9b3c5563b858b3434795c18886af5a25f9c7e6e7a93e1a89f52
║  e6c0093dce9b88670dadee65e2129222a05cc2c5cf899e5891fc21488f4486384ef8a1b963aad9af657cae12bdbe8cdae340ee2717133c4591bf5e82a88a043b
║  edde175e405fe8b35c4daf2121f165e7f103f0672245555a2b989351894a6f7f02137c2310bdb959166c17e884945e207b046d138450ff646d2e61eccc50f481
║  10da4a9e12dcc8313040f076499e69ede9e3545a7894cd4fd0be024c348762c560182cd5d37be8b6c3a31a17be4ae8e651d4873e29f707debe3298a3a1527733
║  942b6070c1250651d4b516c1e388cd440577673c5104256fd2d20062d95377a0104e1c8a35158eac753d9579e7e259115e34a0e305ce5cb9a79478d72cd41f8a
║  2b40b0eb7fac69f3bf6839312554f1e99d3b09ac6c30bf30a28ca56a310f2f8b8b5b7ef8df7bc25b02cafefce45ecdc65a73f18bbdfd04c05a488bca3ea4c6e8
║  39d8ea5994841b0af8eccd5943c7f4117589e5526688c7a3b62706d2e710c45774041f78a6aa4344a97096b803dc28151dbcc85f1f80bfb68b13ee3a0f847b89
║  c420ade03f1423b1c802f627f07b011d7a70a4c7efc9d062a7164d1ed48a40f9679b43f4d78fe8e7d265550dd798ecf9b10ce8ad0ca46eec19d1d47a3cf925b4
║  16f5ef82d40b1882a8f5b41024ca58cba0f239228a3af86d51552cef84b6262ab0f202c602ca458bb13ccdef1b92aef9708b5fbddc2a1078f7ccbd17284f8b6a
║  cfed5e05c2c46c42201a966d35a9968f72818008b2581fa3f27541af171f6547752b3195835ed0589fd4ffc98329e892d073abbcce5e0ceb13240284ddd16b64
║  9fabdae8f60e1a2c363d8d92970406101d27387a979aaddff818304269b0bdee156a84c1d9db28446a97e4eaeb128d92969dafd4df22393f7f80ace6ed000000
║  0000000000000000000000050d1920262d353d
╚═══ 1 ═══╝
*)
