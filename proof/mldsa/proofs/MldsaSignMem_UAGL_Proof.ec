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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d6efd059890ce104808eb24a71fefc7ddfd1ca5c59f5077abe86da1ec06ad000f4e26109bc0bcb1bb8c2d3bb4132524567166128b05a3c2b6b3a79e51ae29f0d
║
║  79f06e5a0392dfed28a3b1683ac4f94cf6e53fff8b14dbb0a3997de62a2269a633404bd1730a82fd2399d7f733085c55d8b04a1245b368aca9fbe7b8feb74fb8
║  494748ce1a874f1c247971b382ef316aae0fb3042476bc1f1f90907e5ba5c38863046144046c6c9dbc3bd0438e33af969a7db30a75ca51b7c6f1f4152df6a031
║  cd059b709f08d64d5ab5c2c998fe7042966154a4b37b8d2207b36bcfb99b0f3f55f5658cff4494e40b90bf428e4db77122ca0de738b2a3426cee5c9672289b3e
║  f978d7a970e78615e0f9a1c678abdf6b7e2538ed3fe0fdd6aeb6a34422d2f8a002d56a89620ab7a2485b221f82312ef09b3385ac521965caf6e69b0f17eb1e86
║  431a849ad915ed875d64445aaa6e32c2458a96471a169bd58274165f2572c9b216025e7b477c90e6ddd16c2cc7a3acff60aeb59e6f3f3a81f2780feeb41194a7
║  3aaa06cdf10edf05139200377dad828cae948530c109030173724729f66a88ac56dbf1a02af44b3061217c492a33bc5ed16b2bd747bbd0bb5e2379bfd1fc8ea3
║  6f4ee064ff0b59a3dbcdcb4627792bf2c070d980b291cdff29c54bca24a9dc6ad9d654894e8e073833e0b1cc37772aed1552188f1070979913dc77a78538e2c4
║  4707944fedcf10de197ba1dbbd25e603978e2fc01e377b47ce2cbcdbb8e1011fd9576276a620b04c4295807d1449b9e2559b3c0442c1168a31fdcdb0ab3696a6
║  72b4978e67189be456de70965bf2a86c1b70e182a75ced2024a3c551714bf6fde6be65d6bb61c485b3e918064e94df836142d1fb577fd5f81b2d15bb92050080
║  3f131b44509ea3732a7db99850cb63860a6ad189015bac452368ee72598dfb9c490bf916121551164e1b2436568b2929f0834ef7110dc39101b159401d276dea
║  341b0a3125997580b7db4789d4323df8d88543ec16311c4f6281476cd00693310eac6e54fa2365bc1eed83b2eff22923530602b71ea857821e34133e667a765a
║  869b7a9000b97d854114a809e15526111f2461b072ce6c4bec5afd3843f28cbc23d06ca2f2b776d48626f4441472e22262d3555608abe1bcd209f7af3a8edf2a
║  e9edd0caa70f6faaaeb6bd3f79ccf559fbd328d903fc7d1aaaf697903a6d379a05da77d7d1a51cd918af0dfca4f068cdb8fe97a71070ef6036fbfd83a2dad948
║  d450370d131b7f673f0fc28a5040cca71c65d053af10a6424b5393328b2ab2596ac5e375915c5651569f81033d4bd14934a28546c758aa5fd88e63309d1665c3
║  82864cf13e532be0cabb7fdf2cc72c60b2d583c516ce3c4831810791a18fe9a8cc5d3f256376cc11f467515e0db066fddbfb5838056b3730cc0078a5caa675eb
║  1703908865edb2e38b5fedded04aff190d2e943d6ad1952d56c1b8a0bcc4ac9c5fd6108856f3e131935019fb9b81aa5005abf59bb402fec7e5bab30861c643a8
║  9bcf190d676423f4e2c859d4bc4996cbf60854f2b5560ea1dbd19230fc0a65c6a86c0b8688f2f19041793db741552addab554efeabaeb464c389048efd9a8e29
║  cfcb50fc118e33f6d7a71954a01a72f83e4dca9c31f7a62aa414c10999273c1b5028225d3d8864f780baf1e2fdd7f35e3768f733a03fb4e4d350dda418d1c4a0
║  9b051ed429b2736d40253e918c9325153054d61633e23945d41dda2820327fbbda061f684fed4ddc30ff26527bc0d56445efcd7df17d486325b02a09ea19e8d5
║  f17551fd6c1f1304ba2642aa77a128c65725fa84f2e97c6125b26ae1d809d3b11ab2077ba48f6e1571d07f9dcf7ff4398d7efb30768ae6a8c87826b0b3ed19c0
║  a1b726881b8fc9fc1f2eff1e57eeb5e5396d4f19d5baac992ce14ac6c6128baf55396ec7e4f2443df2d58c44599babd934cd88e5e5633732099bfa65a5901e91
║  fe6c3306349760ee0cde0b3c1242848a13d5727752e1741aef0533f727b058eb646eb53c90286d041ce9bcdc6a5b2d8d01238260c638f62fa4e59c3484ddf2ac
║  47e54415d6e4334b165c4ce560573bc83ca2dfe7d20d845b1946b7d925ec3825a9e7702ae765ce925e384cea4226802a4551639451d3c31d54ff50dcdc8fc717
║  aab7474fde84802489933364292e1fd62dba989b2d3bc369f641e22415375a1cd4c7d8bf919def3621fd200e8a06e156cf0ac7b68a0126794aeb459cf90fe2ea
║  a36066aa71b40f5636240fad05cb73d77b234b873916cf6f53089b2caad7b6e7363714bb1a196c4a4daec9d68a513110d989cdcf75ce9712f8b8c36542c1e7b7
║  18c832b8fe4a4625dc566d48aa337c61e21b6f8f9d5be9a3322c1126c6cd365ea19ebd4baad2fed33d537d8092fb48aa89fec1fbb5980f4cea13b6c4a53ba2b8
║  8388224d350736a0cf9f0d2165a9c39d3e44f750a761c0f78f7c90bb890a83d19663fee12a8ae58265bfd1a63187dd9daa3cac6319c86bb84e956ae550f385ad
║  114b94957791b6436b2676aca520d9cccf4ac40fe73ada842c87d700041a1fe7fe0c47343e8aae47a4955494440d56682a80528fffe3c131ad188c489372c41f
║  36807b835668952fc887f70855eaa7f0b077051b6b042d831361d16219fb64c56096f10d1adf3428d8ab20dd18d3108d21dc745946ccefba22124c71580e4ac3
║  c2f5ed27b01b728954acda1dadd5864424d8f1633a7a6c3a68df59a63a7ab77ebbd9234ae04868e8ddbe6b2c6b2fdcd37bdba6ed9bf6149a7611f79742144680
║  c80613acfb31e655f79d028c8aba0629e3746160a112e9f120b3d3e035d110756ee87a8767eb0fa5ef4553c301dfb0facffd37cb9705bbe45668fa5230e69138
║  e7152dabc838ae685fd964ae7b61588de64fb9c54e9057d74f532973a4c1bdb58e2c8bb6587e9389826aec8bd02c52afafbc78e84304eabf9e53eb8194d16068
║  cb9018644e9960784a8354bd75d56dd0c52c58cf01d189b516041b5d56268377a9c616896f6d1ad59114c988619965cd236c8302bc2f809b6b2c414f6783f54a
║  f25809be1e3699dfc17698350b38f8e39041448abc6f1f408fedd1c78374620f1ff179c8bd4390f028e0844802af38579b32af726f94aa85b30fe20c5c2bb6cb
║  6efaa35695af213f9b79c23075a7a6ba6f2ba7a15fd6115b7bb2daa973d803ae836d87a189ce678369f1c91238baea6acb2b6fe75a4057f80c17a7ce96517d37
║  61fb2d68d7e569b18d257dffc0479ce1a0473848a3955cd3e2ec0cd87efa4f8440890cb8006edb0892d184d66ae0f6147834cbdf8a77ffd5aaa314f7abb40504
║  172b003169cbddc5b7a23b82df31ed8d1e6749a533ce2b93ee5c3d790dd8df25fb98ca86e7ce455ad1f6ab9863cbe23cb9bb8baaacb28a6706d4a188bcf6cc55
║  1f1d0f1d9bf66d570049491dac099cf839b20419d9ff7837c0796ac14f50b5d593b9ced336c2e1758890430ca542869d8d84607841edc11ed2372693e86e68ac
║  e5b0635a00a6a6d849d08b6c5a408d339605b9424f7af1b9dd4b7c26e3268353b76c44d15578a48acebadef69eac6b1ff3890c8793c9e9c9f7bb571ab9893268
║  b0e6c116f0f563b201c4b87cc8218bbf4aeb61f0d6e550003a5ddba10cc8120b3f166bbcc07af985bf162abdf6567be177f1b859b5702c99723773a4281f790a
║  04e7545a5d96314a5dc165231a5f875e4cfe7d488c6031fb524082b814596787eadad51deeb6f107c34b53d583c09e9642da0c5a2ff82047b63bc65ce8b752a9
║  a26ef60e28798add453c48458b19ffa6506e4a1bb9599ec0c0358abcf268376bffd98d9153bf651ca668cb6a21bb9c233eb8e6c5ff8fa693d155eaac583c560b
║  0dfef7e32916b7f5f8f156211e95a0bf1e2ecff1cf0729dc9e599940c612227c959ff6f5701e304e469780ef9fb8678e9c068cb7affcc5d37e5af33fdd55fdf9
║  f91db27fe70f89b3a7688399dc828545c2370ce573ce6388c7ffbd94223be4d6847f4ba66e3554ab453c9d9f7911f56a18d7489b19508a5da19bc560cc446930
║  ef7d1e53ae2e592924556965bf69f61314ad74871f1d764e0a3ab62381c7314a0624d8a2d57a175a31e704fc673abe64faacc42e7b8c0e600056313b41d56bb0
║  863dfaea9d1de9a223cefbf2bd84e0562d924b0b4415be238092dc2059885680cefa69217e73ea3f8d11dd8efeba1559a0f31565f249f510d85edea9e09685fb
║  b290f82de91ff707fedee416d468e9a11131515008e64ff875776982f4e1f5e05a500c410d73e7090d0ac57ae1a2a5d724a846747a1385627a180a9d8ab320f2
║  e82d3dabbdb76f763e4ca8f8c7c479e399cf6e70b9d41827e01d3ad7e68e17b85f731524831caf7835118d92519e314a036ed21d3a1a6f21fc4da19205827ffc
║  70d7aeea0dec034cb023148ecdf7135a608d39a93bd04b3a7e3fc2d1f95e7b2a1c75d1d02d4945ac9f9a652643e4f284ebd40bbf8548bbba380f1b53f702dca8
║  a7e855b48a7264ae8ad4e88917e298d97f7b908770837c769a528ade7e81933bdc187339ba7c134723aa3339467890b55b3b0c10f8dda6de5e924f9d4fb9d0b2
║  ce01bc8cf1eb936a221bfc8312396de19cebb3d90e1321438a3747d4bf68714b619ecc76c6c39dccb0bf9b7b82668cb3d91f74bf21cce6c4931840d1f89efab4
║  d74f4a2815c1c15cb398a7915ac7cb974791cbbc47ab468c7b27d2c001c0777f51e101f3287133ba72ca80644782a9b63d8954bf9b2fabe4631dd3a334b8a5a5
║  c5109339a49e60da3c70738a61da3516d3ef6bb78712f2b2be8f3019d01753de526d603c96b149d8fea8ca3b7d0673b86ba7556508bbbc62ca4bd89886ac33ef
║  bffb9bcaa3e4f049a1d918f93b63f30bae803d9bbb55049a5f37f92ede94b15b91ab74c09b658b71c3540d4c0f988b3fdf628d1ef05954dbe75e52785a9626c3
║  fbe4590029c634968e867797185291b93190ea0b4075aba073efddfac2c981ba5e55468694fa18be187177ac403568c363a7b01362287d636c0f2db4d2471f8a
║  f9d3d6a298ceba15a7e75b95dfa3773d11fa87820157dba6d266a45a9dfe060f1656a3582bc2270676a8f94101b1fa722f3d5711f58d300e65f8d389d74b3110
║  16e538d9cde61169bde541ae1cdd781dff03999f8f295017ccdb2914b8b870f7ff3ea67a495c83be703ef2dfe406796374293d12cd0a15b43cfc178b05c4970d
║  67bc160224d6d7a36cce652465a8dbae59b8fb6021c378bf943599e14b547eff2be431b107e32056d1e77c4059810697e685ed450b2b4072483279926367f0da
║  9a073b98141eeced553c500cc4dbacf6933a681befa18355c07814d3cc6ee96800c1df2a36dd23c8946485bda02003d73d79dea96902879586a6aedb5b80d325
║  2200d95dbf2112846c72396058abf3a942ac81f77dac38c37d336531333a57a46fdf129f62569709765c7103555ea76a1ae577a7486e156756f7b65aab93d5b8
║  4248828519fe936c33b463b1e3055f6414a4e150e906f377a67fb63272a14109bbc5a0ec0417ef1fda45101b138e64d099fcda0139bb4e0241d740a38dd61ad6
║  b99b4153ef3cb8e318a3409da64df1e5bce7d1a69d370d5cbb5947e1fdf703fc655ee1a8a970d39237a63e94c72d0c8330b481fc8a7e775ed3e74c7214f8f0d4
║  7ff255e2b0b34083d36c3186ddfddb5950870a640661d24ccbad9749a39a00a051524a07dbc04d6ec92b6b036f64aedaa919bc005ff90dce7e77fb8ffa0511a7
║  8949f330b318547f1e8927793e41bd998eaa3f246141a3d12f647ef47d073392c2b015fe0f951faef1f2cb685a72e7ac84b58538386333589f193d78bb74a005
║  7e34dbcd3af6dcc9b41b4ee473d1cc313ee6984bd94cfa791f5d972a7cdb8e1c2a92c936538a1708e66e104d6c05e336a9e149b34e3e52d21475b1c3a746a539
║  5e662d38148b4ef192e06e0277f4a9f7339e1ef3c4541c13f65ed13c28c0199cdfddd60eb0f54a4d0a0da37e7f5b6de18fa7a6ae7e7e83f566aeff13789a2db2
║  cd4e5955069b80fcd0255d1783c9dbcdbd7a5797b3fda9c72598794208eedd376c62d4c46ef2da37c39e4cf54f5b69d5a40fe406ecb3607205417c85a372abc1
║  0bf3b05c3e42a5234827a647f76aace5efd79760d48c92a3b81bc37f2c17bf5299fbe6fa20ac32ca75845214fd58ed6a1c38906a6850d61f7c41fbc82ca700cb
║  9017d00f3b5f2f1e085e9a30132c3e17aceee2aa39ad8a8b2c5c689a2f8f30a6c0387788d662d9bf6e2a6be8c480988af7d9222a03ba68f4d339838c5699dbbb
║  3fcc928d152621fcf0722d02f2013de590b8d231e257d0b64f26b5b041343cc9aaf8711458ab11ddf6d2bc1b9933cd45fc1d7e5640ce13549665e060d78bbd5e
║  f694dbd3d0a524e2a1c2079cb340169cd62b3d64efded0d283e817db63f9b37f10156a6a8a1600e4e5751245f08b6639d2cae48f35d1ec6a4831235174c6d56d
║  0facc9d32334467fafd2da182d6c7479c5001239569699a3acbd054f575fd2d4ee023970767b83cbced9ff2b9cccd4e46584e6e8000000000000000000000000
║  0000000000000000000000040b111a212b3034
╚═══ 1 ═══╝
*)
