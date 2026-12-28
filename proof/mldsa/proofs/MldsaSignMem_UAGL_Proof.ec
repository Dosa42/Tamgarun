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
