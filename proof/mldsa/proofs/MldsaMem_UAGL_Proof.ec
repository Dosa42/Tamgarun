(* What a program with several vectors in its stack frame knows about memory.

   vr m p k V lo hi   polynomial j < k of the vector at p represents V j,
                      coefficients in [lo, hi]
   vm m p k D B       the same for 2^32 times the polynomial, |coefficient| <= B
   frL m0 m rs        only the regions of the list rs have changed
   *_out              a fact about a region survives a call that writes elsewhere
   Skip               the empty program on the right of a one-sided step        *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.

op [opaque] vr (m : global_mem_t) (p k : int) (V : int -> poly) (lo hi : int) =
  forall j, 0 <= j < k => reps (vec_at m p j) (V j) lo hi.

op [opaque] vm (m : global_mem_t) (p k : int) (D : int -> poly) (B : int) =
  forall j, 0 <= j < k => liftm_wpoly (vec_at m p j) = D j /\ cbnd (vec_at m p j) B.

lemma vrP m p k V lo hi j : vr m p k V lo hi => 0 <= j < k => reps (vec_at m p j) (V j) lo hi.
proof. by rewrite /vr => h hj; apply h. qed.

lemma vrI m p k V lo hi : (forall j, 0 <= j < k => reps (vec_at m p j) (V j) lo hi) => vr m p k V lo hi.
proof. by rewrite /vr. qed.

lemma vmP m p k D B j : vm m p k D B => 0 <= j < k => liftm_wpoly (vec_at m p j) = D j /\ cbnd (vec_at m p j) B.
proof. by rewrite /vm => h hj; apply h. qed.

lemma vr0 m p V lo hi : vr m p 0 V lo hi.
proof. by rewrite /vr => j /#. qed.

lemma vm0 m p D B : vm m p 0 D B.
proof. by rewrite /vm => j /#. qed.

lemma fr2F m m' a n : frameN m m' a n => fr2 m m' a n a n.
proof. by move=> h x h1 _; apply h. qed.

lemma vec_out m m' p k a n b l j : fr2 m m' a n b l => 0 <= j < k =>
  (p + 1024 * k <= a \/ a + n <= p) => (p + 1024 * k <= b \/ b + l <= p) => vec_at m' p j = vec_at m p j.
proof.
move=> hf hj h1 h2; apply Array256.tP => i hi; rewrite /vec_at /coefs_at !Array256.initiE //=.
by apply W4u8.wordP => u hu; rewrite !loadW32_bits8 // /loadW8 hf //; smt().
qed.

lemma vr_out m m' p k V lo hi a n b l : fr2 m m' a n b l =>
  (p + 1024 * k <= a \/ a + n <= p) => (p + 1024 * k <= b \/ b + l <= p) => vr m p k V lo hi => vr m' p k V lo hi.
proof. by move=> hf h1 h2; rewrite /vr => h j hj; rewrite (vec_out m m' p k a n b l) // h. qed.

lemma by_out m m' p N L a n b l : fr2 m m' a n b l =>
  (p + N <= a \/ a + n <= p) => (p + N <= b \/ b + l <= p) => bytes m p N = L => bytes m' p N = L.
proof. by move=> hf h1 h2 <-; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hf /#. qed.

lemma vrS m m' p k V lo hi b l : vr m p k V lo hi => fr2 m m' (p + 1024 * k) 1024 b l =>
  (p + 1024 * k <= b \/ b + l <= p) => reps (coefs_at m' (p + 1024 * k)) (V k) lo hi => vr m' p (k + 1) V lo hi.
proof.
rewrite /vr => h hf hb hr j hj; case: (j = k) => [-> // | hne].
by rewrite (vec_out m m' p k (p + 1024 * k) 1024 b l) 1..4:/# h /#.
qed.

lemma vmS m m' p k D B b l : vm m p k D B => fr2 m m' (p + 1024 * k) 1024 b l =>
  (p + 1024 * k <= b \/ b + l <= p) => liftm_wpoly (coefs_at m' (p + 1024 * k)) = D k =>
  cbnd (coefs_at m' (p + 1024 * k)) B => vm m' p (k + 1) D B.
proof.
rewrite /vm => h hf hb hr hc j hj; case: (j = k) => [-> // | hne].
by rewrite (vec_out m m' p k (p + 1024 * k) 1024 b l) 1..4:/#; apply h => /#.
qed.

lemma vm_le m p k D B B' : B <= B' => vm m p k D B => vm m p k D B'.
proof. by move=> hB; rewrite /vm => h j hj; have [h1 h2] := h j hj; split => // i hi; have := h2 i hi; smt(). qed.

lemma vr_eq m p k V W lo hi : (forall j, 0 <= j < k => V j = W j) => vr m p k V lo hi => vr m p k W lo hi.
proof. by move=> he; rewrite /vr => h j hj; rewrite -he // h. qed.

lemma reps_cbnd A p B : reps A p (-B) B <=> lifts_wpoly A = p /\ cbnd A B.
proof. by rewrite /reps /cbnd /#. qed.

(* ------------------------------------------------------------------------- *)
(* The regions a program writes                                               *)

op cov (rs : (int * int) list) (a n : int) = forall x, a <= x < a + n => !outs rs x.

lemma frL0 m rs : frL m m rs.
proof. by []. qed.

lemma frL_2 m0 m m' rs a n b l : frL m0 m rs => fr2 m m' a n b l => cov rs a n => cov rs b l => frL m0 m' rs.
proof. by move=> h hf h1 h2 x hx; rewrite hf 1:/# 1:/# h. qed.

(* the same for calls that write several regions                               *)
lemma vec_outL m m' p k rs j : frL m m' rs => (forall y, p <= y < p + 1024 * k => outs rs y) => 0 <= j < k =>
  vec_at m' p j = vec_at m p j.
proof.
move=> hf ho hj; apply Array256.tP => i hi; rewrite /vec_at /coefs_at !Array256.initiE //=.
by apply W4u8.wordP => u hu; rewrite !loadW32_bits8 // /loadW8 hf //; apply ho; smt().
qed.

lemma vr_outL m m' p k V lo hi rs : frL m m' rs => (forall y, p <= y < p + 1024 * k => outs rs y) =>
  vr m p k V lo hi => vr m' p k V lo hi.
proof. by move=> hf ho; rewrite /vr => h j hj; rewrite (vec_outL m m' p k rs) // h. qed.

lemma by_outL m m' p N L rs : frL m m' rs => (forall y, p <= y < p + N => outs rs y) => bytes m p N = L => bytes m' p N = L.
proof. by move=> hf ho <-; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hf //; apply ho; smt(). qed.

lemma vrSL m m' p k V lo hi rs : vr m p k V lo hi => frL m m' rs => (forall y, p <= y < p + 1024 * k => outs rs y) =>
  reps (coefs_at m' (p + 1024 * k)) (V k) lo hi => vr m' p (k + 1) V lo hi.
proof.
move=> h hf ho; have := vr_outL _ _ _ _ _ _ _ _ hf ho h; rewrite /vr => h1 hr j hj.
by case: (j = k) => [-> // | hne]; apply h1 => /#.
qed.

lemma frL_L m0 m m' rs rs' : frL m0 m rs => frL m m' rs' => (forall y, outs rs y => outs rs' y) => frL m0 m' rs.
proof. by move=> h h' hs y hy; rewrite h' ?hs // h. qed.

(* a frame at sp - n and a stack pointer                                      *)
lemma sub_at (s : W64.t) (n : int) : 0 <= n <= to_uint s => to_uint (u_sub s (W64.of_int n)) = to_uint s - n.
proof. by move=> h; rewrite subc /#. qed.

lemma add_sub (s : W64.t) (n : int) : u_add (u_sub s (W64.of_int n)) (W64.of_int n) = s.
proof. by rewrite /u_add /u_sub; ring. qed.

(* ------------------------------------------------------------------------- *)
(* Steps of key generation: the seed, its expansion, the loop over the matrix *)

module Skip = { proc f() : unit = { } }.

lemma u8c n : u_trunc8 (W64.of_int n) = W8.of_int n.
proof. by rewrite trunc8_of. qed.

(* the 34 bytes hashed first                                                  *)
lemma seed34 (m0 z : global_mem_t) (a s : int) (b1 b2 : W8.t) (x : W8.t list) :
  (forall y, s <= y < s + 32 => z.[y] = m0.[y]) => disjN a 32 s 32 => bytes m0 s 32 = x =>
  bytes (storeW8 (storeW8 (u_memcpy z a s 32) (a + 32) b1) (a + 33) b2) a 34 = x ++ [b1; b2].
proof.
move=> hz hd <-; rewrite (_ : 34 = 32 + 2) // bytes_cat //; congr.
+ apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 !storeW8E !get_setE !ifF 1,2:/# memcpy_get // ifT 1:/#.
  by rewrite hz /#.
rewrite /bytes (_ : 2 = 1 + 1) // mkseq_add // !mkseq1 /bat /loadW8 !storeW8E !get_setE /=.
by rewrite ifF 1:/#.
qed.

(* a copy of n bytes                                                          *)
lemma cpy_fr m d s n : 0 <= n => disjN d n s n => frameN m (u_memcpy m d s n) d n.
proof. by move=> hn hd y hy; rewrite memcpy_get // ifF 1:/#. qed.

lemma cpy_in m d s n : 0 <= n => disjN d n s n => bytes (u_memcpy m d s n) d n = bytes m s n.
proof.
move=> hn hd; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 memcpy_get // ifT 1:/#.
by congr; ring.
qed.

(* the 128 bytes at a split into rho, rho' and K                              *)
lemma split3 m a l : bytes m a 128 = l =>
  let m3 = u_memcpy (u_memcpy (u_memcpy m (a + 128) a 32) (a + 160) (a + 32) 64) (a + 224) (a + 96) 32 in
  bytes m3 (a + 128) 32 = take 32 l /\ bytes m3 (a + 160) 64 = take 64 (drop 32 l) /\
  bytes m3 (a + 224) 32 = drop 96 l /\ frameN m m3 (a + 128) 128.
proof.
move=> h /=; pose m1 := u_memcpy m _ _ _; pose m2 := u_memcpy m1 _ _ _; pose m3 := u_memcpy m2 _ _ _.
have f1 := cpy_fr m (a + 128) a 32 _ _ => //; first by rewrite /disjN /#.
have f2 := cpy_fr m1 (a + 160) (a + 32) 64 _ _ => //; first by rewrite /disjN /#.
have f3 := cpy_fr m2 (a + 224) (a + 96) 32 _ _ => //; first by rewrite /disjN /#.
have e1 : bytes m1 (a + 128) 32 = bytes m a 32 by apply cpy_in => //; rewrite /disjN /#.
have e2 : bytes m2 (a + 160) 64 = bytes m1 (a + 32) 64 by apply cpy_in => //; rewrite /disjN /#.
have e3 : bytes m3 (a + 224) 32 = bytes m2 (a + 96) 32 by apply cpy_in => //; rewrite /disjN /#.
split.
+ rewrite (bytes_frame m2 m3 _ _ _ _ f3) 1:/disjN 1:/# (bytes_frame m1 m2 _ _ _ _ f2) 1:/disjN 1:/# e1.
  by rewrite -h -(bytes_part m a 128 0 32) // drop0.
split.
+ rewrite (bytes_frame m2 m3 _ _ _ _ f3) 1:/disjN 1:/# e2 (bytes_frame m m1 _ _ _ _ f1) 1:/disjN 1:/#.
  by rewrite -h (bytes_part m a 128 32 64).
split; last by move=> y hy; rewrite f3 1:/# f2 1:/# f1 /#.
rewrite e3 (bytes_frame m1 m2 _ _ _ _ f2) 1:/disjN 1:/# (bytes_frame m m1 _ _ _ _ f1) 1:/disjN 1:/#.
by rewrite -h -(bytes_part m a 128 96 32) // take_oversize // size_drop // size_mkseq.
qed.

(* the nonce of entry (r, c)                                                  *)
lemma nonce_rc (r c : W64.t) : to_uint r < 256 => to_uint c < 256 =>
  u_or (u_shl r (W64.of_int 8)) c = W64.of_int (256 * to_uint r + to_uint c).
proof.
move=> hr hc; have h0 := W64.to_uint_cmp r; have h1 := W64.to_uint_cmp c.
rewrite -{1}(W64.to_uintK r) -{1}(W64.to_uintK c) shl_of // /u_or W64.orwC.
have h : W64.of_int (to_uint c) `|` W64.of_int (to_uint r * 2 ^ 8) = W64.of_int (to_uint c + to_uint r * 2 ^ 8).
+ by apply (or_of (to_uint c) (to_uint r) 8) => // /#.
by rewrite h; congr => /=; ring.
qed.

lemma add_ci (c : int) (x : W64.t) : u_add (W64.of_int c) x = W64.of_int (c + to_uint x).
proof. by rewrite /u_add W64.of_intD W64.to_uintK. qed.

(* the index of entry (r, c), as computed by MUL and by SMULL                 *)
lemma idx_rc (r c : W64.t) (l : int) : to_uint r < 256 => to_uint c < 256 => 0 <= l < 256 =>
  to_uint (u_add (u_mul r (W64.of_int l)) c) = to_uint r * l + to_uint c /\
  to_uint (u_mul r (W64.of_int l)) = to_uint r * l /\ u_smull r (W64.of_int l) = u_mul r (W64.of_int l).
proof.
move=> hr hc hl; have h0 := W64.to_uint_cmp r; have h1 := W64.to_uint_cmp c.
have hm : 0 <= to_uint r * l < 65536 by smt(ler_pmul).
have el : to_uint (W64.of_int l) = l by rewrite to_uint_small //= /#.
have em : to_uint (u_mul r (W64.of_int l)) = to_uint r * l by rewrite /u_mul W64.to_uintM_small el //=; smt().
split; first by rewrite uaddv em /#.
split => //; rewrite -{1}(W64.to_uintK r) smull_of 1,2:/#.
by rewrite -W64.of_intM W64.to_uintK.
qed.

(* the memory outside a frame                                                 *)
lemma frL_in m0 m rs a n : frameN m0 m a n => cov rs a n => frL m0 m rs.
proof. by move=> h hc; apply (frL_2 m0 m0 m rs a n a n (frL0 m0 rs) (fr2F _ _ _ _ h) hc hc). qed.
