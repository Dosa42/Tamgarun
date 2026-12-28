(*
UAGL ─ MldsaMem_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaMem_UAGL_Proof.ec ◇
║  kapsam ─ 11563 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4d7ee20a274b646fa2305c4a089c5c82ccda85ac54e0c284419b325cf21429fb7367d0e078803b5887b470c84b334cc38b59c265f4f27d1a04ca892a6d639e0c
║
║  8db483c398ad2674a32d4c10c51a0118875ef470838570dff3efd8a269e536613fbfdc86d69a1bb51d0b40ea71cd987b9922f4814015f5b5dc056cd203a8212d
║  0a486dfa799c97863155db7be4a861542ea18b6a78491352f9bad45dcd79ce1ae94f8e922ee94b54aca51fcfa6f41249eafa1a9f9def8f7c75d4d3170f5e5829
║  fe3d224a36ae5f5e2659628101f734886d7be66438535445d3b45a5bf3dd4a33229bcee6eaff44b770e40617031cb1ebbced154ee1b39553cb41592840856cd0
║  20fcad7c26432942df8aacf3620682c8e1fd860fa3c4eee19d34be597779e42afb2effe3cd9e9ae6f9cbaa318525eab470caa81acbd74f2f9150b59c82e94b1e
║  9dfe16888ec6701feffc2c8ec997b882d01ceb0bdf6f2a7ce2502877feed46f343ce6af1efe20c4f28ea927c1f8bf0ad54ff3b183859fd4cad9ad16e013dffff
║  a61eec81af11a190217ea68a2c52d1b90d83e14ab3d20dcc2639e6d858412cfce2493fb06c7313b7dc5f64c1cea51c8e75af98ab86f784c26f8aaf03f48343fe
║  a6c5f3a02d6ff6277275977a57edc6552bbcb3370627136e6f11da021564d633aae39b7f47c79ab2a4278823d36fceca98a2c619dc8c5daa749344917fab080f
║  a558ee169153a1923fe3951d5a0c83c190a01fa63d1418eafc01eb1b8d9baabb4449a26c261d3752fb4cabed85a5b80edbd75fecd4a06d89788018cf5d5cb911
║  40982f1e585b4ae0fb267c2ef94ca71a7789adc659e8f8a4736f0be5e3890a6cf6ef1b644fca12fc8440df65d4275eb85d47fe4acc69777a3429d87b84b050c0
║  902139ff7ddca3c5103d61fae03591d89ac3539163352ec6461826f43e1401b9fb800f4b80b7b898023a2e3209523a9f3868e7634b67e9f8b20d0408a59906bd
║  836776ed409612e17d837365361f2274883a8076c4624dc1887aeef15db903ddfe90881fc726fc6f9636d0f011518cf399b6ef905dd3b3d1d6a221d8cc72e47f
║  7a5e349ca53555006786669e47aa649535cceeb24e6584b35aa958701b90a3e9e03c58eeb40121e049228cff4870933886720722bb8ff8075afe72b05c8ee4e7
║  5951e2602e805556604bf7115e58f0e1f7ef2696509e8c0e6c3f33352f2f808b515fdd6be7607ab35acd0afe7a091f3e6f146cfcc9250fd6060ba7dc083ddfc4
║  b9927c26f106b51d7b95c45bcd881ce5e0539b3591a73018e763e9cd20b8edfd59945cb55a2d18634608d0919544cb7a6955a42118696663b06de8ce354249c9
║  c48aaf3ed2dc132bb27417795033dacc3907c5056844b5f19f67625affa87f387c93129bd31fb2cfad81952f56bc1be10df63b050287f9022e3c12183eaef03b
║  43a0560c155f5efa9fa16f2f433126eaf7d2df5c3192ade081af0f0629bf50c17cf502a68c2ea62ac52927fa87c1741e7fd67c9f25293d822763570ec08eed7f
║  18d58cfae3746cc8e268a640079842796d235ec8d05450f0557da64238f3b0617286b4d4e3e111721442cf8f758b73839c265d8cbdc099663c76834eb0a838f9
║  0a1a35c0a72892e5e3244c947c34504cab25575d59758efabc17ae0b2f4d86cf08cca45f57716bf32b6b5e1d4c902aa6aac2a61e21ea3be1716e89f9e209e7ef
║  584d81859962199b6134457a6c43eb77518a71cde83b0000284ca9941bf0ea7089b76abcc4ea1f6301b3b67a0db530d586f2a949ccf8b11fef7c4e7ee3b92e99
║  b230766f50251d59358f2ed0623d3f1560b1baed7d887730304aafe34bde36fcf63b1356ad6b8b6e74d04416387579052b5ad442098ca454dd385ae53e170174
║  690187c4d627ff89fc16e12751e522f0f91fe6e19f21fded11c414716ffb6c51650496a85cc3bf267fb3d997d259ad792fa6a746ce164ebf5c1cbb6c9003fc99
║  92afcf384af4a530304cbac8d82b833c98d701900db07a91bbb18a5e937c368b9bf4f66782f79097f16d81f5a40e7bcbd6888d9395d55c886ac10de3f3f485e0
║  a6eebf54db432ee6a826c556cbaa78be73cb65e424cefdda9e709f6b588e83060d7df84c45bc7fc9e557d2d4f0e7d594f22f42982b747b4ac7d94f341a616104
║  a514dbaa27151a01f71146a16e29387006c14168a7a08c3899f7ddd14c12e7d81ffa6f369e68691cc14b9d436827691fa37340052ae838d170a1a096e163f32a
║  b484cd44b2ab08603b0338d5976a1780800c04e3a17f0f0c55f8dc13131da40daf38564d8d10683b52e6e0c527618e819a6f4ea079177f7f4053783b2a452a0d
║  16d922457f7c5e7b68fc7933ea955d93cdc10e04d5a159a501fa36c1748da4900d2e6fe8acfc7e360383d9288217682cf1cdcdfea17c7034d6db85f9caced238
║  cb737aad7145617e5574f83eace8113b8af865e8aa4262a32343368399a8540feaa686b2852e29d132d902b7ef50af67849030e81d6838054650508d734f094c
║  6231495914b2581d033b82623b7c5a7e33ebeee8007624bbc323cb93549c37568115c2afa14855456746801b094824d586df566f68487271e20d58ff4e212b5a
║  b96576458f746bda2572eee858b5fbee76d0614a3d49be9dbcb4d4910862777ec2e4491f66b05a6186a756d4cf64f84109598eb01910693bdfb72961c1d5a90f
║  6cdc79e05a7aa194a035e687416b699064704e93963fc251d80ed10095dcd909dc61b53b1d35a29c0703a50f61ed5cf4c1f49c8ae18e7e2386dcd3bc32ace2d5
║  1b84ce4516979f63944fdf421baac64c222b424a7977830637bc69229b32df0ccba1ccbff12a1bc0773c7a204743468dd3f9a9403526bdee051b717c00dab842
║  d7621effbecd45af8171a1579a8dade030ffbbfd9d9cf7d0ff86da46091ee7e05bb1354b3731018a0d8ec81521fe6861cf5b57480e7bc56c6ab58151d54a6448
║  c98bb2b49fb4c73024b58364adb53b86ba9170daf41ec80e8827aa9d6adaba78b278e6d280d59f6deeda3e7266ed7029ad8d4c06a05bb3b1110eacb2a64c27f1
║  8f2a3f71cd3458fe0f435939d21755840d7ec5415db7d35673c16cb19910170929a59d0c397acbf343671a45360cbfe01923129f29f3337ac9c3bf1cc5282d96
║  f8578cb64b9fd28c89f42baecf0a67d027663384b535f1bee68b3dc6b1da2df46d38d5df2307beb6f1ab35adbd239d5a7b0a411b37182eb068e4ef69489224f3
║  3c8d85d91b5321c7e5bf41a2a94a7256ae1ddb7df7ecdad2857a64c17b7d926a82c8cab9bacf4850bd807b511b56c47c266223f9dc48bb635aa7f5a73e08f289
║  08fceefb155fad3d8d5e17cfd9cd5f463f4e5bcde2a9a140eacdfd99a344426b130590559333f679015661bd34a117256b12b3e24e5d0b837cec5eeaa0117299
║  b4f259432dab18f4a3659c69be03dfa88147d35a4d0e0dfe1c30f707dd880e26645bac8821ba32913c86b9a8e8d00e06a1853d029097369d2664fef1b7aa49fa
║  6028e37beb68686dbef2315fba4626f418e910de9acbae3c36c04ed10d3c413ea7052a7824853fd4affd788f2c5c63bc7313db4b0b64830460a47ef06f5c218a
║  29e4940051102ab6db640551000b6066712179753ae7ca0c8e7fcb4803d547699782036cae588594f16bdeffad4cfbf89dd3e1c3d251cb610ff492602ac9d101
║  7a9fa67f964e876c73a90f09d39cd523b59f5d831098ef51266316c40bc4222a8232569baad9d7778efd98ad7f8b3a79ac53a37ff3569437aa80724f6138370f
║  5636a05816e3ec3c9d6b2d21d053cc0c7d93877c1fc05fe68126bafb65319c5074f8911b2e1bb7db5221418e00ac06fd87ac49f878a2687954c587c8a740133e
║  4d9157275683b4d11d25e860a8ae2ada7a1833597c25ee246daa0ce42acebf10683aa4d324b234a161af2d7519f6e5fe03e686a31812fc6e7edc518b26292eb8
║  2a2b0c357d66c6f6ec5706f8cc2954f0e005884c20930708c0f83d7918131d98d69e52cb2d7303a4d5ba0fda7dc989855c4733d5b251f5463e201a19bab16ab5
║  a56b3660ce8e5764eeaa578eeb375e6caead25d77b3f1a8c67d1cbaaa96ab4ba10ba058d02335a747fd2a466582db5d72a5ad5cf7cf8cddcf7527c9c9fe401b5
║  906692e31bd5bc510a30b03ec55d58a1cb9d8b2c73fbb1af80cb62da33f9232148e8e79373f5f26c5e7f1253c1d68793d3704383705e845fdd13ddec4bbc9aad
║  7172de8636e51a0a586796bf96d9baa452f89b9f15cc4c2127fd03604d202192bd8a5bfa1d9fcc37bfafb0135949c2a7363d958a9cd235bc261fead0e681973c
║  92abeb6d97cdf96eb6c11327529febf8e8cc46f38eb780074a909f6aa7d037ba2543f27c852fd42ec2665219438844c5a7de4dabfc58d71660f7e8e51af01b7a
║  f65f087147c33a25e8388b38e19e4916661f9cf891f56f6333fd4fd5e1974277eed7dade6176bbe013ef23bc5da29dd16d18b74c34ad188ca65562ca6c69c380
║  370bea2269f07f091d49438e9762954d2039b1c610ae63aee2aa5dfd666a5a3450bdc2f592b7c9cdae62f1e1180520b1efedda41d1c4669ba15191a87c022a8e
║  3f5dd2553c77731dd1d77301561b165611d4c9a9537ca8cee82e3591db3643d334af7a4a03d084e878db07a90b63c8f63ac1fc5b7ae7bef0852873ceca022cf3
║  580d65bfb88bf579460f1d136029af0bf030da54bd991cbc28adf812415d073ea2004798670b1a078e21ad44c0cbfa1b6cf85e38f3ec5022a23fc4084bf0eaf1
║  dd212151a4690bd9a6f29173758eebf8bdc3b284619e82f1538347e9d53befff8deb1f3e95780531711a9aaabdae550b3d141d817a4d0ceec590c0bf855b7a18
║  c0094bf2ceef013cd6c54d59e8c72973419feb7b85a101473b9b749192d0969804b16917fd895502f78fcd89748bca8e3e59ac0b2165524020022199b416066c
║  c8c08610d17cfc0e970b6c4352f496808d6f19381475f50a593bb7de11bed0fd9311cf786f92564d4c08f6d529dccfc8676468fd1279a937b5c919a554634344
║  46961b2fbeb7da23ced9d36bf288a30c2b929c3cae67c6889cf67ad17fbd67d18af5ae447b326e92b3af400398c2b39268be9fd0d5be94230a7efdf5c6ab227b
║  a61c535a4b5b065658ba8ca24eaad248dcab391b6043e2f086da7c18774bc8482bc04a6036626c41091172e2590108554b8f45b89eb5751fbfcec45afdfbdd41
║  36a485b2e8d0b42c0e477908b29aa48db20842ca077f7f68d6d8f85a510e28e1fc47ebcc680cb96ec2720d437aa81f1b383abfc7e15f754d28cb77669779de48
║  4f206ee8e5d6242a208188d6b5836a7a4dc80e01ba22e2829cd9898e793f237b51b27e83e8865b898f79ba15a4473df9f240a6ed26cab1f10fe661551d1f802d
║  4e9f6cab5cf1ceab4ce2d4f9a2b87c257fe4a76ff7183cdd7d810c278c8503fc064af7f36586a01a6f2c9741c2a9888716495654133057865a59f6b30124068b
║  db412b672cca38b93413e3cc2b939d925b418f165dda31f0ea46c793c29f76cf8672a7a0b08d08f4e408e9b45d9fecad5ba8f9ebfd5cf24acc5cb3dcc507c49c
║  033ccd336cbf3c8537a22eac7197018b87e193ca42aa6f6f2f2cfa995ef9e725965a7754a956bd394c896fcf3fa7bd2d2cdd30b1871c20906ef9a1f9ab1c4789
║  4befad16e27756619f16359d62b6db422a9e64d7832a912e72001102e649d8a276b6eda3356e5c2190aa8ee964d7eac3654707c25d0044c576794960d0257187
║  770ba5d075d02972e907619f5f4a7f5ca652c51f42340ec26e9508f68f6befd8b31e52762ed1a933424f49509f73b35943697bcf1caf6db9526a608187a1ba06
║  b1dd81847806821e1a4372e98871c93c247b20d4309044fd8b25d04485da12c2f3754f6531880a49b4315e3b779227e2e10a9256f98e8ca3a29ab77a9ba4fc0e
║  bea4f04eca702d21394586177a779f40292f7594da742910ccd254fcfe55fa1b71bf7520a1375d990d85a3bc93c44d6da06bc7097e50ff03ac610e38124b99d4
║  420c0180d4193393fc49b1fbe0a4afb3c01849e6d47e7654c3b706616ec4f16b8b834e7df39562612ead97aaf00729c82802d6ea6dd14520ae70e4ab491d4823
║  062bd560e7d36431b14a0c063c0dcef8b2f9b0ebb145ea51a19653957f479f8daf1b770f40a06e5effded754a23bfeab0987121ec040752ea934769844085c5c
║  f842552c61942e64c966afce9a3fc9821970ee70b327532dccec7326c73f294ea086d9746c8ebfbd72c2de9c73bbdea9e84e37d17dc5e4737d9c196ca0378c58
║  8dc90c97e5606bac39249b90844844eb0489f2442c0c70f2d517700584714855c3d46b8960a434a706d5d9c3a19579c8534f5ff9a2d98508791646a6ea7a160d
║  05e2584b43ec17f610fa5f4494acd585643e68088834f4f4618ceb9d46e833775e6d0dc1cc91d5cf318c24306e22953c975b2bde192d5e9881468bb06a4e2f87
║  014d5c646b7df9050a1e28aabecfd1d8de0219394e5e9dbee5045d6ebcddf3fe395f6306181e4e64ff1e545f9194f783cdf60000000000000000000000000000
║  00000000000000000000000711192023292f32
╚═══ 1 ═══╝
*)
