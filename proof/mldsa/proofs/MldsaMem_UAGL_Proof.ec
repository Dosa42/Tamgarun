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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e0544deb954e6eb21661b252e93429b66e63c66569e7fa7e548800ea40b6b2c3b222f17659a459545a08867455736015af4d616731f4e5c0377afcc4609cdb05
║
║  c0b7256f939d239cf91cb0f1c020b139814742866e00a4615b75b8463c3d25aaeb3cba57acf46b0b3682aae60a5ca0c3477f026aad835f6d85d5be603fee35fc
║  cdbd1cf7e6acf16935f36df9976a09627efbccbdaca5f1a2ae06a9823ab6285d59f7b0723ced6a53515447cc2e859a795dae44c512dd564e957e9ee5aa680bf4
║  19b8df37880215480289a6683aa36c023115b1886ff7e8bc60ddf64ee800fb9409fb56ba877af1b007c417089dc6df40a702e850aa8a9ff1a6c87a7f911b3337
║  c6d2ebc06b00748e4ac292dc7b30373c4575a92aca11c645158daf5664c0e2651bbccba5ce0b714bb60cadcc747ecbff0edde7d9b88e435587a5ccb69e7cd987
║  d30dbe6472daa702ed4b14abd1e5e3782bc9d80d5353a04602039e42d60a3cbd6205231ac2804c03c051626cf263281b1f97494134d02db86ed0cec875be80ab
║  1e4bfabb4e9bcd3aa9e2ebc6b9e1639aea41d67776a5f349e31a29735dfa8b42881f68a32744aa99c397ebfa83165bd9ffd8a88af5586b5d07e94b2ff8f033d9
║  f1520c472d3ec1614e66df9ec1d269637e0800e0d5569c9c2a2d26684b10faceae072459804992e31d57225d0ca4712bc7b7f79b6ab7b8cafb30e43013fe2fc7
║  b79dad740c87a837cecfd9fb2b4315874e27a00aae7ba186929b09369fb60b811eae0838af6b8cea1f828ce4b45c53422354b8bff001038cb5c0d14d7437dd05
║  cb2be76c263c3675d7671823fdfced49ff9c77e760e835f225d62a1aa247598c781778c1f6f43d4c93a622792f81a4b3ee271a8b14608ea0ed9f4966a3390231
║  0373d576076422c8d0fdf41985a62a2901a3bd1b3b9ce717aa2c1882d28702aef97a5da26b144691234882c33a79c723c44e183c8f59898c5b3dc25eeaf07b85
║  f561045481e4384b00706f06df0791aa4afbbfa818b156a3dc1ca8f584df67058254ba75b2b3545f900f17b1bf8f4e40debd0d28f062c786dac3a8f39bf05c50
║  e641e89022b479d4d69db4ff444d6770f138f61f7359935643f6977c0c6716cfbd738f0d46af4e30f247bea36e83ceafa471cfa838dc812dad45eea30c0d60a1
║  15fc6be5a8245db1bde855c1313cbbf74f12131280a683f3af7e35f965e3e111c2d79d8c88b05ff74ab9780a41112ab903fb1bcc9fc69186dedc51af49963de2
║  c7d79a78b05a6600c99c99717abc3a849ce41c095f401f649c031b266304717459c61696e9e85558c7bec97ab414f37811e62cac6a232252b27a502820d710be
║  0f18fb6b3e3ac07b7ecdee300aed07765196764c7c0a9d1ba7d4cb0d12d8c41bf81364ab765358782242aa560b92c4a6a3f535cf28057f416ba52a846ad3350d
║  71e424e78af3a4b0eeba15b2cbf7e59723f21502d6646ae8ee8e8fc209ce8bdca583c300dc461ba9624b2b7ffc688f8aabf749ec08e2eab99edbe313fce64357
║  b463d7f2e70d86bfae2fc6f1fb076d9c884e6516efc85589ec709653c0d4ba9d0a9f6dc6aa6bfe53b56457f6840ca920035cde1815b98f2a46392e99cfa10a51
║  f98f2e88c25b2b2bdf9b5ec9b4b8686ac1c5808b222b05dcffcbb7885bb45520a2202b129c4835af5a945d74f5092540248378832db65b85a2bf3ac2dd6441e9
║  266b9088e0486777ea8b6bb3d04bba595350cc92a909786faa364a34f1ab755040fdbf94166ffe08f9e09f1c74cdec35fa71b951f415e97aaf4b890516271ac2
║  e734d3a00612e0288872423a4b0e60eae63cbeaf2e61ed64f234e17b9bf794c8932d299e49c3b5157eb66842a29015a7df76b5d46ced30e5360f1589faba0540
║  7ee928bdee3110e4a27cdbc7c6040e25974b66f01c861a039b73b8c3411f93711717c89091f0bc105f424d8954034555b830f482a91543d1dad0b64b46235739
║  11634de7fc0796eb031a287bbe9c5dba9d93f1d9261d6e72774a21c3133a121730850cf8441c6ab090624e27c61b02e1756858c690a596933ab3931aa4017afe
║  966678ed82ac931209f092f24db8993d9abe43e3503eb6ccc15e0cb845730682a58784cdedf5836dc1d4e8e199f8c02a1893c1c2bd2e9048247d130e77e21888
║  a76f450ee4bcfc4079c39dc4f5e506385d6f7882d1070ed753e724dfdd2ad0fc8631b10170e7e2178c7d30a63e889edeb33435bc142742859a8c67ea32af6dc6
║  eebaf4211ffae63bcc401af1047ab7edae57e2914d39a7f35edca77b06aa672bee9ddfdde27cf3d4bf1ba0f1af47d2da4f850c87930d70212607f0408c5ddc97
║  b0542e393b889e84182f212e613f572900d3d805bb7ce368731dc8d2dc8cffacaec647867259dc7b9f0982b972897fa89ba1bc45dd5db14c360a55f41a8d39e4
║  d1a00fdc3041d29582886b920eb8d3fb7c20c9624fff9b57daba58d135dc1aca5c75381c4effa37e74abbf414d5b1495c3fbbd440cbd7c35578e7568cde2de1a
║  737b7b56eda056daa941613a32b4ed3d002cf816290c38808cde24a6a1ec856ff29c62385f7f8a8dfa15d476183dd0346921f41ed633012a5888d6edbed86c3f
║  aa2576ffc4600bd2d20ee9d856e1cc05173117342de0cd8e0c927dd42cbf86207d911ebdecb2cb3343796dab5ac92fdca3232b38071218a25880c655cac647bc
║  a7090ec9445bef91cb53ed08d14429200221a44df01045ef099bd262f9f3ec8e9b9efa94517b0f15249c056d42411cd191d0c289c52a5dc183405cb71a285268
║  96547b3ba8d7e6f41d9454df0b1fefda1e65b8dccb2187e299e9fa4ac716ac1aad98c7858c285076e117dd3d3ed600b679f57cafb930fb90d6f77da163a23903
║  5262cb1df503a8fc67af213f65312206a0541cd2d1d2ecd5c3382442ef8c9969e252745535f67be03a9925f3b988262a8767b21109311f4dabe875e3bac08bde
║  74352ab80fe34898ab89ac63460642de408cdf91fdb5b039e2ae6b74be6e61ee4d4513db69d81a364d5676feea2b50ee8340953984c87a70426f231d0615148b
║  853f3c84badff1a70c8805decdb9d27110b305356651667b967c6a981f12b4e91ace6766896342eb885ef9c23600b04059ea39a0715eac4ba8371a16d1d4306a
║  0a68d13ee94ed0facd63683e0e678278b507b0aa66cae308af997e0dfdba8653dde345468cdbdf81867ba93a80896e722a6a45558a66ae695658e33f314b50fb
║  be9f37b65f07cecf31fdbda577a58f646725156d7f96044634654cdf2d3b1b27ba4abafc80830c5059214cb661f09ba1fdb245dac09307a2350f224f466cf190
║  dffc455542f9b635e7ea76741cd80e779e99d6be3a9f76d6fe39bcf7462ddfbbdd6c1e56864bb36ef5512a1a8306c85fdcaa93b18ed6ce511e286756e2ec9894
║  8f86aa39ba367929c9eb11fc066a8acb32fe2d681c6ee614b414a2aa5a403da60542f641f3a68dc5fd56e4e3f1104e354a0c3d54c26a7be9038d0eb181319ce3
║  ce3c5e89c1ce27199f3867e342515b45eb7148a92a5efe99d9b43031d0225499329e913f1df5f6d05d65f9a4cba79010140e88cdaa35dfc2b00c388b78258169
║  ae0e5739be4e89acd26b249543cfc97035f9a07de8e1e43b07ef541ace58c7c8010e709b33847dc47e52f41ade438197ca8093f0253166ba8feffab778893d31
║  baf3ec06e3b52b91e8f5c67336c5c7dcfba664c010e39fa95c97dbf419767dff75e93359803a81030ddfbe9935c83fca0a495ea5037c4aced0c0197b67d32920
║  96d7728b4d78be8166f52303e863fed71324fec8da23795b86d5f6f7051fcc7a173dbfc8177cfeccff08dfc473bdcb1a196f6ec689de22f7d5500965601294e0
║  8d757cf6b8ba8106e2803e8ac616710560bad331e496f00c5162503ca84f7c288a8857dc90f99d905a7fe6b058b64019efed0673c8144ddc4deadfc7de4d11f5
║  f45331c1d0df717db3888179850c78bf0354160c4bffcae6564a8da06a22536fa71dd851555fbc444a9fe07f1521d70feab6c23c4ed26e513adf0cd7c6c75522
║  130b2254d5e5d3765fee847efe33d9c738347794ac9c302a384e55d78bd4c17d9674886dc3ef495edb6a0cbaafd53bfd0d8c803962d23039cf426738b3f52be5
║  72b2b13ad014fed0de45bbc834c022246c9622f22738754eee0118ac1e51ea3baaea4254c5f911289e3f9669f82290d07f2250ea827f9c4065307e76de596834
║  b6d76b85728bbd7c9184b8d4d42d0c298326327e74ce4b880381885c30fa5a18e750e2b9cdec13eabf3ae561d732ac709df8aee488fe8fcd9f8ac1480913a326
║  c5848fdc47d76cb4333e68c463a3991e66649074ec6bacff8669253e0f9b9d9d282ea6e1e0a1e9855fe598e617339409f2afc6614885845c3532ff29bd391289
║  919507caf0fa3e1d32b53a1411589f348420ee4063c0ae4e01a02713f3f40d5de7f3f61ad7e5079d1d666a3ce69ca153ae6fb79278174d4f6dad4f763a9b262e
║  5e260c4b740ad3628cef56365f3e28210766d382194d1528d5085ee3706c7df96c7c2b87c71532ff34a2411a7e203dc102a91a936a52226bba36caf0f7c09a9c
║  f720eeef364db54e261415dd83646b26368c43809b2f74762dc2fc723d9f133f31b41728c3eab359dc3f2ca5bdce6bacd1c8a1dfdf07799291e4a03ff393b1d3
║  80f9daeedbce4259e4aaced5dceec2e7d88fe2ffa80a82b382c823d62ad66718aa3768d30eb50410e2e7118d23a040af7bd95988a41deec8a3ffd3ef302a97e2
║  b4ad9dbff3b328a16c84a8f2ad147159c864ff2f4062c4cc2fb460ec5724049555007dad06d363ad4d735f338f410233a80078c81911a982f5613019dabf1d67
║  86718f5421c706a7691c2846306310edfef798670bab11bfb957d4929cae60480832c16b7a728c6dcc1c6607508aae911962f92785b4b1b50d0aebac3a0f7778
║  e7c69ad1773567292d87554dd69e2669449651901ab536ecdc04190d313785fc360d5e0948790cdb8a70a11740d3f64245dcce45d6b5272bbdcfca1e9d2772e8
║  4a3d6343936c80ba098524b814b9e71fbd6da951c1df85105de203903851ecb8aa2fcf22488c1b9151ee36108b6e52824006e84c98175f19cb1e25f31785af76
║  fbf84c406f22094833134cd8262f4617cda776ea89b799337a58ddcb855b9eacbdb252775b4cfc0f2dccdd4677df3fa6db3b5451eb55c161c3c85aa7a79e70bc
║  d008493d6cc716aa842c918baaeaf158b958fbe700760a5c4053d4335eb3c2054c70592fc7b835f0cc854a403cd31ea0aca198358b60fd662def0bb3c3cb8442
║  ee1fb8b1d7cad22f4a0ccb208ddbc6c04fa80118f4dc32bf73cd79ee891e9bb6c9328081caec3b856de48e0da3510297d914b3a56449b9f5d20d362021898f9a
║  4619dcea2cf604b2fc8e8422d6e852d2ffdb65f5dfc7da929fc0a095eceeefa2d7d0c811522f3f1718c7c2100dad855b251089451958357c808fa6c99ec35241
║  ef7f97bc87a950585a1e11f3b2cee8c50acd1e38feedd69246bab9f993859d09e68a49b8e846f866774aabdc60f4d8431b9cb8896a70fb55bb4b6f3a7d438095
║  9a0e5a41f89a5ea3a2edecd85d1b6e2823c553a6b893e1fc291e439e875e9165c2dee1e7d18cd6e96c4bd8e45eab8b09d5a6beea1b9dd1ccd3a2a9e226192af2
║  adc9c99e9d54ab5a3f2efa60e33d0f8434ee5f8680792abf159c30a23fdd4944b8e3aa54b516341ae3057a4085c77ff6b0fa0aeb305f0363a33f0572be07032e
║  f5de5188f0100989059d5c8e12be4238c2f16b780f7a8ffc239ccc1bfc65289518a8147ef1091688819668f3c8f50d0f5bcc0ebef7766ac8d79c7ab86a3642ba
║  8e82c7d8ef239d9207821e0696bc079d8fffe5e8eb16c034e30e2703719a9383415b39dc459c876d472b1fb643b464200c9dffc0c431c4280548905f7b29897c
║  0457d73999225ad4ae28d34251318573a8646d10de64537fbe854ae9d529085fa220376ecb8462cfd8ef68438d5b30861fd256c4f41c46a2fee02ca4ec054293
║  9030459c7d7aa4705df48305d58f16de4f4ead939b99f2359c692415d9bbb821892d504bc5081a5973d71b29ede78af74331b28b898d693382dc2e4958473f9d
║  2498425571e24ae50dd18c8c835661527eacd1c84184f1da1a2588933ed5dabb276f16ff2914a78c683ab0996fd0f9066a9649052cf01b013ca8d1f2aabbee04
║  e41fc02237b614fa237256311874bde720ae3fefbf76a6d5e126cc6c341b28ff493161427e8d33c8f9e093986f3246830a1097a285abf63ab5b5ba98f1b7af7c
║  c2f67938e23a358a5714e1c1f7885854d94c57768aba90a121fb6afcf07bfab9ebe1532458877f6c13f83f1caa145daf1ab0ec32d98238304c703d0c515b23ca
║  a2287d75df03a7ab45c458cb69e8c0c2d18ed2242dc2ac9f28a0947c0b8b3a9ff0853d008da6737c82cd9847db81be0b902268829ae759e0c8d610fcd4bbc0b7
║  195b717d8fc6d2f64a4f666d7b7dafde34b2b4d1e6f5fa18355290d6dce6fa3949081f546f9fd9f4f76f759b081531465b5e6d83bb0000000000000000000000
║  00000000000000000000000810171f21292c35
╚═══ 1 ═══╝
*)
