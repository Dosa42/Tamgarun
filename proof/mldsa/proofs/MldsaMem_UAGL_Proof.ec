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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  44bde862e839f87ceeefe7a40f83152a357f5d8a1ce6a62c5bde0a57f155004d8a0edd6631664a4f44e6413d23314b4619b0226939e8c5f99dfd9969a1180a01
║
║  2f2182b11b0bf4844e969111d72b96dffe33fe47fe51ad683193a100b9c28f021fdc6305e432c559ca220f6823cd058d2902f6ab66dfa16014eb4a575a0cdde7
║  422f9c585747eae8dc6adffea686624b1900cab873b47a8a38ca354c2a0dbf905281ffdb565da61568fd3f79b88391131bfa7baf849e79843ae77b96ebdfaf57
║  d8e4d4c57a3de9b4c95f37cfaceaf8f903132842f486373670852aad1f1631f2f0af286da9d82ba91150825a893831114332733c8e8d4df72aef3c13189b2fc5
║  986246501f2d35f90df95775981384647df91b24d5d887f761c589ecd8cff604063ef86f5e388da58c0b2c2eb825df6ddf149ba71aedc856b601670038d85091
║  61e33f3c61eb455cbc6c04ba609bb27ed245609aa58f6ae3db12ad26dc0bd535714730e54c1e869565ed61aeb4b339e7914b21a74e22e64a4e5a1aa8de29f00d
║  b91b6dcbce1cd1cdad01a71178acd14a9a06ac5786d6e8ffb1b92127e9315d3699fa3401c408716d8908cec0a0db4bb3abb914300044e2ab341e74ff68a9d5a0
║  6eb0cbf88a3f25e4d85629947d9c10f8a387a21a8a09369f4936a6fd5983808293524ae6d3c84bfe30390ad122a9b01876134b3834c2e340fc95b7e46c7d4654
║  3fd38a989dd49196d69fec2d5e1d83286d8c15b8b366ac22cee1032ce04585f4244cd9a6adebb4af6ba08aea23dc38df1c6314f7a9215ccf2098401b5490c50e
║  683244c904adb1c0b520b7e953fe7332dee7ae9c6a203e273030d38dbdd5b51ccf2d063f696638bfa2552aa68998382fcb9194024050bede0972939731d90d5f
║  4518c53e5bf35a26a98dd09690fdb1871ec16e31324f712be95c4c855546e67ab9f5fd3ba9de82fd6464b6778a0a4e823237ebe55decb5f5f5e6e4da026d02b6
║  35446260c1c5afbc7fb4d7976c5660140149743a9df136df7b51d033941641202270cdd85e4d293e594bca3276cee3956786ffa1fd047db11c81ed7b19eb7ac5
║  31e719386f2ad9d8e8b1577d8a7b778c5feb2e8c7f7eed3110de6a22970095839e7262b26f1339053536f09a890ece1957d08f888ec0cc0a71fd2e6432ef9c68
║  35f81c82f5b749aedf8f47c854c6a579c6363a2b16b7960307cea54104872b656c98c6e0868af623aa3340300286dd67a4da36d3c1914aa5da1155ee1b4ade62
║  2f65c25feaa07423aad5a7ca07170c640817aabce1e170dd25a5a7b6f13c98cf03a908ce96f0850fea6cdbf1c357f28962f9273d7f1e06221441de19b9641680
║  c551b3da583e3b99f5d2f7e5e25109bc83cf0c2e01cb882ac0e1a0c26f5e1a17867fee007bb362207cac7f769293e86d23f2a49767ac75a7389755782f9c6da5
║  086904b4c3a895553b2e064659fb99bc0f2669a79caabe517c22fbfb073723933f35295a598e8f696cf17435a0c7ba3209fa654a86389ef6fd44107b720ce33b
║  856c691318ca7046345c8b38503526fb7ca7e2ec6d2d1e2c4cfc3243814d589b81fd604d388d3d1f312c6a73e38afd99bc77a0a9cd837eb1eaaad1b92ac29472
║  904a5bc86a20313c8d05e5715a1e8fea7bab7b19d09f163b903967d37dd80c48ae7666b356561ffce4db182b0916a21f0e3a7990b956ab9c1bea6d233bf61b87
║  8f5bc6ce2e0dda185291c354f3a4b74e504c9ecda4a3f404ca1cd3a8eb45aae864d0bb0513bf68436159d7ac2b6bab4c8ecb3252a96bf512c0a20b9186fdd8b8
║  6f7143ddfb27150537904bb60cdddf5c34b4aa6391464ceb086ee09c0bdf680a86be61b4cac4f841103d6643cfa450503ac60b30613460f9e0094b9c700716ff
║  4039f8f287434feac8503fc0cfa19a81ec767ca2d25665165d0c97054d50baa4f43312a5d662031567da4580ce08c5c36819c60eaf7738529a9968929d79100b
║  03780d7833aa55593267434d0e9dc6a5dc269d39725910106ba9df70f408d53283c8e1250780ca50254305e32b3c175fe8ecab2865aac04a77fb3ed0af734bc8
║  b32437234e9f05f610014e801693c902bfb03189450b6d7baabb481d5c28dd59763a59ce45d81180e122608d73eb209ddc557f1e77cb93ea8744c054a552a076
║  92361829c2e66220d3c5ad45850725db8b42dc180f9cac193628b7fce4ac36eddb875c3bf88fba3e66261260154cc9bd9fd5dd6729747059d141ff759b17f318
║  3dac866212208cd6ec9e8c7c84866dd5fefaf9241561d227ba4e8556441bee4a09d3c9da69c6da75a9dbd082289a08ba5f3f67cdee9622ea33a4fd2c0cf71729
║  ad1d4421e8df20feef95fd378058e1a1e3e8f0f832961ec0259d6118f7d9ff9d8f4b012185204f05d087bae696ea9a7f0b82acb01fd87845ae72bb751bb20ac7
║  834b50d4156c8dd5a9e281641598bb7b571da1d6b7e536bf085ecbc888efe42825b006d5bdc6833a6fc045b9d6f28c0ee19aae6f30d6d02cb874e71c26fa06ef
║  440d20b4d3752ae9d393d840c6bebe7b79107c8dd6433ab234e19029174991115af8cb7fd95693b0b282e5111788b9c57b11cf8e601b3151c3cbaf7a039023ea
║  8e4d6e99d9a49ec31d1f6a7b35c5a7530ffbfffddf047a400588e999e2118f0312f7aba6446a1a2cb7778fd68c3f33863d830becefe02358a67c85a9db074a43
║  15641ce0fcd76c8883ad4cbaa465bf95e6cde77c7b64bbff81096fe69fc42f409c867474e5effed40ddeafa445dc7f7a6464350667b30a37e130e29b843a5cf2
║  4118fa4e0f4410d9a4bdabe4e74a00caecc71b1a56ed8917ee9350209dbe24cbe34f1c4a0b4e783285e1bceb1e4cf613aee52e58d6b58b287a903d005bcc8933
║  bea1134b36fc2159b58ca9895cb4791d1267b760d2e0cf82e947ed3efd9c83a850440d97a61b438ff82ca0641246e9935b23098cea70cf165c160a8de8c32fbd
║  194006cc08e09c05833ec42fc2d2abd1bd2dc58f96892e04ec231e12ad42157f1da9be5845fd9b5669d90cb352b45ee505b7cc110c9f43e335e4508d58ed291f
║  f9a5ad62fb93f3df5d58f5ec73b0509c34d5e45847d127c87ff8c3820fb399ef760407833d3ee6d02e6cd281c6adddfea5bd75ad3fd71e926aed4678573cf586
║  b9cc22155a25972d91cd36479500ae3c6d8cc47d75a145901312bc02b72d7ff2b37ac492d0a9deec440d689c50b5dff3ba337b482935ff8e1778ab520896237f
║  6745126c4be69c6a416b4e39ce92a482d527b18ef1e08952c8f86e7bd4fb289a744ef2984a07cee1b96fe341948bec64653ae32818ba3d120e888aedc19c5190
║  a00b1421802f57afb9c43adb3e2d837856de286bef5323d3eee2f65c963f662039861ba22e42125c0a2250aff24a4d64f885a2ec02552a9e398c320d4ecbccab
║  60cadef99100c6c382221d605346a1585ba5fbf2e05f528c2a63a58cf080665c042f68791e6c7f529046145774878f271c8a520b8283877ed3924e22461b53ed
║  9d897aeeb425fc91a24ad7825da44879a9327fb1e885d5484f493c6d110f24301d4e5d94816d1b28dfac53f70bb10949e2e9d2d766bd18d48fdc871ba0f6f44d
║  6b57d6cc01d12d4ccc48d319ff251be27c00b6f60edd04879cb3db52862a71462f737502c6ca15286dd4e29d541a6ad35440f6d25a4ecd90a1d508464bb2640c
║  0f4997e1c9935b8dd3ed156a5496a7d8089ea39c3afe33b315e7b62dd1cfb05622f38a7f1e626e4fd1c849c02f51eff43c4eb4433281a83c6f990fac7787c4cc
║  f6726abd429eecfbb454c703d9b147328771de8dabda68498492b55adf806fb4cc7c9139537ea211632d95d162d02bcde1ea8ba5aed31f0f838c59ff294cc89a
║  308fb29287708977b2407e491d532d4fa55a726449ee8fe036439a5f40655a0ab954fd6a8dd3ed0fdf10b97b16d6ca17393fd11a55552fd0e1f67ba5cdc50284
║  dbaea7b5018d2611148595bedfaf4260ff86d0d15280cd1f8225e6d3ec076e65e37d91a7dbc84b8997188d62f8c22195f43e98607e8eec1bc49fba1028a50f00
║  a2d1ca6abb3d6d5013580ea952891465849b079bef884d0e316763692b505cafa142a1c6e59b479281a7a9e0ee583ad293f88c90a2eac94cc7759fe3043e84f5
║  5d548f8aa852baf5b5952603c79b175cd44e91130966b70d045bea52dbe5b761064b520c1c01efbeba6f4c59d3f2b15602618c9f8f4917e9ea8818d1ca5982eb
║  95c1281bc26d1343f4c4658aa2e34cff6daddeb76f660b744328a82550aa85bf02ca174416b7bba31a751430d95902fe94eb54e9e54ee0b2a065f27388510740
║  e5dd1e549f84fcadde0ab1cb7f67c749ad3c71ece897c8bdaab3c7f48f483e2cbd1c33c174a5fdca50a0360d7a4a8199c0d84f88108c89dfa61d89b5a23b1036
║  711c5ab7921d522f571a9d849b79e773c69bc4132b993ac88baa1a9a5fb5c4d44ac8ba7db201a23fe694c0e8a09de3c2aba13155c31ef3580cb29d4b005cba68
║  570037e20d28aa09c0cf5b69a2233ad67081ecbd58250437fd635fdbc6cbb588a00ea79149dda205bae3c27e82b94383290bb3c29f4009f54345852636fc434d
║  7d39e8acdac48e959d49b8538f62aeb624bbbd50ee4b5e99ed9e58302a335975b86c36d0444f7cccf8bfc977e7e976ca91b2b4c00623b82ca024d0b3ca36a066
║  7fbf0b86a69951c027e25f9b290751fb7c02effa90e2eb9c4b7ffa2b6b136489b9fced422343ee2692539299087de9d487f46f3478feee1c5f56cab4ff68f16b
║  dc79a3194f4a447df6f40ebc0c153a6808d17179194db912fd9bd80ae6a11ecb11ba6e50aa0b0a678e6d052b7262931714954e79a564a1621bc7fa7e4ad4165d
║  6b93285b14de5f5936830d6e10b13afdaa468f9e049d2f981fc0c50467993874d3680f0acf3cffda8130ffb2ccb15b04d7ae7401b591e4fea8d9e8cb81f7193d
║  3258b43f3a64660bde1073686ccdf619cfda9bef30b5d24068b014290943420d440ac9984fc0e08ba50d23f0fab31e96318d48a60f6ee49ddeaa1b6abf5766b6
║  4f7d1494d314611304e5f45feb4528493bd51d44abc6e7ef7a0dbf9ff3ad612077979bd9e115add1f1438f6feb20f67c14c15fbdf889f2413a6e9e0272659983
║  f07850a1be8df18a530dd6b63ba0d4290bd6f25e0c2d4bf4e5d36f067eb47129cf0cd40ca8dabbf4a2fc79d4fea6993042026fa51f25d7dd6cf0d3390c260c76
║  bb000e6f154e04a08a06e5798889ef811a3685d49d0fdfb1174cc6cf7d541082f32b733c03a2a1ea4e990eb4cee5f3be679cd7d9dc576e54ca59a52c5ea4b7a1
║  f2011cd69032c07c85fb637a336e19bd4eb5dcc48598971612297ecbb29b08af3f181cd5a8b01672ca43325a1d5ed5c25918ff81130de34683cc6c83595e790a
║  183381cc7fc157dc6267750e7ee7a9975f44529846a7ef79805cc4113b9c13dc4eb3ffae4af24fee5b14a2477483d44124cb6b167203f9fc4492379db4847557
║  94eecf639958c8d90aa6edc40da42df6753b67a12baf99af21686bfa4e0ae002d074a5f10e22fdbcbfcc73afda7dc47dfd47bb52af886351d0f42c6d9fc189cf
║  dda2e9fcf2e138986d93dbf1b17d47aa6786750a9380f7a7b9849fe0e4a119c80c418f1005865c2ff30194c0e7481429ece0303a59972325b8a2476bd309c625
║  3b6cb9d9a6d6592cf77b8edb8b51140b13795b721bce7e77e5e2737d62c82ed9c4747ab44e643a14f4cb74d41c3a5b9aac7b4cbc53a21a9996a3fce6adfcbce3
║  c235cc8a4c2eea05a8ac4c783e8d40f12ec921f03b4cc9117debf6255fd3c1b7121e0084e06cce76b6a5d61f8be4a33a7e441288d114d70e341ac9b9839f1aae
║  98c0735510b46b5919d0a8ff50ab2c67250aa66f7bfdd195e6f9e7a481d7c716ef495553e104339b14de7b5d282941f3662316b32a04917e24712ec28a0cf7da
║  41d0aba61a61a696faa4514dbd1470ddad7fc61c168a6c8a76122072e2726f610861fff418ab753263c13e629ddf895dc461f2cab91294780d2e964903b33e9d
║  22600d821585ff4b08fd222f173ba8facdfb580f35a8d9b2e658d4e70cc9c9481bcfede18f20135d0fcb2d9c196100b1ab58195c003ccf0a49ebf39b8c8eade4
║  d78e263af9205e21f6f1f14d99bf9ed81bbe0b3d4d7d741bfb63383c695bf99053620c6c3a6d88bfd666816a5cebbaf5d593dde5d140cd939eb39243502a6a84
║  eccd75b9686b28b2585bf78007dd5fab0e40bd4ea82931e59f7d9b0b16f02b0c70b89bca70cdf0e3be8f33bca718eeed70d7e4bfc54e010560d712d746e94a7b
║  77fbc6094568f86a356c473d84c1883a289a64fd132c5e305d673dfc3becf5fe89fb63938258aefd77e91ecb5380090036ff4dbd05e081ad7128bd847aa6b088
║  272f237244eb6d87c1de70b0dbaa9369dc7fb92aebae2c1631f6ffb90020ae9bdd3aef5d71a1dd0bb67b7dbc11ce77b9645a3d070941e4003fce0848bbcadfda
║  366465a7eced05239cb9c5cbfa19b0b7bacef40a24273e5558dce1e7f8040a254a8aa7d91156576b8daddbee07396b707da9c6083e73d7e70000000000000000
║  0000000000000000000000060d131d242c3338
╚═══ 1 ═══╝
*)
