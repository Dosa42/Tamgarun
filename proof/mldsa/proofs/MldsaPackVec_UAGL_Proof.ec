(*
UAGL ─ MldsaPackVec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* polyveck_pack_w1 of ML-DSA-87 (k = 8) and ML-DSA-65 (k = 6): the output is
   w1Encode of FIPS 204; memory frame, array bounds, termination.              *)
require import AllCore IntDiv List StdOrder StdBigop.
(*---*) import IntOrder Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
(*---*) import MLDSA87.KArray MLDSA65.KArray.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* n * k bytes as k blocks of n bytes                                         *)

lemma bytes_flat m r n k : 0 <= n => 0 <= k =>
  bytes m r (n * k) = flatten (mkseq (fun j => bytes m (r + n * j) n) k).
proof.
move=> hn; elim: k => [|k hk ih]; first by rewrite /bytes !mkseq0 flatten_nil.
rewrite mkseqS // -cats1 flatten_cat -ih flatten_cons flatten_nil cats0 /=.
have ->: n * (k + 1) = n * k + n by ring.
rewrite /bytes mkseq_add 1:/# 1:/#; congr; apply eq_in_mkseq => j hj /=.
by rewrite /bat; congr; ring.
qed.

lemma bytes_frame m m' p n r l : frameN m m' p n => disjN p n r l => bytes m' r l = bytes m r l.
proof. by move=> hf hd; apply eq_in_mkseq => j hj; rewrite /bat /loadW8 hf // /#. qed.

lemma frameN_sub m0 m m' p n q0 l : frameN m0 m p n => frameN m m' q0 l => p <= q0 => q0 + l <= p + n =>
  frameN m0 m' p n.
proof. by move=> h1 h2 ha hb x hx; rewrite h2 1:/# h1. qed.

(* blocks 0..n-1 of c bytes written                                           *)
op [opaque] blk (c N r : int) (F : int -> W8.t list) (m0 m : global_mem_t) (n : int) =
  frameN m0 m r N /\ forall j, 0 <= j < n => bytes m (r + c * j) c = F j.

lemma blk0 c N r F m0 : blk c N r F m0 m0 0.
proof. by rewrite /blk; split => // /#. qed.

lemma blkS c N r F m0 m m' n :
  blk c N r F m0 m n => 0 <= c => 0 <= n => c * n + c <= N => frameN m m' (r + c * n) c =>
  bytes m' (r + c * n) c = F n => blk c N r F m0 m' (n + 1).
proof.
rewrite /blk => -[hf h] hc hn hN hf' hF; split.
+ by apply (frameN_sub _ _ _ _ _ _ _ hf hf'); smt().
move=> j hj; case: (j = n) => [->> // | ne].
have hjn: c * j + c <= c * n by smt(ler_wpmul2l).
by rewrite (bytes_frame _ _ _ _ _ _ hf') 1:/# h /#.
qed.

lemma blk_end c N r F m0 m n k : blk c N r F m0 m n => k <= n => 0 <= k => 0 <= c => N = c * k =>
  bytes m r N = flatten (mkseq F k) /\ frameN m0 m r N.
proof.
rewrite /blk => -[hf h] hn hk hc ->>; split; last by exact hf.
by rewrite bytes_flat //; congr; apply eq_in_mkseq => j hj /=; apply h; smt().
qed.

lemma blk_rd c N r F m0 m n v k i :
  blk c N r F m0 m n => disjN r N v (1024 * k) => 0 <= i < k => vec_at m v i = vec_at m0 v i.
proof. by rewrite /blk => -[hf _] hd hi; rewrite /vec_at (coefs_frameN _ _ _ _ _ hf) /#. qed.

lemma lea128 (r i : W64.t) k : to_uint r + 128 * k <= 18446744073709551616 => 0 <= to_uint i < k => k <= 8 =>
     to_uint (u_mul i (W64.of_int 128)) = 128 * to_uint i
  /\ to_uint (u_lea8 r (u_mul i (W64.of_int 128))) = to_uint r + 128 * to_uint i.
proof.
move=> hr hi hk; have h0 := W64.to_uint_cmp r.
have e: to_uint (u_mul i (W64.of_int 128)) = 128 * to_uint i.
+ by have := mulc 128 i _ _ _; [ | smt() | | rewrite /u_mul W64.WRingA.mulrC].
by split => //; rewrite /u_lea8 W64.to_uintD_small e /#.
qed.

hoare polyveck_pack_w1_87_h (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA87.PolyKVec.polykvec) :
  UMldsa87.f_polyveck_pack_w1 :
    v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 8 /\
    to_uint _r + 1024 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _w1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 1024
      = flatten (mkseq (fun j => MLDSA87.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params87.gamma2) - 1)) 8) /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_w1 = _w1 /\ okv _w1 8 /\
       to_uint _r + 1024 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _w1) 8192 /\
       (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe /\
       0 <= to_uint v_i <= 8 /\
       blk 128 1024 (to_uint _r) (fun j => MLDSA87.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params87.gamma2) - 1))
           _m Glob.mem (to_uint v_i)).
- wp; ecall (polyw1_pack_h (u_lea8 v_r (u_mul v_i (W64.of_int 128))) (u_leas v_w1 v_i 10) Glob.mem).
  auto => /> &hr hv hr hd hp hs hi0 hi1 hb; rewrite ltc 1,2:/# => hn.
  have hn2: 0 <= to_uint v_i{hr} < 8 by smt().
  have [e1 e2] := lea128 _r v_i{hr} 8 hr hn2 _ => //.
  have [e3 o3] := leas_poly _w1 v_i{hr} 8 hv hn2 _ => //.
  have hR: reps (coefs_at Glob.mem{hr} (to_uint _w1 + 1024 * to_uint v_i{hr})) _w.[to_uint v_i{hr}] 0 15.
  + by have := blk_rd _ _ _ _ _ _ _ _ 8 _ hb hd hn2; rewrite /vec_at => ->; apply (hp _ hn2).
  have [hV hE] := w1P_87 _ _ _ hR.
  rewrite e1 e2 e3; split; first by smt().
  move=> _ _ _ _ _ _ _ m' s' hw hf _; rewrite uaddc 1,2:/#; split; first by smt().
  by apply (blkS _ _ _ _ _ _ _ _ hb) => //; [smt() | rewrite hw hE].
auto => /> &hr hv hr hd hp hs; split; first by apply blk0.
move=> m s i hi _ hi0 hi1 h; have hn: 8 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
by have [e1 e2] := blk_end _ _ _ _ _ _ _ 8 h hn _ _ _.
qed.

lemma polyveck_pack_w1_87_ll : islossless UMldsa87.f_polyveck_pack_w1.
proof.
proc; while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
by move=> z; wp; call polyw1_pack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

phoare polyveck_pack_w1_87 (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA87.PolyKVec.polykvec) :
  [ UMldsa87.f_polyveck_pack_w1 :
      v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 8 /\
      to_uint _r + 1024 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _w1) 8192 /\
      (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 1024 = MLDSA87.BytesW1.to_list (MLDSA87.w1Encode _w) /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_pack_w1_87_ll (polyveck_pack_w1_87_h _r _w1 _m _w) => // &hr _ mem safe.
split => // -[_ [h1 [h2 h3]]]; do! split => //.
rewrite /MLDSA87.w1Encode map_mkseq MLDSA87.BytesW1.of_listK; last by rewrite h1.
by have <-: size (bytes mem (to_uint _r) 1024) = 1024; [rewrite /bytes size_mkseq | rewrite h1].
qed.

hoare polyveck_pack_w1_65_h (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA65.PolyKVec.polykvec) :
  UMldsa65.f_mldsa65_polyveck_pack_w1 :
    v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 6 /\
    to_uint _r + 768 <= 18446744073709551616 /\ disjN (to_uint _r) 768 (to_uint _w1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 768
      = flatten (mkseq (fun j => MLDSA65.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params65.gamma2) - 1)) 6) /\
    frameN _m Glob.mem (to_uint _r) 768 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_w1 = _w1 /\ okv _w1 6 /\
       to_uint _r + 768 <= 18446744073709551616 /\ disjN (to_uint _r) 768 (to_uint _w1) 6144 /\
       (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe /\
       0 <= to_uint v_i <= 6 /\
       blk 128 768 (to_uint _r) (fun j => MLDSA65.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params65.gamma2) - 1))
           _m Glob.mem (to_uint v_i)).
- wp; ecall (polyw1_pack_65_h (u_lea8 v_r (u_mul v_i (W64.of_int 128))) (u_leas v_w1 v_i 10) Glob.mem).
  auto => /> &hr hv hr hd hp hs hi0 hi1 hb; rewrite ltc 1,2:/# => hn.
  have hn2: 0 <= to_uint v_i{hr} < 6 by smt().
  have [e1 e2] := lea128 _r v_i{hr} 6 hr hn2 _ => //.
  have [e3 o3] := leas_poly _w1 v_i{hr} 6 hv hn2 _ => //.
  have hR: reps (coefs_at Glob.mem{hr} (to_uint _w1 + 1024 * to_uint v_i{hr})) _w.[to_uint v_i{hr}] 0 15.
  + by have := blk_rd _ _ _ _ _ _ _ _ 6 _ hb hd hn2; rewrite /vec_at => ->; apply (hp _ hn2).
  have [hV hE] := w1P_65 _ _ _ hR.
  rewrite e1 e2 e3; split; first by smt().
  move=> _ _ _ _ _ _ _ m' s' hw hf _; rewrite uaddc 1,2:/#; split; first by smt().
  by apply (blkS _ _ _ _ _ _ _ _ hb) => //; [smt() | rewrite hw hE].
auto => /> &hr hv hr hd hp hs; split; first by apply blk0.
move=> m s i hi _ hi0 hi1 h; have hn: 6 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
by have [e1 e2] := blk_end _ _ _ _ _ _ _ 6 h hn _ _ _.
qed.

lemma polyveck_pack_w1_65_ll : islossless UMldsa65.f_mldsa65_polyveck_pack_w1.
proof.
proc; while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
by move=> z; wp; call polyw1_pack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

phoare polyveck_pack_w1_65 (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA65.PolyKVec.polykvec) :
  [ UMldsa65.f_mldsa65_polyveck_pack_w1 :
      v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 6 /\
      to_uint _r + 768 <= 18446744073709551616 /\ disjN (to_uint _r) 768 (to_uint _w1) 6144 /\
      (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 768 = MLDSA65.BytesW1.to_list (MLDSA65.w1Encode _w) /\
      frameN _m Glob.mem (to_uint _r) 768 /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_pack_w1_65_ll (polyveck_pack_w1_65_h _r _w1 _m _w) => // &hr _ mem safe.
split => // -[_ [h1 [h2 h3]]]; do! split => //.
rewrite /MLDSA65.w1Encode map_mkseq MLDSA65.BytesW1.of_listK; last by rewrite h1.
by have <-: size (bytes mem (to_uint _r) 768) = 768; [rewrite /bytes size_mkseq | rewrite h1].
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPackVec_UAGL_Proof.ec ◇
║  kapsam ─ 10086 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0a6f93980366cd50f06e50abca34281bea026297a70db8dce80f897cf5f779d120b054f9ae04c70577fe1ace06097779aef27b684a3e1b26ed7efdbb569f510e
║
║  bb4bcff8334e7079b0be5a231044474ff9a7476d57e377862f3a0776f38cc270294dfb5a04a977dbc50dd7751f6fb8981909d184a8df1575c357e817a101e094
║  dc0cdcc3cade4c18d85f74ed712ea5e96474fb780d9f3d160051ab5f1ff0e9a188a4e2dba56080d72fe0c07a3c4f7a6951c8e46545c14a38d796737e77b6785b
║  1cc78b46162bbc89a756c193088ce40ff426c1685163c800bd3a7ec4ee91e73760d215cb3160dafe7333aebd3109c4aa93bec6e97da0f2eefa82b47813ac558d
║  0c3992afd7d3672d15d09f5e74c3bfcfcfc3933ca6ec50433e71e4053b00e8f5e021a6a0948b88201b7e8007dc931dfd86d714120246cc1373996dce3f1c6428
║  ec0be8d712e412fb63e07f17041819d521bcd658ef06f3648ed83355043fa73c152113aa69c8c8302c193fe1f90087128188503dbc986dcd220d195da48e2a30
║  a16a7cfadff8d9035bf452be8a3a4be244793a7a2a14e5909a2e923d8990c141ea0e596a38af7b98e15727dc54d7e27deb923840e21dbc8d568f99c2068e2df9
║  0683d38c5e5dc9059851441c33d4f25e1d5eb3e07b1721b8d2277533e2b59828f5f98f64a1602cc8d347ff41f7e0a185b8a8cda2f0cece5cedb69b656239f36c
║  82c4e69ecf5c336572863b3091274116e37d60ce19e924d56fd3971d618dc32c6a6b4a8860a12e407e23df00c36ae416eccdb88bca9a22379b2676009bf299f8
║  c0e32e10e594085c405ef0a896b36d8c1feeb313353a3c15c081d84ad994c48dc28e93de87af56bcde133f7b12a2bbb93734689687acc6113e2f0b604349456e
║  d13b5778fc63bca1525452267accd1f6fdd487a2e9744e72866e4893986ed6437e77c3b8af3dd1d39db37e46b35c68926bdfb733a1c1b1e00dc8a317f6c0ee59
║  1ce6be16c14eead3a89a3de69642005bb4622987234e8d47942c1265fe4768b4b806317f0dd4430de3f5e037cdaf66613d22467da8325e97de3f68c6977ae44a
║  c2e28b44d85570eb07c469fa63c0dda92cb80f73e33c219e2d63bae849c1f0192c5ae00ee562c3e7333287f264fc81f8832461eab0438162b5203888302f0c01
║  e7876311bbb60f2f76efddae0c3076fd44512744cd72c68adc705612444da3bdd34139070bff0a8fbdbddde5dd97ab86f69867108d78160bd8e777463a1d485e
║  a031801b0778436a79176c58c499fd9f1d909203807766757ee0db14aebddc554a18d3435551f12e5ab621f14e39e6bd48641fcc5c0aaff32bd0594541100e88
║  58993b1fd2a74d1dcfd9826996669355c65df6cae0867b5476afce5326dfa386e77ebe4ead54f2dea054f53457f93617abd3d28190d85b3873197ef1f9b62e94
║  4b9f31433f383c0f25d09207a842faadaeb09e5194415fb7bda8d0091315cc877e83f94ee6334471e7bfa1cf50ebb81d36ecf6140dceadc99cb1866da7823439
║  57635c24dd9854ab54d27d8e32504072bfd46798cbd1412c25b420f7f28ba86fd5b3fcbd1f00815ae1ab0a439349b9c626ea9f18d24717ce0483b3a5edfccc42
║  57aea87a8216be4edd4fc53d9addfb680014e067d62f848515b5e52899dd2027ac3ffa2b4d0b2fd90097a337f1db5bf3c86a41c7f9ec5c60f2467dbf9c6f1666
║  a02923ea3fae1d75e444e941678044029d6af23267c94fcfd6ce073600c7a1501465125b894b60b64aaa552b82d2ac3a1baa0a4b7e8bcf3823a325037922956d
║  72e30b31524bf9350738d0afbbce5b36565b6cbf2fe1743060f529acce4f1bdd0a607d6a1bc0856ef6a380187ac3fb130b2bdd25e7088491125ee1d6c33b240c
║  c926890a881e45b3e9fad53e796ee3de0560aecd82ae1380b06d6af99c2123c80aad00e0a56aa754d18653e0db83a1610323e66103add93fbe10c67687de1449
║  3b838b5630fce2f51ccf1994bfab7a8a93a2444f0c3068c93adab1c301b79fbe93f99b558983986f83dbd8320de62e9dcb49017b598f2381ea68cae50cf97a7e
║  ad8a70a42855fce5f7617d5c6ef9322a48a8e73ce1315c08e73c8020e3e5ac8471433a0a3b9eb2e28e29308bb5ffde139fba614974b00126697389139c22925c
║  6e129eb4dbd12ac87844c3e2a948320e15dcaca2b54c81b4acc4c07f69c4a482d1b883c54599ebbe5a4b452e6e666d7eebef5bf02e59a9a4aa72cc4de15458e0
║  f49cbf14dbf0c0a18d6a1286a470e0b79bcae8f81ae242c0a90e8a12e3796f96d1fd96b952dd228db77c4d18f3aa3f15bbb820ac9e7e7809d3363784cb4d8061
║  d739107354ede5839c9e7a0798316bd7d4c16455f57a58cc27ca21e8442ce64a69119bd37eafd3b438a2811b8d3a33e7db3e4b7ab4ceef438dfd00ab0a895a70
║  4d3972dc9872b81ed8622890fa1e05c212c777c178da030495a1ae417a4b58492ec563bd5087ad3605666465b7f1e0a99d1e1ba0d1de274ce14aa2e76e01c9a9
║  5b452c8125e83bf7b1ce2ca40739079bf219f9236aca8e822351b4ad54c571e6ffdddd4f4f4cd6c611586632c8320798bd4cbb9d02990441bff4ff66242360e9
║  a382f2a518fb7240c5227c1f13457d7d48e352b5bdb9e9874b9c7aba22fbfcd4a5b8fa9b319f3fcdd2678699ab42aecdc73b23f1f5741a62adf1ab21c547bb37
║  8657a12aeaa85ca618f6fd3656dd96e6992a05581783354d94a2cb0bfb8d5d07149a891ac62a5005ccf533deec3bbb212e58d876c6c200d65eeb8d8542080e3c
║  65ad7dda0db80d4c1b355389924789d340f110e5d0ddd5d1c4ca1887863c9b8d72829454ef38fcee598a6d0d6d3814e4abcd7304b0a49d3be223f79a6748c4a4
║  499b3cd8fb6d7883ec924214e31bf0b73630fa5c79d57c86e9fb4ecf3f952af6286565f42c961fa34fe5adad9c7d073d96789cb17624a13b4ea8bfb7080995d3
║  655037b2fbc88a552382febd8a5095805a44ce64e697ca966f039ef57e406dfe4fa22a8eda2cc7874bcfad2be2216689d033fc80445b6512be5e57c9fbcddadd
║  3a25aa395ac05ed95839d6baeab4d873de4b2eb666cfa35c6212b4a25a94958966c661ca69f8b7f6819b98aacfd8a559876c3e73af29797d94e3ff2a6597606d
║  9fd7d8f89f82e8bac6bae61bb234f43276ba89f024676f662887bbe499b3f5f516e9e3a47d91bca647e98b8ebd9e86c8bdc93607a3135f2427634faa7a426eb3
║  ca2823cf3dc46742a3ff55a7cb08ff13aafc32764f581ac77b1379b588b9aee64260daf9ff7bc2808ecfdcf99ba677f52df20dceb5cf8d98b2e67255dfacd5af
║  b52f22a7f40b364f28b67caae95b41909c12976ba026118e671e7de9af254108fed779c4f08c505475f643b542b308e0c17a21b2ba9b2da7b3725ffdabeafedc
║  119f43525bee5993dcfa9ef228a8a25afc4f9caad0bc4dab746cee3f44af5306ef482c69e9795ceec977a065b8b6f0989ae36c512120f97337df51d0cce17d53
║  ae314e16c0ecd1c1c1d65ecb5b95194a3c6cbf81d3352e3e9bc3d6a6f892aac8a3f424a442a64f15ece5cbab4c615cca785a241747b0bd68c99ea941c8658598
║  e3a8745d1dc63bcf11d1647f2bfe1fdd92e7296e7a22a3aae6ceac74db312598afd3338314388a6ee3247e6eda3ea277f999215d6dcb190488d3e9d346e35e41
║  e8aa92ffc6c69af1cc257ed273dfb671f95bada8df401a405625ff63fb41480810909af3d32a3b0dc9fd0d36eb1ae174f98ba24969e105b859b38cd68f5dfc65
║  efc574265c756fb35fa822c0dc9be3e1b6ba25f728c27300d1955ecb27765211f99ad75780f4fb9f9128c8dbd429ea2853858cc03c67a37858fb64a507316775
║  cb0d94ba5ba96a4aadec21e4590da03990daa0c7a995e96416a3568d3f5c5d623716d5c476fe4f703e8677bb97e6648b63b264663cdb28d00bfb8dc852bf9741
║  383e292a6b0440a06ec7a1f589b344d30827b27612eb471a3dbeceb2db8d72493ca7cdac7ca0eaf03bdb59cad663fcd82470c6adde6136a28aa9f594c5dcec93
║  2948eac8997133b53c16d1b9fef24ec46049f900cc132e1c9e3f9d4fbc11f1596a389706c99394528be98de3aa871b2ddd344d0d5b9637ef8363d3f36da1ed88
║  408b1c640b22ed7018fb69ac9d4967ea5e0ae30e9d90a91783dadcf3e07b60428af2e10ffd8850d61ee0a0f99c5304c0775f80d621b38d980ac909e547e2f037
║  68cb83900889687b14a8cf8b1850b0a9e39f7434cea55b9ecf3f3846bb925af17c2dbd92535b78a536e65f7aacee046656b20cf08ea95ff801a81e0748f7ed9b
║  873fc5276f82f72a800863ec8dc9978dafc78089d601e871c06f9f7afdd07ea5dd25563d7ff373926cf789a17f54c35850631686c2822239714400eeac9a72fa
║  18b60c15742cb63eccecaa15f17c4de3b50448515e2e8560b878a7ca3e39a41064243c0cff7905e5b694d24bd307f9f898da102d224400b0702da2438af95b83
║  57f0c59366c6cb79fc6e2ad7b5fb21bb8153ef4abb334320592de76b6f4762231bcc2330f92085cdc51ea1eba7e715b3d77b7b050eee72c0eaf1c47934df6180
║  30a1958aab49ace394fda7f3824fd0cccc915b7ba6da2657c07a797d3392cd690900dd4777b445639401a55321723bb78a3ad43c17813afef19d54f3cf5cc496
║  42db0c6fac3241f75bdab95015f547a66f85580aff0dc86bba46f8a80b53f888e834cf8001d70242e8bd2c747a416326839128a2daad06dcdddcb65ab5a49187
║  716bdcb52b8324f9702a6d43ba0a38870017a1d1e81bdf989d7cef30b10b934db710746e2a09851b437c7d51d4357e8a0fd129ed1914923d74b51114a48282d6
║  e6038dbcb9fcea6c1226df917d0503ef906b104536937ce636268f2b17af1f166bfdb25a50f37b6058039e2f339c02fe867bdce9f2b3a45e1e29c7c0c69f7792
║  1efee661c999e0fdc03da9d6d5d8bbd56e0d1c807ea505156926753d043af924b4aeefbd9868b402ca1ed904506e7bd58352448c25f5242cc14735726858917c
║  5cd4e36227f4fd7f4a7e2d223175189bbbf2276f62c2874888600bed0b0c05e538a706639aba087af8a5a86d87be9b182e28923be57f990b8a3ff0740c73b2ad
║  2d8859a6b63c98e6834af484afbd43b81a861e645e6a4eb46c86b4cb9312264dc751594b0ee858aea9ed8ce4ef8941283855719d325bf50a51c77ee1fef2f3a3
║  e877222e7f06b52a49d483255bc1c4e9c6607587730f4c0f8b6de22da771f25ef509c822124d9496be5d8e7be843f19081cb8c6678364275a1f40ca05d43320f
║  8843b6fa957cd7301d5d3091391033e6899d37e95ff3f02d53c434c966e7df99b0e65f6b7418c7887e1d1f004fb69a4faabcf53820090d905e88b8234d77770d
║  9be55dcf241a82ee6c5d5f40f228d942662b673c290fe9ce9bd6661336b162005e8482e345fcdd19f47cf8550820988c94b17d92ad5917bbea5ba808072abce9
║  02522fd82cdd55d26f631524adffedd2413a47e756ac7a2d1a452c9088286d1ebc2e79933ddc7c4591dde5cd82edb62de31ff7b9cb20ddccab7fbb18737688ce
║  d808d615cf94f6cdb572dac018a0e2a5971e81033abb560967249488168bec8ce3b0e0dc9ea5c994ba9af878a4bf1b112c1390f72a80b29cf211114503733952
║  3ad7b0a6a27230075e37be113dc2e5e96ec6d4b357e7a88ac9f475b781fb71cbba051b659f2b502f80609c79e742ac93e030a789132a9e093f032e045d2995a6
║  c5d74bff34b2bc9cfda444fb4ac91c418341fba38cc0291acffff286b9a973c01698a979dfb9cca92e039502620d5f750d29fdb4853a4ee07d2cd0f96c467fe5
║  214e69b5221afa0f60d638ac0c93338ec8d5499b9b2327268ed3c1c211ee3997ed3d48ef8b8e67165fd00fd175abd82c666874c19cd6c86bf15bb19517c6b0a0
║  cd71f2de695444a75a6cd9a261b5f15553e1c3c1b55634f689664e3bca5b09004025c4eb4ddb1f9e7be0b389cbd78e8aa057dffc873d3e8dc79562f886c33f7b
║  15a2b2f268354b0d4964a840b93db56abc1a1a42792964e02fc188670af2127e87b31760dc7b81b089d69761fe94915cfa51435140a75bce8d0bffc4b32ced09
║  f577549b7a086e6c9801a7e6c594ae95ef8707eed85c688e43fd005695b574205977498d37ed118aebfe79e39e7d603bb6a3e3b1395d565375dc4cfabcd9965d
║  ac2be43c8e6061e325951a7db8979ae90c2747c34d61552061b3457cb4b20f1f778778e23ccc01550f3897277563fefbb8b62f37a7f7398be516024c116dfec3
║  4e825c79add5aa574e20993963603c65f542dc2d6566412be018aedf8140257ea5e37d0a5f0eea81b7c7eeea8b5f9978418deef86239727fc79fae6464427072
║  62d7bf86106f9c2d568d7a0f8bf9bec9576d900b9a69cd47fccfde0ce3d60c9d0e292ecc941255e59766c56af6edc569de77e651650ae258237de3a9aa731d71
║  0b7b97aee4f2054b4f5d878c9fadd4151d676a7892aac6d2d30515285e6467779cd3f0012a40757e7f809096a4aaaff92a444e5e78f01a409fe7317fb7cff6fa
║  0000000000000000000000060f192330363a40
╚═══ 1 ═══╝
*)
