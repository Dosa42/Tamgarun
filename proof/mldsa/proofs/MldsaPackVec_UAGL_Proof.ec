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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d90d901be8a2774172eca073ff3102bc499bcf6d1bf76fcf67d18890345c78fa02bdd8cd5839a809604035f929c9f6200037ae4a4617729ccc73d6e331758f0a
║
║  d525d564cef83787cf654b0c70e54e08b74d435672be7d4f2679a13bc0d0e4ebac743f7f2b5cb25729900ac8510031f6e5702aa874ba8e7dfe91a59d1f54d5aa
║  553f1c808ba71864ea51ccffca8d6f3995fee0d058bc3d8db1ca2c680cf90fc7cf165f0e15e37a381fab77e6706d33aa9e20ba0a5011d938aff7aad64f9e2f4a
║  b893ac9a01339fca5ea164c0c22f193edb71310419e757cc16e83b85743a4c4a9c094a3cfbbd948d14193f3e606fc5e904cf2802ba29b213c79415f12e6516d6
║  192af502d5ad1e65508c41335f1dc881f731390b356cb2d89b2761168edd115e3fb32b5814c484f39ecdb34fe9ea05b88fcd567a2452dcf6aa657a36f0770f72
║  f856f0482f376034295e1e13847d8ed4051ad6e301b0e6ad758dea692d84b4b5225dfb4b832b76ff1e7992660e761e14c20813d91d5ce31e38344e07a9017b0d
║  ee2f640c912a25685f6bcf8652e40c3c393f2784442ca030434e2f08a8e08ad5c00a04824514cf1852641f808bbd0a09e46b5bd22361f41f649ea08716503d72
║  a6edea7835f834d71d25da1568b2ab9913c0031520d5f14bf87573231841d6bde597bc52aa057bcc329e1b6f04216c7474c57dc0e94fdee6608096cdbaf5549d
║  5bbc435ef2a8598d124a960eb12a0b1dd63544a1a50b937b509ee96cada441bdc04c69be4a807cb251241a7c3710283ec6c22ae497e20c9de98f816435027818
║  dbf5998b3220d4f3ebf4eb665715e6df8d9c194c2f295f429c2e75398911dfce88b99f126b56bde19b2603a736f5379f363c4d32a7f68768eb9e7f37afe62e22
║  0dddc209da5a8a79e7920107ca0a2a5fc52025dcc8755426219259d1fc9fc4837a7175b9f9b5021e9cfa931697bc8c747618e5ea7af17852cb9d275022f872f8
║  2de9d8eef54e38e0cc329208c9695a926a6b8780fb91081a48a6b105f5bcdecdc705852cfaa879016f6599fff0e23b7a6aa1772895b98c15d5da30d3d86c24dd
║  620ab90c72445800370cf75622124b1d66d77aa845c44d08db24c9089613a6654b0e740a9942349ea602a51eca89c35db0c501f731cf3a069beed0ef3f841f6c
║  92676cb828e7693dc47f15c2164a202dc6ca752cbec6af7613a1261f1bfeacd3a5c7497896c8be0abed68be098356e0aa84c65df71118ca3dbda5fa5c898a419
║  7ab7ce586ed49e18e4fb1c6683c55b034e5bcf4f63f8fa44266713ab1f1f66bb9b1270c70440ac8549e92fc23b768c7123d3d1be29de6ca868936c6b403e5014
║  2fc02ee933d318dbbad153923e677c8c4fc00c4ba5d411ed9e3265f9bbef6831bacc1bb9774455e9dd435d63c612f56f189015a748a8a09c1519adab5ec8343a
║  a24ce8d253684e5dda9842bee046df324a53c710121ad3e5d1e5a0c9e651b8b83c43542582b1d3c81bc79e89d5a2b31f4493a7bf77a0141a5854e90c0f764fa4
║  63aad98ec26c1106024e1e0ab606213b153af8a1b398aed736928b645b01b3b6021cbdbb4d71b8b312402d06f1e8b81fe35a76e1bdeaa260e38d41b0c4a33560
║  5554844b6a48f419b30a4b7ebb1f51600aa12f6282b226dc05d88abf22b505bd1792fa11a7a8c3c9f7cca8065293992b781b18c05e77a633e62856f708663f8d
║  e004f0ff607459523aa0cc0a3572b78c3a1e1d6728b5f1fa361a2777063a0f71bfe66779b5ca2fb9bcb15d8d41eb1cd905fd5489b258d4f515a20a9532800f48
║  c17d7d7793ad29757ae9e3d523c9a836a45b064bf83968e6ff9ba0c5a82bf1cbd5278f46ed5cd9b579aee75a3e6012a3218b04e3108bb2cc6fc38dbc3dd145c1
║  ecbd792bef08e3dca7799a5b7a391e3a5157ad009b95feecc2b79d35754ac58dd9042998cfee08fe6bfab7321a852d2965bbe5649f465d9f4202bb040f1cab8e
║  41265ef88fc294f5d9fd5c8a6dce8dc06a7068891b961abba6865a31bd09ae96ab177144a1e995dbd7f0e2b904e8d725e42b1d96387f20783c32df20c9e06f0c
║  f45d271f4649fe01bc50e5d88c938ecd2d9c1e5a5bfa8fbb0ea24deb6b5f5ad1ed3074acc1afb54cc43ba61e6589b408f0724e87e7c1cf11c7fdd7cb392d6811
║  2fb38e0fdc0f8a815275b871e1418cb5a8618997d3acbb0cef6a63b2054d58211231388b244fff68ecbf02084445eadf4aafc4b2f86dcc688e1470dcbbe0fea0
║  8254ebd4d9934e8008986dab3d3a717f9b61f5a6316421c05d7640437d22405282c0961304a3abee9acb37b93635d7f5a8a268a32dcf9a3a5cd84ebf908461a8
║  6d7e8e9ee5c5ab3a3f5e4555d8fa7fb00e980556444183504d208f9b6931b2a96a70df96561f3980089f2a8142d54b473ef67f40ec50946acde11b14dbeb75a1
║  e2b8b6fdee992ff7799f28b80cb28a08230a6dbfd406ad70eb17aa0a6ec1f6c5cc9d9d5f585dba89058f311ef33440482a50014efb462b59aa27b96cd94bf48a
║  a1b192c8ffd9891a750c24279f36bc9169dac4ed0ee90a042c7b45b845aeba2d7fdb6ec1c93c00d13d1ed0ff6bfc7b075f15755dcc116684937531aca4aa2024
║  c399d38f5e386454e9dab7c425a2682dfa173dbf78448655ab1dbaa108b3f1d5e1aa74c5de6f8342ba615f7b9a6d9f8638e8d58ef71c6dcf0e202fe07648f79f
║  156bc5b512b7fa4cfc2a424c8066bdfc184ce29700676a23232f9d0a08b826f0cd923b438366cb9c413dfe58916b1cea82374a789309de749abb3a915a481b51
║  7b8a8d75bfeb7d8e253059007b384ee3c4573ea2c4dfa00d0cc1c1ab7a52e859b5e96d40e8e29b34c5c6443713c943afb700f173fe01a639835c3c6d4a28b2d8
║  47db9c7a0b4b96d895219b9c6a078caa08b478bfe4d82e5e0cd3fec8b6e5f6f4f75a354d76629ca53f46787e79593254e11c7346c87851076a672003ebf43ebe
║  fd7ac69279ec63781bcc095e0df419acc813b4bed9fb6818e8e0f20479348d245e9908165ef7f3385a076a218241df151c9cfa454bfe339e4b11e1c2d507484a
║  b974430b0feb0effb4c9a329262e534fce324d134d6b448547aa50fd01883a9379f72e7da9b94ad3fd06189aefcbbe1061b18c2b2b74920f5ca05a377bfd0ab8
║  03348520b3a6a438eca15ba2a38fa1a4c98a8724a6731cfaa85e1a67bdea6879d1bca634703e996c91f88f14f0e39a8f8ccd370cc263bb9d28d8d011bc15b3fb
║  d084d481a95ebff34f12bd5a5be36e6ba8499ee6a6b9fa0b32630f061caf4b2f5cfcbcd2aa3814137f82ca8f54f029cbcb17e13e9500fca7fe5245c6b2c6d4c2
║  2ccb1f52a900f8b0480a9bafec2dd57b7c4cde9fc872d9618821ccd39b4c53bf66a49d1bab6285d5e07615abbfcc45b78e25d954b30d57a81d4370572e9f797e
║  e4badbf36bb6a0ef6e838e93a73cb8ed482d82dd2917af8f322ffbed8e79fdb2bc1c33b0859c46b5a2fbe5f04c44df67e7c172b8d34c45a357e9572026b742af
║  8643283253a287c4599aeba928df7408a67ddd959a98273f675bfa5c81884f9d64d00268a4fd5b31d61f1de6bb1b2e7df0308fffae3c512e2fc8219f5add2c99
║  b993d7de95e25f3cd22a870d816be709a5c127f714daba86da77e6dcabbd8e5aadb22c5b9928e943997b2aa3053eeec6ca14ceffaf890ba055ac62a71b420d78
║  696c8cf7f5464441795da8e3b1be3b754f50c77de190b035e0fd6c62e61c63710e24f047e048c5a9cb5bde9f290c97b2f70bb0ed1cfb20c1aa5bd234c6a766ba
║  67a467b47e68b7e52c429972d397114edab2dc8712291876c8603c48b7b36ce770ac13c7c1d1e070ecd6320d7f18b5af7fdaa3b607f250e0b0f367c7460177fa
║  5c44629b9396581003d64dc845b505ddcdd54374b872334e5c70746cd2c534791d37aeba2fe392cb4038b1d74d53d788c69441e49340b4155ca8b56168520148
║  2363fb8cc8e1779590658fed9b4fb8458f09c0692867094edfb3540acfc4a7ee19b58e11491da826195064424052837f10c72a91ed80269ed170b4399e877952
║  af1ba4f34c0b107d1bcd53bb56975e458bf9e79809b2ca402594bc8245107c634072ad4cf67b58886e7318bbfd1517e328e152e32384a43c05fd6b45734aa480
║  01496562c140742dd0e12e29d617a864c787d9846687aad4be2679ba72e96aa92ff423e9c745f91e9e39f669d293b95fdb8c957d917252714756fd41b5c09123
║  8ab2f52a8be11311f448f17a5e20bca3f39c64deaa36d53be6983bd0078b02a4630983fc5c22474bd2162a3e57706f39b1a24f2ee73057bd38c816ef2982a34e
║  d00092314f10c6b93eb1e79ca07a9e84843250c005fd41147834c46c74ede978bdf36c8fc41ce356d216806adf4228cdcdac8689625e6c7532fdd08c4b3d8558
║  dad1580cf8fc24acacc9309e688865d2530a763e756b844908139e47db4db71c6e24d4fb2b99ec97e71bdead606344746f5f9bf51d9eca942ceb594bdbbe19b4
║  39ef771bae45e4a5f832d981034e29833540c8fcf14d32e59365677c13d31711f6af88528f73d648a64c8aa092f230b7da77468b629f1f380ccd375c5f446339
║  bf33d1d294913c5b69da0629436e8bc5fc10f1a97864fabe480d52d1a8a539369c874c23a12fa5e8009ea35b77537375d5b2f357d4ddb95c5faa4acd22d94634
║  22eadd920e380c83059a2859b43556da93ff8d1bcde457452528f858901b26de6958cf8b2c34331c514ee8ee727fa6c00c350ecefeffbd8705b3dc91482ebd0a
║  255b69ee66db8f0f3c3a8d002a46cac2118acbf09395220f2c428a5fc4a52416aab213d51d47ae2b812b8e65e2e705c9cb1c8af7e0c4d130ff3ffdb4497e60f1
║  74d8dccf083c8ca68febd20d0bcefa2fab808f0f1f65b25e0159f9e51304c34163542fc08a49a884ec0f6fa13269cd943aeaf352e15f89e6fce1d96cc18070f1
║  948d80785ef438cc78dff439ee0846137a5ca04fc0376414319c87fa49323b76c1b6a8fd72a134a076fdccc641d4675bf6641addb8e901af75052c7131c57103
║  7b95f7351b473d6a793dcac19c4669a48222d1be0720ea9ff67597a6f2d8648b9bc66c6f35de60c95b5566717867d0b951f2e9b416b5a2703b54ed803eac04e9
║  5c1ecedfdd4d6465727fbc8955af180c5c76092a729b28b4e9e596bb3b8dce2a76edc09f612015fff9c5626004cb4c5c4ae84a36d723c46a7b475141929b0a6e
║  98d501943c788597f479b3a303359b2ac8baee7e57f270749cd8bf0380a56a6e9bc21cd68611b1fdd97052361746c0d1537258d4c54630e498b0d5bc834cdde8
║  2bb1696cab2a3842ff25fa329b604aca62d9e2969dacb4763ebdd845a1d8aca3d43c3e8c9e5de2a7e144334efd6666715d16b05818cc3df3f5b0b3208be7a0f1
║  59717122548f0608c5e4df389e1298be8a80794a88ee8f9399c902e33b00e93087a9d35205d64e5dafd1928ac541cc4138c1df8a81d7b898ed2c749107d630ce
║  cc225808073dfd3bb8e5dd700d04360d5be796d7db9b96282f12bbe52db252f1ca411e3cf15914f11b2c742986e027a889f3542ab3c74bc73be86d10089950a8
║  4db11771387b6611e0a1e69ecef72f86ed7a1a3413d31b04ba5903893311b5d30e78d3e414b93db1ab92f043ccb59e20c607546dbaf5ea90d3136051d190859c
║  f91b1c633ae0612db42504b6382adce1761b753e351c789c8dacad9dc6a4813b36e5b510be963ce9532bff0e5c4f99de725790fe42f5ee669fcb892229e30a95
║  248b0730c1de8c0f9fcbc6caafbb3e41f8429e3e6d9888f636e9d61129a79851301e3aca6015ae2e7aafc62e11367887d92e15e4a266ce5642f191cc20a1ce2b
║  7ca16991cbe55422cf64d85c33f92c8ee9f8ca003d5470267f4188d339d2a3ead2e009b2a3178c57d3df11f88e66696b0ff5f80a2354291fdcff1f084cfa3a97
║  df86617056bcd66f5c49d572c10bbfd9ca3a9c75ff814599db21f092210a293d2f28678bd6242f2e7aea54c655fd52dbe425f2292edbae0a4597d1ed22a7665c
║  173738676678c061eb9b1f80bde14c0af2d52f9db7e2e4bc4481f2e36d24af4a6a11b0799ee3954f75552bb092dab16068411722ac43208a51d369e0706ced71
║  1926720a42f0d7a3868645b4369df3d60af7494cd811492d4570f5f7901971cec3256ad65955824d59a8ec7b6871ca4413e81cf191a855667496d3cdfd1b407d
║  56b6ad8000f20854d7d0b41d751acdaa1856e29666cb9448bfea9b930fe8d48f3f05b6db7a58e8997fa21532c4be81d4678e59d0199bd234ef628c0677055f33
║  ba1fa1f5612c1498aabcaad17be0899876dd2ee3a915e4c652e20bba18cc0a1936ea7a657b5a76e9905ab31427af3a98896937782358ccdb8ce0365b810176a6
║  d81041e99b822510419d036303b90f17f6362166b09344ccc7d0d3b610ca0ef86495cb16b6d24939658685c7b1ac2b4e84b954418cdba05aa1a577ab5d4efd6c
║  2c446c7dd20720252a6ca3b2c1c9f0fe1d2a45516b7794a2becf225c859596bbbec4105a7f9fbcbdbf0d31353d4350a1c91737080a1d214b4c618c96b7c6c8e7
║  f90000000000000000000005101a2229313341
╚═══ 1 ═══╝
*)
