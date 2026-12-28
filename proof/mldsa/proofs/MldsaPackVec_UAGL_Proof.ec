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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f841861f7ea412e92a827be588b80c2b558e6b0273853062b31b0af65eff4212dbc0be14d4bb8c3f4734d90aa9f08a902b9b12b7124289ba5afa71541ea0bf01
║
║  6d34876523808228eb9c4429d45e134296c7366842b5add9aca9984ffb3f1bda2191d8e08e2d5c87e0489f375828776a895ce638ccdfc631e80eaa49d8aa3105
║  6e3851a703e911631fdd9c81f926fcfefb93b8904a525d03c0578be6750016c9acf6c1fbcb74bd9a01fe1f9868a4faad3e9cc5a92a2df982241325f583dd1dff
║  c0d51c4a405bc49379f643e0273042ab4c56fb4def832de0d25d30d3c9531732768b46a90f7e0ef64f3a93164b6501cbf3f95a52f9d69ab1357955cfbe2ce3da
║  549d8550d0817e66b55cdc8e7ac6a519d7398bb2e3fbd9905e2e3239bdf6ea795ac0f5969abc424c827cea91a24f2291864ec9e4b4d7615f57a486a1266c8533
║  75f7e1721f6d6acf3624a7ebd58881a5b016981464e23b9a236857d5ee45897c5def06c340b392e0e02e83ceeb16b6b39e11d85892de2402cbad295865153a12
║  d00fcd76aa153ad71993811ae8f12accf9758cb41a99a64ebebaf2ebde9e6a2286e96d14c4c2b163e10b78f11a58c9be95468b160e697b612a4235dff6e16602
║  2b429f23de85ee35a07c0f955922e027c94facd75d35bcc835e6aca0493258ddf0d309878d235a891385ec1557c9dd5d393ba0bba4e083abf2392dec46d27de1
║  07f2990238c2dbfad1509cb9100cc62880d3685b889bb30aceba46cbb4969092264ecbed4f01e64552c613779ebf3ac8b67e2a67213d66e9ba7261193b3a8450
║  481f7b0e1a750090fdd5e5dba3a10439ebb3bbfdec6a19825a8d88bacefa81fc751a3c5be8ea5e454458a80875ef618e7b3d789ff11c6e381c0f44fd384b0ede
║  16f75946312fe0c5d783a9eeda9cefc6b44db041799dce08a9bddb8841606a38551e51b08c8cc9b88bf197a50fb0de6b2a5ffd03bdd5061961eec34f5d9a8b0b
║  13fa225b87a715cf00e8d928e0be3f24f1b472cd0a182ab2107fe742acb7fdf76eb507b6af8168a4e795e1f40feb409b98c36892a4c99f9d3f9041c99ab108e7
║  82fa78e59e1789a3f35f007d96bf1493e931c6c7e69edccf1ec3c3911023cf65ffe47a9f0ddde23df159643b6e75c4d99206e5abe92bca43667bc4a4b3ba1c24
║  70808cf8c115089e263477485ff6db56c032862d87161b606db5f5dc2086eb5a04a95fa827b871310486fce4d2c38a42a37fa9bcc218b1ed951fd0714557fb71
║  1433fdb9ba7c33cb2b114fae9544009d40d1b23b0ba3aacf379ff2638317e9b12ab60c0865b407facc2c96494d96bb8bd2affdb43d0214afd6333fc5ad9bda1c
║  fd939f54db754a9d40a81ac2c35e5e08ceb6c32ba0a481785302aea2689e218a4ea9c445ad953edde3ea562d422a275fdd7807dc6ad91db98e9d9eb191a8761a
║  3b55ad6a90758c1b1b1ab77726eed09ee82d82ff148a576e859986985eea5bb7c51d72527c91778d440718d8afbd506ce260ed9e7875e1a480225741b523ea42
║  50af5c799d918d8c4c0244dd4613e8554b5a72338d1e5dacc8ecdc09a7fdd4f17dd2cf56e595a7f4332635c27f57fe7510ab4aaaa11be8b3e277b09222f526a8
║  57beb6f9084a0e34ce49cfd232f71b880dbed6adb1fb9ab940dc4d2d7d82b1d93969a55874b6b59d959b9af0d928a3988458d01d7b63727dac52f4a15b6a0ab9
║  31cc3b98fd6ad89ec5f38466bc08db04b6fafeca79360f97ed1e49b8c11cefd571bb7b792f29409be5b09b7bf4cfec292b0567d5360fb1b32e7f1fe04c9a94c2
║  1a73650b159bb6ceecf29474f7d26b82fa4e9a539d8e52d1bb42bdc34c3a54c2812e56a4a24b7e5208abbcff2723eb2c77b35da086721c7f0a9fe0b83358a727
║  df058a448f2456ba5c92af14f8046913c89695e8722309e0fdf49cc7d127d03024ec79f954a99d4066028c4930c024898d072971c7b2ef89c4decdf844ffa2be
║  0d7568a2351e5d02ca9d4e1ddfdcc5d49e2156d1975fee645816f401963ebf62f69464f2dd634f53d943f0c4479725e52419b2592c31d61ba3b076bebc6f5788
║  735254fe0bd351d8428c70c71544ae70460e83bcf514e23c48b23c30df56a421e6e04193766fc4c0acd2a193e021305dc1ed3581861a7fa46b931d8c181d5ede
║  f7cee57f1cb6728939db351af009ea5a16bfbfaeefd6d21ad2ce18cf09f31f075f0de390f942798e2b86e477d23a11841ee5d246063341f940baabce02ab23d2
║  e8bb30a0cb00432975fd38bff567a54ccdaa9ba766cde39af0e0e0e30f6a7726819bccf04d0b41e725158ef3eca1af116c89e6e3f64ca0e4e9a266cd560fd08e
║  0ee6e1aaeb6c16bad458333b89f561a68196d19064cab236e998e94ce7a0d5237f84a232c782383d4fd0eef00e8b34051f14336b5560294283fe698378449436
║  51aedf85f03c678ff702184abf665a5a10defe9d628e78f4c0a7be5ded12785f96dc9ee2d15d532f30708cebe8a73b0bd62529aad6eaf2b3e1a5a82c84779713
║  917208e1f34c221c971051877dd66462b01dacb6df7ca7e72119ec207d490cc2884f682e4ce11c55066c7d26fd720e2381155670be5015c3eed91e4e58f06835
║  f10f62bf7627a386378f190c106ce24f3b31c98890a659ca128cdf18bb6bfc02a5748c4c82f2f608e45cd0848903f4c9e02103fb95a94d9a81d4594c0c9e00c8
║  291897f767e32bbefe9d5c634726cf5c366402878da0fd4334acc6f8355967892cdf702d40b6a15dbb8b47fcab62ceaf75913e83403255f5bb304a755866e897
║  12b8992e181446a5293801b8ec7f8eb27712195345a66f8c77cc5e605fd4d79ac1db707d3d3e336fe8ad78ec19736fa3ff4a85a68765972db03382c319a5b963
║  fdf3cdcdf22a0d653eb5110c96092dddfe1e297ef4cb9e6a098ace04242a24530e31470e198261821bdf8e011091286b8270987e53b0770dd54b03902ec0da62
║  a76985ff1572e6c4d2d44af6905cf695ab4fd3ee1aee6a85bee0977946b05add2886bfd10c094ebdd16e350b407c7b0f52144e2476df900479b55d0028727618
║  5456aa7c571e20edb4240fbc190abc56731c66c0f999aa1ee45b9f0a859dfa9a91006c954bd5e1408516cd34df2c3f7c25355a786efc3aad5efcc0b8a96d38b0
║  9ba67d00c6bea711d7839f3df89a31901edff53723c6e542e2be464dd85805d9ed3b46f92eaa5d183dbed2933949200d8bb9a950264ef14f215fbe9de369f8c0
║  033fc0435d20e1b023ad6ffea2115b94ffe06167843faa391a74269e6688fdd71213938f8c7b68f2cbdd8b6efed616b3de949b52f98e9bd21f81a798c56eeaa6
║  373213e89b52e5f3aa37483073c8ecea5e9517914e91baf3a317dbfe9533ff4b8da926bc378b61707a3e7ed62f45a4d8d00ee6a1dc80f809628b8bc4a57346a5
║  2ad82c71273233380c578830ceff5b8ea6545c8783f3661ea91e407e589699221e8b76f049aaec732a1f609e1467944a74c14ccee1ce16decbab155245896348
║  e797e7736eb183d5fa64a0bb39409b963b18b6d13a4642f6fff79ab1def158d0da69bc3b947442c04306187e60b668eaf9f31ac564f043108475b90601150ed9
║  7c71f2c89a9d3f35093d785d175c315632db26c4e35acfb89632b92c46c71f8a7589b7d13330ab895ecd1efd5daaa3c81f4f2c9d541b0e7c3945e21edb75345a
║  2d21681cd2b1b3f1f5576e2b0effc6072616f813d8b3f2ea32cdfd88b0398f4c651e4af49fffb16afe6ccaea81c6cca72c4468cf1c8163090d25d9bda47c4242
║  711e36fcac8b059669324b1df29f70fff65a6efa7faea685991d62da0c4ce8a874c74874d9025f8a311244d2bca430001a55f627e423717b9c60fbfc2ca60289
║  cd0af83cd3c2bc6c80f536a10142a0310ffcc4417e6bcc73e4be3d16859e6cdc2450ba2e9110334f984ef68f4557b1600547d396dfd3ef1ecaa832b76be5686b
║  9cc06debdedf8827fc6a8d8d582874945054382a7cfa896cb1c80b48265132990592a8b3a4ba022f49491232d4edeba5ef8828c9982ee763cd236f06a31f7455
║  80d6b8e35b97798319d6a3c83253a11749167387469443eeab0711bdac1dcf0352b0feabb2d9b4b0130bceeaf8c63baf09608c702c3c69ceca037e738fe474d0
║  c817cd17d41ed5f1c8e976c22b6b9f623590aba3d91568fc26db023c8ebab969f529322bbb7c4c7cc6520a893961aed6b7a2ec3acc83addec4973cc1a0af1023
║  3479f6a4cfc51f12ebb4984b39feb5fe34f7b0c5065c8a0a2a05485ffb033bee3d2162dd3e60ceb8eb54a19c2fd59b06a80d57257e79fb378cbddc26b15891c4
║  175f3accf803d80ff6605b354bfe8b8ed70e42cb6542f5f097730d819548a4ccc9e3636c5c0c0b64d065ccf59154145a0fca03a839aeb1348b49a36d2b750ccc
║  2c5dd4473d0e3b6c26207efe84abd1ddef62d05bfd055d4eb9142522208c544e84c48e3365c082a63b7ebca5af24a4c67ea54c44d64f9844d5a4954641ce100f
║  fa1318548c77c73dfea207201473f0e74136b39ae07244e4406b20176fc97ac81b9a42a4fa75a4537ed747f864c5425417c2814abf452b4e124db94d9a6d57b0
║  0928871dfd9f0994658a10869ac728c082f9296f9aff65662cfc61fe512e26dfa7e7ad85d896e81c9581963bb5c71e9d009b1658289887ddd47fd0b0499a5e0b
║  569b87a5e7632addf4a19abed53e12d5f90c8b7864cc9e54dbbbbc721b39d6e4c0c18b2fe1c33e6743b2fa26561db7d506c54adfd42cbb142b26b2ee1004b612
║  c682e8487513b30ab4babe933d62dc352d450c6654bfd1917cc458cfc9d01c901ebd2387e19030318b295a77ec12a773dfd9eb9f2dfd22f85df8216484207992
║  c79b8d767cd4734bbceb4ff3457251297af91b447a54292d32e74c59eed9df39a6c841dbaf3044923eb52be919f135d28fd08787e2ea42e928a64d2b22810d77
║  ca252ca8848b34ebab8b35cc67e8104be3feabb17154f012079caa6597372c3a6a6ce2de3e283ab8bb1d8b8c9dba69224757148c12d0216eebc492bae50f12fb
║  9d26d757d31699d1a7623b85e1062f16d78a02828448b060af1ef409488ac7b0f674fbc3fa9958250d2cf22edb963baaf6fad3d8686899ab4fceb27539014b19
║  98621cc2d6eec44dcb71cfc33a5c3a9a0e516d4611ec53be44d4f67a6ed55bdd1b9ae2b718de20c2bd931a3033e2531cc406f4c6b2258d0c53529f697504a579
║  084baf9a8b6517c39fef72db17e21faa20f465e703b4030c6f0e816343d63757be8c2fbc778496ebc963c840583688591a4cc603c027ae14f48c69a8ec1a5367
║  229bb038dd240fd9f3513f12c95bb8e38132d9d045a7e58cd4b66959a8cdd4a81cdfe922cbfa25536f57b6fe0f561e53842d5c96b0195e01d9f5c09bb81b2fda
║  3c1e36cd337984d62b7066609477dacc2b3ec31a77a7aba29fffe518adb91861e8cb5349b1b23ae1319c4c059c6a2708e40afc379275a1ba2a8b802af8afef22
║  6df898bdc7d27ee909b15b347134e9415d0b080551badd6fba35b342b11696b6db6c9881d325fb9b498fbb463fb8911aacc2a8832e2ea233361c8145aa8807ba
║  46d38bb538f3afc28537b588f145c4253da03af8d05981ad511a2be290e08ca971d9de5c12e2e6027bd4fb8ce609e5a003650076c56b3109365ce850b0e61253
║  8015dedacd1db0091ae575c536e543f3d07d507895fbb201bcb03eaea185fdfdd32f29a283188dfa7cfeb466710b423584841629500c049ac0d77c7476081313
║  4191c7f08a271a854d61fecb0a3fcf6a8f3f0b40d5242a91801767f1291efcb5aabb88668c06b664a1d367f69e1d1e890008639e3c9a9d815f6c9d56e15c7b69
║  8f9c57d863f05b577e9fd59a3134c54fb712869df41ec5163af5b99c5c0249903677ac7f8774d2ab24aad706b1d17942341e1f34d161bd55b514c044d5a705a2
║  7ddfa7d8fce6578f283510af7f20c0370c7b24d80c84ba51c6c8fe129b21d303c19b059ec80ec7c12a580f6dca07678618591830a0075dca99ec47963d2c7274
║  04363194434f996a4802e084684df13e7763b18a28451b211ca9a2ffaa0c945154c61e88ffb0e447983f22a8ffc5d2bc2baf6a016982bd170e3a8c56e1d3471a
║  a03b94fb89ce94f5bb23837b16cefb31797755edac2059bc11d583c80973bf99efabe85d89f52b592103ded54d496de738a0b2305fc319ddde27be9b1629db4a
║  9b01c08277297103bac056ad9472db449d4e8e27fadba70b401c33653a449e1005a732c26e78abdc204c06685924c7993d2476959bfae509acc75f7ad33285aa
║  610dc99e312043db1c7b98e3e57b754406883a2d02aa11883e95d0d37c62442423fe220a87b0e2bc0eeb0a8157e0ecaca3870080f63ae07959aaada676c75fdf
║  cfb6f14f6bd06b567bf15b0d797bf3e029c725061a21b01b4e1d87106ec47dc4a24a417a295c6ccedf852e3edab574c27e31f3c447ebd3be80f57990b1df17c9
║  243b597a98c2ee051e2d39f908568185cf2b3449a7b022468ea6aeafc2406e808ba2afbf06172b3a4f6b7a8bb4cad21223313377bfc9dc000000000000000000
║  0000000000000000000000070c11161d242f37
╚═══ 1 ═══╝
*)
