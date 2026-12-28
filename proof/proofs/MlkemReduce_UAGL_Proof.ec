(*
UAGL ─ MlkemReduce_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_mont_reduce, mlkem_barrett, mlkem_fqmul, mlkem_poly_reduce,
   mlkem_poly_tomont.  q = 3329, R = 2^16.

   mont_int_cong    mont_int a * R = a (mod q)
   mont_int_bnd     -q < mont_int a < q             for -2^15 q <= a < 2^15 q
   barrett_cong     barrett_int a = a (mod q)
   barrett_bnd      |barrett_int a| <= 1664         for |a| <= 74902
   mont_reduce_h    res = mont_int a                for |a| <= 2^62
   barrett_h        res = barrett_int a             for |a| < 2^40
   fqmul_h          res = mont_int (a * b)          for |a|, |b| <= 2^31
   poly_reduce_h    coefficients at r: c becomes barrett_int c
   poly_tomont_h    coefficients at r: c becomes mont_int (c * 1353), 1353 = R^2 mod q *)
require import AllCore IntDiv List StdOrder.
import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
require import UAGL_Sem Mlkem_UAGL.
require export UAGL_Lib.

(* ------------------------------------------------------------------------- *)
(* Integer specifications                                                     *)

op smod16 (x : int) : int = (x + 32768) %% 65536 - 32768.

op mont_int (a : int) : int = (a - smod16 (a * 62209) * 3329) %/ 65536.

op barrett_int (a : int) : int = a - (a * 20159 + 33554432) %/ 67108864 * 3329.

lemma mont_intE a :
  mont_int a = 3329 * ((a * 62209 + 32768) %/ 65536) - 3160 * a.
proof.
rewrite /mont_int /smod16.
pose k := (a * 62209 + 32768) %/ 65536.
have e: (a * 62209 + 32768) %% 65536 = a * 62209 + 32768 - k * 65536 by rewrite modzE.
rewrite e.
have ->: a - (a * 62209 + 32768 - k * 65536 - 32768) * 3329
         = (3329 * k - 3160 * a) * 65536 by ring.
by rewrite mulzK.
qed.

lemma mont_int_cong a : (mont_int a * 65536) %% 3329 = a %% 3329.
proof.
rewrite mont_intE.
pose k := (a * 62209 + 32768) %/ 65536.
have ->: (3329 * k - 3160 * a) * 65536 = (65536 * k - 62209 * a) * 3329 + a by ring.
by rewrite modzMDl.
qed.

lemma mont_int_bnd a :
  -109084672 <= a < 109084672 => -3329 < mont_int a < 3329.
proof.
move=> ha; rewrite mont_intE.
pose k := (a * 62209 + 32768) %/ 65536.
have h1: k * 65536 <= a * 62209 + 32768 by apply lez_floor.
have h2: a * 62209 + 32768 < (k + 1) * 65536 by apply ltz_ceil.
smt().
qed.

lemma barrett_cong a : barrett_int a %% 3329 = a %% 3329.
proof.
rewrite /barrett_int.
have ->: a - (a * 20159 + 33554432) %/ 67108864 * 3329
         = (- (a * 20159 + 33554432) %/ 67108864) * 3329 + a by ring.
by rewrite modzMDl.
qed.

lemma barrett_bnd a :
  -74902 <= a <= 74902 => -1664 <= barrett_int a <= 1664.
proof.
move=> ha; rewrite /barrett_int.
pose k := (a + 1664) %/ 3329.
have hk1: k * 3329 <= a + 1664 by apply lez_floor.
have hk2: a + 1664 < (k + 1) * 3329 by apply ltz_ceil.
have ->: (a * 20159 + 33554432) %/ 67108864 = k.
+ by rewrite divz_eqP //; smt().
smt().
qed.

lemma barrett_int32 a :
  -2147483648 <= a < 2147483648 => -32768 < barrett_int a < 32768.
proof.
move=> ha; rewrite /barrett_int.
pose t := (a * 20159 + 33554432) %/ 67108864.
have h1: t * 67108864 <= a * 20159 + 33554432 by apply lez_floor.
have h2: a * 20159 + 33554432 < (t + 1) * 67108864 by apply ltz_ceil.
smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Signed 64-bit words                                                        *)

lemma xflip (t : W64.t) :
  to_uint t < 65536 =>
  t +^ W64.of_int 32768 = W64.of_int ((to_uint t + 32768) %% 65536).
proof.
move=> ht; apply W64.wordP => i hi.
rewrite W64.xorwE !W64.of_intwE hi /= W64.get_to_uint hi /=.
rewrite /int_bit.
have hi': i \in iota_ 0 64 by rewrite mem_iota /#.
clear hi; move: i hi'; rewrite -allP -iotaredE /=.
do! split; smt(W64.to_uint_cmp).
qed.

lemma lo16 (a : W64.t) :
  to_uint (u_and (u_mul a (W64.of_int 62209)) (W64.of_int 65535))
  = (to_sint a * 62209) %% 65536.
proof.
rewrite /u_and /u_mul.
have ->: W64.of_int 65535 = W64.of_int (2 ^ 16 - 1) by done.
rewrite W64.to_uint_and_mod // W64.to_uintM /=.
rewrite modz_dvd //.
rewrite -modzMml -(modzMml (to_sint a)); congr; congr.
rewrite W64.to_sintE /W64.smod /=.
case: (9223372036854775808 <= to_uint a) => _ //.
have ->: to_uint a - 18446744073709551616 = (-281474976710656) * 65536 + to_uint a by ring.
by rewrite modzMDl.
qed.

(* ------------------------------------------------------------------------- *)
(* The three pure procedures                                                  *)

lemma mont_w (a : W64.t) :
  -4611686018427387904 <= to_sint a <= 4611686018427387904 =>
  u_sar (u_sub a (u_mul (u_sub (u_xor (u_and (u_mul a (W64.of_int 62209))
                                               (W64.of_int 65535))
                                        (W64.of_int 32768))
                               (W64.of_int 32768))
                        (W64.of_int 3329)))
        (W64.of_int 16)
  = W64.of_int (mont_int (to_sint a)).
proof.
move=> ha.
pose t := u_and (u_mul a (W64.of_int 62209)) (W64.of_int 65535).
have ht: to_uint t = (to_sint a * 62209) %% 65536 by rewrite /t lo16.
have hx: u_sub (u_xor t (W64.of_int 32768)) (W64.of_int 32768)
         = W64.of_int (smod16 (to_sint a * 62209)).
+ rewrite /u_sub /u_xor xflip; 1: smt(modz_cmp).
  by rewrite W64.of_intS' ht modzDml.
rewrite hx /u_sub /u_mul W64.of_intM' -{1}(sintK a) W64.of_intS'.
have hu: -32768 <= smod16 (to_sint a * 62209) < 32768 by smt(modz_cmp).
by rewrite sar_of //; smt().
qed.

lemma barrett_wi (x : int) :
  -1099511627776 < x < 1099511627776 =>
  u_sub (W64.of_int x)
        (u_mul (u_sar (u_add (u_mul (W64.of_int x) (W64.of_int 20159)) (W64.of_int 33554432))
                      (W64.of_int 26))
               (W64.of_int 3329))
  = W64.of_int (barrett_int x).
proof.
move=> hx.
rewrite /u_add /u_mul /u_sub !W64.of_intM' W64.of_intD' sint_small; 1: smt().
by rewrite W64.of_intS' /=.
qed.

lemma barrett_w (a : W64.t) :
  -1099511627776 < to_sint a < 1099511627776 =>
  u_sub a (u_mul (u_sar (u_add (u_mul a (W64.of_int 20159)) (W64.of_int 33554432))
                        (W64.of_int 26))
                 (W64.of_int 3329))
  = W64.of_int (barrett_int (to_sint a)).
proof. by move=> ha; have := barrett_wi (to_sint a) ha; rewrite sintK. qed.

hoare mont_reduce_h (_a : W64.t) :
  UMlkem.f_mlkem_mont_reduce :
    v_a = _a /\ -4611686018427387904 <= to_sint _a <= 4611686018427387904
    ==> res = W64.of_int (mont_int (to_sint _a)).
proof. by proc; auto => /> h1 h2; rewrite -mont_w. qed.

hoare barrett_h (_a : W64.t) :
  UMlkem.f_mlkem_barrett :
    v_a = _a /\ -1099511627776 < to_sint _a < 1099511627776
    ==> res = W64.of_int (barrett_int (to_sint _a)).
proof. by proc; auto => /> h1 h2; rewrite -barrett_w. qed.

hoare fqmul_h (_a _b : W64.t) :
  UMlkem.f_mlkem_fqmul :
    v_a = _a /\ v_b = _b /\
    -2147483648 <= to_sint _a <= 2147483648 /\ -2147483648 <= to_sint _b <= 2147483648
    ==> res = W64.of_int (mont_int (to_sint _a * to_sint _b)).
proof.
proc; inline *; auto => /> h1 h2 h3 h4.
have [e b] := smul32 _a _b _ _; 1,2: smt().
by rewrite -e mont_w // e.
qed.

lemma barrett_ll : islossless UMlkem.f_mlkem_barrett by proc; auto.
lemma fqmul_ll : islossless UMlkem.f_mlkem_fqmul by proc; inline *; auto.

(* ------------------------------------------------------------------------- *)
(* Montgomery factor and the to-Montgomery constant                          *)

lemma mont_int_169 a : mont_int a %% 3329 = (a * 169) %% 3329.
proof.
rewrite mont_intE.
pose k := (a * 62209 + 32768) %/ 65536.
have ->: 3329 * k - 3160 * a = (k - a) * 3329 + a * 169 by ring.
by rewrite modzMDl.
qed.

lemma tomont_cong a : mont_int (a * 1353) %% 3329 = (a * 65536) %% 3329.
proof.
rewrite mont_int_169.
have ->: a * 1353 * 169 = (a * 68) * 3329 + a * 2285 by ring.
have ->: a * 65536 = (a * 19) * 3329 + a * 2285 by ring.
by rewrite !modzMDl.
qed.

lemma mont_int_range a :
  a - 109084672 < 65536 * mont_int a <= a + 109084672.
proof.
rewrite mont_intE.
pose k := (a * 62209 + 32768) %/ 65536.
have h1: k * 65536 <= a * 62209 + 32768 by apply lez_floor.
have h2: a * 62209 + 32768 < (k + 1) * 65536 by apply ltz_ceil.
smt().
qed.

lemma tomont_int32 a :
  -2147483648 <= a < 2147483648 =>
  -2147483648 <= mont_int (a * 1353) < 2147483648.
proof. by move=> ha; have := mont_int_range (a * 1353); smt(). qed.

(* ------------------------------------------------------------------------- *)
(* poly_reduce and poly_tomont                                                *)

op reduce_coef (w : W32.t) : W32.t = W32.of_int (barrett_int (W32.to_sint w)).
op tomont_coef (w : W32.t) : W32.t = W32.of_int (mont_int (W32.to_sint w * 1353)).

lemma reduce_coef_sint w : W32.to_sint (reduce_coef w) = barrett_int (W32.to_sint w).
proof.
have /= h := W32.to_sint_cmp w; have := barrett_int32 (W32.to_sint w) _; 1: smt().
by move=> hb; rewrite /reduce_coef W32.to_sintK_small //=; smt().
qed.

lemma tomont_coef_sint w : W32.to_sint (tomont_coef w) = mont_int (W32.to_sint w * 1353).
proof.
have /= h := W32.to_sint_cmp w; have := tomont_int32 (W32.to_sint w) _; 1: smt().
by move=> hb; rewrite /tomont_coef W32.to_sintK_small //=; smt().
qed.

hoare poly_reduce_h (_C : W32.t Array256.t) (_r : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_reduce :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = _C /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _r) = Array256.map reduce_coef _C /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc; inline *.
while (v_r = _r /\ to_uint _r + 1024 <= 18446744073709551616 /\
       0 <= to_uint v_i <= 256 /\
       coefs_at Glob.mem (to_uint _r) = part reduce_coef _C (to_uint v_i) /\
       frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe).
- auto => /> &hr hs hi0 hi1 hC hfr hsafe hlt.
  have hi: to_uint v_i{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have ea: u_addr32 _r v_i{hr} = to_uint _r + 4 * to_uint v_i{hr}.
  + by apply addr32 => //; smt().
  have el: loadW32 Glob.mem{hr} (to_uint _r + 4 * to_uint v_i{hr}) = _C.[to_uint v_i{hr}].
  + have -> := coefs_load Glob.mem{hr} (to_uint _r) (to_uint v_i{hr}) _; 1: smt().
    by rewrite hC part_at //; smt().
  have [hs1 _] := step_ok v_i{hr} 256 _ _ hlt; 1,2: smt().
  have e1: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have [es hb] := sext_sint _C.[to_uint v_i{hr}].
  rewrite ea el e1.
  rewrite barrett_w; 1: smt().
  rewrite es trunc_of -/(reduce_coef _C.[to_uint v_i{hr}]).
  have -> := coefs_store Glob.mem{hr} (to_uint _r) (to_uint v_i{hr}) (reduce_coef _C.[to_uint v_i{hr}]) _;
    1: smt().
  rewrite hC part_step; 1: smt().
  split; first smt().
  split; first done.
  split; last smt().
  by apply frame32_store => //; smt().
auto => /> &hr hs hsafe.
rewrite part0 /= => mem safe i hn h0 h1 hC _ _.
have e: to_uint i = 256 by move: hn; rewrite ltc //; smt().
by rewrite hC e part256.
qed.

hoare poly_tomont_h (_C : W32.t Array256.t) (_r : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_tomont :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = _C /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _r) = Array256.map tomont_coef _C /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc; inline *.
while (v_r = _r /\ to_uint _r + 1024 <= 18446744073709551616 /\
       0 <= to_uint v_i <= 256 /\
       coefs_at Glob.mem (to_uint _r) = part tomont_coef _C (to_uint v_i) /\
       frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe).
- auto => /> &hr hs hi0 hi1 hC hfr hsafe hlt.
  have hi: to_uint v_i{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have ea: u_addr32 _r v_i{hr} = to_uint _r + 4 * to_uint v_i{hr}.
  + by apply addr32 => //; smt().
  have el: loadW32 Glob.mem{hr} (to_uint _r + 4 * to_uint v_i{hr}) = _C.[to_uint v_i{hr}].
  + have -> := coefs_load Glob.mem{hr} (to_uint _r) (to_uint v_i{hr}) _; 1: smt().
    by rewrite hC part_at //; smt().
  have [hs1 _] := step_ok v_i{hr} 256 _ _ hlt; 1,2: smt().
  have e1: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have [es hb] := sext_sint _C.[to_uint v_i{hr}].
  rewrite ea el e1.
  have [em hm] := smul32 (u_sext32 _C.[to_uint v_i{hr}]) (W64.of_int 1353) _ _.
  + by rewrite es; smt().
  + by rewrite sint_small.
  have e1353: to_sint (W64.of_int 1353) = 1353 by rewrite sint_small.
  have hm': -4611686018427387904 <= to_sint (u_mul (u_sext32 _C.[to_uint v_i{hr}]) (W64.of_int 1353))
                                 <= 4611686018427387904 by rewrite em.
  rewrite (mont_w _ hm') em es e1353 trunc_of -/(tomont_coef _C.[to_uint v_i{hr}]).
  have -> := coefs_store Glob.mem{hr} (to_uint _r) (to_uint v_i{hr}) (tomont_coef _C.[to_uint v_i{hr}]) _;
    1: smt().
  rewrite hC part_step; 1: smt().
  split; first smt().
  split; first done.
  split; last smt().
  by apply frame32_store => //; smt().
auto => /> &hr hs hsafe.
rewrite part0 /= => mem safe i hn h0 h1 hC _ _.
have e: to_uint i = 256 by move: hn; rewrite ltc //; smt().
by rewrite hC e part256.
qed.

lemma poly_reduce_ll : islossless UMlkem.f_mlkem_poly_reduce.
proof.
proc; inline *.
while (0 <= to_uint v_i <= 256) (256 - to_uint v_i).
- move=> z; auto => /> &hr hi0 hi1 hlt.
  by have := step_ok v_i{hr} 256 _ _ hlt; smt().
auto => /> i h0 h1 hn; move: hn; rewrite ltc //; smt().
qed.

lemma poly_tomont_ll : islossless UMlkem.f_mlkem_poly_tomont.
proof.
proc; inline *.
while (0 <= to_uint v_i <= 256) (256 - to_uint v_i).
- move=> z; auto => /> &hr hi0 hi1 hlt.
  by have := step_ok v_i{hr} 256 _ _ hlt; smt().
auto => /> i h0 h1 hn; move: hn; rewrite ltc //; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemReduce_UAGL_Proof.ec ◇
║  kapsam ─ 13811 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  2cbd374791f331a54205056f19297afb7feee308d4d7f3f10faa886e6382bcb5ad99ea9b1ab9d9b744e96e91ec6388abe38e3ee6b171ab63f96585b8a325e405
║
║  94724ea7a972aa185cb25f2de11b66aeb323aa1cfe5f612cf2c7afc52be4cbc2102f617633cd8a4dce58a77a3d71c556480ee34ee33bdbb24c03f6af5069cbd2
║  093e8eeacac7fcd343340aeed9a716c394396798e0dab91fd5916eaf5b4f806a6bb6fc757ce5388e6eeb839f7e69e3b9e1f7bf65f43defd93b85efe5875f3d5b
║  3ab6e5eac3bd502a32e336f9855d12a6e094cabf695d55652f80c8f71a56c49bc4dcfd8b88603e7c221d05c937dd68d86fcd8289dd5d9ae4397c9bd7ceca03c4
║  e5ee4ce824d34ee938ff74260256e8c29ac4d2f71b53f92e54d16f0116b92f3ab8c2dce7db0d8a8354089c0efc2ccc4c138e88eb833fd5e2c8a6f53320bd5723
║  f8d5a13768c78e1d96d21a6394c3d7a91135273f2fe428c6ffa5f71db85b17a04dee7bf2f93eb7a0da919f18597284958107941fb0f6b06b77e0bbfb26c4e57c
║  bab626ef792a495b1c711a3a5c2bec53386e8c7d51f3b7a6ab117f47cfd0c93b17440be00b591d1af5917df999ec67681bdb1fdae60d248ce83cdeaa09d519f6
║  c7a593073ead3817b5c10e12bc062a62444c2599449b14b50d28f535f7856d878ab89526d790e18b98f9140082c2672e42d783036ebd020b85d17d0f6346343d
║  cd54a627e65035f45f601bf41a0d7b43d79be307150d6d0f60dd5d7734c3e49ae16f78b40631ff9e00311c3a8d23010c0c9d27b3bc1c9c4afa6cc89ce8dee007
║  67946ada5acff0d55ceb500887a4c8b768e41fc5a1b9ff562bd0e5b3e9900bff130183684008a8e5d53a9ddc1a2bd82673b95f440383c234317f0448e411101f
║  f98e9bd6f156948e82f3b28394a482614e921f6d2cf7e3d49c0cd7a104beb32202f764f761f96cd63580a80a562da8e2a2e11b935c65ae1cae61c491efe65f1c
║  01f2655d90969e3023d3030068bbdb47d5bfc9599808a6cc4f8e463106c599cafe9003bbd1439579779283d13af1163c3d19005ffaed9c6134824e636ab777e8
║  78dd2daffdbc600d96faf2136780285c68d1428d1a1cd9b2782e0acfe40e93ed04cb334764dd84e805d1d6f6205ffc987323fd83d65e84ca9f27e97e0f482800
║  2ca2214a120b66566ffd5a078a583bb0db9d7b38c42a5a6524d38dcdbc8962ea4d524481d3093acd9f0df47f09dd7938ea19a62232d91068038dd30587540b96
║  ce27e61ea756e6500375a6962f66d254afd9398c07fa77c54f2cf3da3f955f0c1bcd2baa623dee933d81e421d3f51c9962770f7147271c57ec76d6dbc9f615db
║  c63989912761e520a3b1a51922ef830aac3b14f6d4ff09de510bd5f6959f4d5ed85743ab5ae94873dbd8b6da438f5f685d56eb27d3f49ed77c80955a9bbb11a5
║  ab258aad92c86f0792ae5df7a0b82e15e1ea1cec4a3f99634a67b54230a78416d1998fee617444d651e48d4a332cd2a115d21e13287b3ee87c7acef76cbdd860
║  6a16150c1a041fdbb390a987b039f4bd2bb6fb0922e54ba0d2f9646f4aac03a92d9f49481a82282bd21e62cbcd45113727f136a79ff6cfdde88dac9d29d972cb
║  292cf114b5e639796c87b8117b13f4c4be423c0192c67c7541315478d5b9a99dabf6af45516d59c3377612d900a0ffeb18a237cc06db9811ea560d574eedeb61
║  76fc3eec7f157f4f69c2291688d0268b927925f8f50082ac243fc4b739e56f5b3ad1cc74d3da80c61035489320ec45d8edb762ca3c229efae3e412baf8dcd56f
║  e6896a0222d6adf8779cd49db8870654447867a11207e2a2a61af531056d035d15b1ad254b34977db56d9996480875926e40e9f3821f5ed0a589a94e19e51836
║  3a1ba96539741902c1a76fbb3ff3a9c63219ed5d3197c5e4b74eea2e00e5034ab2a00230c6875b190435b387beefbb40b0487b65294b00480788f24085cd23cf
║  7eaf7367b1316f70e667f474208ce6a24d793330e96411a139cc31a93e335ed1b5bf59077d10a3114b7244e5f7844f92691489e2e1de2b733e5b31ab3a353bd7
║  707478cbbccb7376435230cbd51492c87f9d8973b67fa7fa466da789bca22b0e8a33e31d1147e56bd7b96a8577053e30a305f914d372866c95e75caf812305e6
║  90842713eea8b71e050816de0e77b9c544fed0d5d3adcaa4c54d5d27e39c881af9138c7239cc4c412d1a231a94e82b8f6d21c1f62c6fd3d06ccb22e27db5ea70
║  347cace856c350cf77f3eed9d855680a181d8100ba5ccad1ad3057567b14ca3b9f5021bb6a12491031ddcaeae7825d6ac4cca215b24c27d324e57664582fec59
║  5f2733f1c00dc15a160a2985fcc2abeb5e7beaad73a76fc0fa58d20628e978b37a824e8c578b960738db1a60609bec8fb2780a39136de6ae95757be9853f5563
║  1f6ff7b5582a9cc55066b49caa06364309a96cbf3947efeec183def2fc113d43687c69e8a41637f71dee3508deb6257d277a3bffbb0769defdf9d8afe131daea
║  ed121fd7ae150b38d498843b2444d093c7dcd54b2ae8e47c404a9cfb2510d53202941bc7c0328e647e9c0cbd220b9e0e47fca7e17ae23cc71afaf792fa3f2a7a
║  73286d535bee5b9535db44e004c442890aca01906cef3f88cd3a7b160336b81f4f77323a284be763d6464db1685dba72acad1cfca110b3aadd2ab9f433256ce5
║  d95776e3b2833010363e278650969d6e74294ab8031582d04bd07b75740b17d82de71c8766a046b00ee7d2ce2b282f50effdcd4da026d9e8295a0318972cd76a
║  ee361be172e5878e0d6ea0118cee9ff85b1aff176af3f565317b65ab8d040159c9ec0f6b6d4ca53972062e60c4a963e6879c33807b9aa339249cc81a0d4b4847
║  a08728f424b39b225cd8eb932f773244bab64b1afcf05d419acfc83eb9e61b529f4112d7c2e28144818c026ad3fe957410146a91c2905ade1a3999b512df472d
║  21387d2acb4ef8f9b4009aeddb5620b2bfe45ac3da256965ed41f83c913000520bd022b875a94823a4e3be817b3d362957da1e782bebedd1647d9e0c29be3aec
║  af0ad8b7ee572da5c1872f8a804fa46e8a71d4e59397c0e6e64569406c23060a650f6ed1082a64011836c49ed02058ab1a7c53db3180e98bd66d203f47d8e67f
║  c4b11cb9d64a9816977b0009fd9233fe1ec1f2aa94703b9e6547ec8bbb2bf533f9fe9e4a8304ea048fc18ec87325a2765c8987c9fc9acdddff76338fe59c1274
║  86e943a80242bbd093912e526918fb977a9947ee04d2768fa3f97db52e8fcca85829433a8d4bdb7c09f721d81347bb732c3d54ecbbae268e03d1b0528151b354
║  7f553451f286ed53cb16e0aabf215d61c78d22bf7c026a7a02ec2b2028b96e22594374dcf86762a398d65f165f6456ba45df15ef0d0bf52b1b25e90828809cae
║  cddb26bb94dcd2071af6a4bb23608383c2b80375dae7936a621f3134abd83732b9ec805767687e2173afd8f0808e0ba7f815acbb7fc12332cc524418d7cef60b
║  d874eb7f344faa4ba3bdd5b524bced37706999e64d8e72764dd0696fea41a665cf2dbe943097db5dca5d36765d9c09aeadeb448160e9d03061b00183856516a6
║  92dcc31928c71fd64aac9b847d96526c210e70dc22ef747d008bda5ffdcac2057bb1a65415abf2779a06a17a3d4aed647332ffa9441aa352d00e5d82e0e1fa5f
║  c1b955d120e6b6c40b0f1dc65b34f6a959e45722224cb87d5f50aca45911882bf25efd5bf6dffd2c8b3d5fa8753095e43df8b18f73af4ed8ec26df5e6a5c1a11
║  5549321e41b0c4ac8dfa4deba4a8d94196aad308f577fafa75c7f1c1ca653f24ec0c664d6c10375b301ab33e9445b3ef5f41f42fe20bc0b1f906d08d5392d4ce
║  11f91000260f7985489d61990b55082ebf9746f8ac72173fe020e6927bad52f1580d1e3e5f68c025d657fc9d4b03708898639dc34ae7f884af19974f380a5f9f
║  abc85fd132051a2da4fef217b7522f9dcbc5f6ba044a8052d9d7afd4c1bb23552b5b414634eb169bd85389cf95836fccd6061ca06d94f82d4c5bfa6bb21e062a
║  cae22c7b0747c4d1309b58d7e9829b574a58622c17531f2d4f286783ddd6aa387f1dbe48729f92ebff1cbbc709813abb72557a7e15fd7c06877378db6117502b
║  6f34e05091266cda914fd9c517583f996282851e6386ba176b6c17c01552b43da4db7778c2d8c661a07482864db263cf2bbe2d7697677f9aebaf5950bebec11b
║  29ca43f024fe5bc56b71b612562785e3d60d9a11aba8887656897c8f158d481011536cad01a1c8a483448af040c5ba6dc23c3e6c93d1b640746a7986a28cbee0
║  d3392911a56888dc173880c44c2150ba3af953d91777d88e6ea090a68f70836afd3c82f71b697ef4cd8ad33bb26e12902c7ed999946ba0943070bf4f85aa2f5e
║  f87c6d0fba59e5e27c6115947fd44f83beeae7822739e5e4cc9461485808848356a129653a8933589c5f581cec29e3d0886e6df1e50062cdc128e608a8cf3e0c
║  bc17090271b37998ef1584648c2d3736a848d314d5b54cb3f8f0d369fdeb57e57fb11a7b7ba3f45020efdde955e6e1c87d955dc30d02b882f4ff43c1a4902324
║  e20ccf270fc46654b4422df1c74cb709aed6b4f44e260394d705a869b48de4024c3d1952829eb954d0bbcb2c7f5699b2b0b2024c14bf948ade9f796b5267a2d9
║  d1a162eecfd9b48a4e5bc1fa7be3f46dc7c9c330e356b206e0f973c29c0102fe6b9697b2d8b25789120d264814e2e4c6f9f6dac0e1e0a0f5b64fddc638bfd9b2
║  255181f267dc3f2ba78dc65bf707bd6aa7563138662aaabb578eba1a6a1a332120eca88929bf394799585d4437477e99d9ea8ab56b3f129d46b42dd656854b43
║  a4f40e55675a0750d88adcb2f68d05d36190dc80c313eeb61f39e5c4fd47f1d0cfb0e4d9b047da2c418a4e4e997d8146f089c4919c78d51a74350c6a4100e5d1
║  c70dc45eee17bdee16b4277422044cec247cf19b6ce2b49455961119ca557aa2368a72a2e04b6e75e4de10c8b7e5423b6e85433f6aa192cb72d7f572db74e21f
║  71d57acf6921739d5c91a0a6ddf900ef8d088928ebd706f3aab59799a0e6abf7c58589028e19072a7e9657a4a52249211cdd1a95ee22639ee70f7e1de7600ca4
║  2acfa3b88ef19f283659aaaf146e7b5f2b6478d3325d8a02a3b1a7fb2d3e623f823a003712eb194ce6cb93d5b0bbb6f497a6a8ac858857b24f9b06394caa5489
║  b7f0e6af66f0e8752b3564d7122652f58c2d677f5e2cba686fa7b93063fbcbf0582b53a5425c5cb89729752f2574c5cd7d104f7d59eae16e66be7b33e3da3b9c
║  c784f0b9c18ecbf456c7df950e6b3322b3d0ec304f78f13d4d5046ebfc1147c1a9ebd1aa4084a38cb87acc747042a0c6bb67756c05c8453899b312cc56e4d8d3
║  28384c7bb35277153a4ab867dd7f28a07c90a662ed407c2425ddf6145512e631eb447935cdcb75a60b356e1f28b873a6d0018f0536f4433cc693517171758192
║  c3684b82b18422aadc043ba2ec96fc4244b0b9282157b7d07c2f4a8473f64e9749bdbc91c1c72ddc9b5ba6853ca8b0dc83bfe8e3b14559f73bbaabd7d7da136e
║  ae859a6baa87fa12cf341ecc28f8aa6426a97b3c265b0ebc19d90af8019e23c85f0f6d8c9c8df4b35943c19f5e2137991cefdae82890c7e3efdff77b26d5b633
║  b12972504a6d865a9d969426bfdbc9c76d0b2bba4ddbea4a0fe908d42db0d6b9eaabd06fc5f1e682ea9065e2f53dc46399c878405f75b32dbe494cf4de489c88
║  c1b33b6e30384afd99ce5cf6a77c654df1b248db15dd4cac95c2f730a646ebf99cbcb88f503632230a48593ebe5fac0d23f8d7439243f60d783a81dcddf27a0e
║  f2550b059c454f3c7478b355ff4e2cd96af966be1d0c119f554c5b89fcbfa296b6104be918da8523caa4bd50b1a48608621d71e7be0cd2e55da3622fbad6a96e
║  537ecad4e8e6776feb2cfcc404436b6717b1ba200dd8a363a272d24ef84afa56185f5465f665de35faa3e3bfc6d5878c5122eb44ac4d8ec4773f8f5c77f0be29
║  1e842a696501ac22c10adaff33f5bf74ddb6c4db85f0636d2c4b3139224ee9e27dec4f1da19a9b1bd71544ce29eba5344fb8bb4fd986e8ba4df6bb5a3112f388
║  c80f2625ad7777b09f7e996bb19dca0bd9744f7bc83029919b5ffe747ab82dc257238594094b2f7e5717955baa5bfffbc8ca608d0b2cae7a431757f163af1925
║  90c8fd9657a86b1780bbad63a9db9882f1935d55e1da5dc71566526ac4067ae5965a17f1281d4526c3103ea7bf6b6d58c9283a5ef34ae76af9e3479fb6b94290
║  44a1e68027a38709ce03451b512c7d554a27be86a2a2d9dbb14d0b41604ace809a25698dfd13ed0b63ac55591e791f309dc67e4f9cb90d4dc7d0c0e97a59f7f6
║  10ef4d80e1fca3e045c2fce065b490c3917dc7ddaec29b87b2f6158cf3f9d63de68f87890d1811866eaaa78e374aa151f5318dc3a8facd7c42e3b3ef426b741e
║  0936797d80abda307db7dae3fc0d1d283f4c7a83bfc5c6dfe2eaec4291b0c207148cb0b6f30d8f979c06456f0b1636b1d2dbf6f7000000000000000000000000
║  0000000000000000000000070d1b1f25292c34
╚═══ 1 ═══╝
*)
