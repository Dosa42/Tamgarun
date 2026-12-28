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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  36e385158f359330563d28a92276aaa498253bcf1cebe1ea24f249fe788edcf798bb7d5c1e353ecfee7dd7652cbccb1bcfbda5183a756a686a383436305a5103
║
║  722f705b1f82c7e6177235f4a959b9ae75bbfd9a8686d68b76141f324e2c03d26de15c2bf8a264b5f2d0676296745e5eeb8a35c172e2422068ae169f32eba665
║  f3cfad72b70540816f8eebd3a469e44910a7c4217f7d7d6fdc8a17f68e10fae10a9d5716b4ecc0022ca4506ae1cf4fa2c712af462c097832a1f2a48886a564dd
║  12a35318ddd885ae89305affd39f3640da87d5f8d30d94b28a156c00a83cdabdf640bd3fd5f79f563618820b06f4ccb739f33f265cb16f58fa996c1a892a3420
║  67c214bb7612c69907c38c53f33f2d8548b3ecc24a91d242b68158d8a8d33d8f6a2856d7820b45c6ccd301e4cda52eb2ecd61238ed612cfdaa0ca6c13ca72042
║  4e24d7eac378eb7c2ba7acb33759ea44fd6a9ba2c47408311cf00590ea735ba36c3cde80670d0178982619b1ab8d20dcc4a1cb07f9ac06aa364c304c678e6f22
║  b1eeb804411d4659a94e6c9627c7a6a30cf83a5ef490f280df49f805a6e64c135e459687fc68521c10fe335d697facd8560ade440f4068d06382797fa043572f
║  70dd7669868838ed897654571836a2074065dfa8a3d015b34b8c0aa183924ae568d053c2411a993f6f2f840716ee1455b07b2bbc0f04946fc86a3ef8f01208b8
║  0a1bf6961fa5b75c398a4e3fbe8e13bbca0e44f6c32fdb45875d6e405b261ac4c3ef0b54ea4e0d86a83d998ac9da54b6619dbb9c12a664f0f5f387708d97fdbe
║  9bedeb266ea500dc4023cee64f0da675725a953b39d5bb43cc7ca1258cae914016054c4b1b72d2ce3154e7cbdb54a93c7333f1add4be09229ad7e41714a59143
║  881ba234f8e6e2a14c8da709de0860b7f257aba7d10efd0ed01d7e17e1756c744396d004336efeeed19943fac49c127ed19c5b8238825aec3a2a2817d9981cc6
║  772ac7b5b1f0099419b05f44f4de9866a745c7cb487af33adc15a30149508f6bad8c64898312b8dcd753338316c83c93005341ab8d40059935ca371dd2889208
║  d8de7ca29076e18cc65d6db81eefe97ae6cf93a2d8772e8fbfbbde5222d5ecee3b03340560ad9729f1cd66d46615be3b6b84af084fd5ace86a103ad1c4f65535
║  4c00dfa87e3d1a8e07d7416d12968c018cba23e8641ce2ae192c31a2924bc128ca58162f75b573c6552d4b7cf21f75158097a36bcf525ba987cbadd766c641af
║  4267c647ac131e49ddad6e02109bfe16736a69f3f043ca2c629c9b3562e2a7303e916ca80fd1e75ac25ba905c66bd647a3209383a4f6342cf259d01b2a8ef5fc
║  a43119fa5ad89769d094937ffea64dbcaada3c95f31e23a1468e16da93341ea169121766015df3c2168a162b48b074a1d15567f6c4a06ae0d2465da1fb85a0f9
║  896d1b750d1393840a5f99aa7ef958718aed67617e51d8c8213a6c73912c2058f87f54fe6111f816a1e77568c90500d9224966cb00e1e770ccaeda11e061a48f
║  092450dce3c1aa914ed69dc74a0682d822923b072e341ac77773349ae350c1630893f5c6b41511c291ec609e16b1c5277c43d08dcbbce96f248f6d2fe0cee520
║  49b148ab4815173fc7cee23f6eafd9b3813184355adb5e9ca9219822addeab2e4b1a5f8ce13ff1fc9706cc9dd8bfe23cb8e7a6ce7d7029aeec8e07ad43cae75e
║  c04f2afcec99aadfae9d9a19c2bd6708aaa966a5daab787f4753453c5f8cf73348d1b71143da03675b78308ec447e05960242df88a8172b68837429f219b7336
║  806332d81ebe32ebd883b1e8744b519357e25e8fc559d3611df62a4cf2bbcac0b073d9955ec89fb42201961f1aa98ee2536d49ae6317cc9dc4c7c187f3460f58
║  f6f8c4f5cad4da54b6fa3161a36a0397efb958ff628014b1b0e0b03eb44b156075cdd4efb9c59da0c091fd3198d7d9c0556028c12751604006deb9e09f8493f9
║  6d8e113f1ea7f9ccae452cd3766c75f45c0024be3f20d75c6c4f4b3d6c35c9090b8c8fb17c75faca97d7f82af631cc7abdac24df7016cb67a7f208f275f2a037
║  d6981ac7857883fda2570415b339e2fd9d0dfdfbb8bd08a7e1398e147bfb4d1a0ce53e6a0302f6b165cb69026b5bd2ebffca14f8e83c5cdfe238dfe21129f70f
║  9748666967651d36890f44692116ee22c88fd269f57f4060f8301af1e364812e71110decdc7db577cee2a6da4579462a8e3e70168769465c45bc72cbf183cdd9
║  e3be2e5b963f074cbf73b3f5dfdda4ad462b5cd7bc07822c416f2b2862310e19341d5ef392b3e2ae95c712a541d5db1e26c9eb60a44167ce5b63294b9da59ee7
║  31c9dee0dd854e1df1471c0913b2154a164e38a4000c9c2984cb915cf2b2bc666b6f3715c116382e0f48b4980cb50bf461297a982615f6deab39f8d92b845994
║  ffe417d09d0412de6e4cbabd797407be1ad22ae9ef9f691f2c419624beef187fbcfcdc7f6386a573a87429c5685d99b569e7a89b276ac305d5e67a52ebdce1e0
║  b83e80216db1d7a0174a4b912876bac3c09367ecb46687e0b22c6586a07fb451f42cdbf3def54ac3cf32b19794ad7a95400b68bfa8dec54e18cb29f46d42d8fe
║  1cc9724460dfa6b52d47f5040373b3560973046ddfc38febe3cfa21a28beb6b3bfc62fb3157942d30515ea1fb2664554b68af9ca7290f2f15d2e45c744d0e767
║  110a03cc0d1c1de0ed4c93819ca2c7f2bceda911c31731ebc13cc9d2845885b8df4c8ac4b1cac3032abdbd2e7fc71e2ef38a4d4c4f50450f1ab3727a1515df9d
║  345222d936c47303391b8ecd70a96012bfa37fa93402ba3e8cd5de58932a585482a5e9acaa6912db83df6ef3bdcb10d661e573fad8762e9786f17e656862b665
║  a34ca592db7ee9973ab9d4e3d38f69f4c2e132fc52881fb35a4badafb9272325780af13814355dae8979a730bc17630952517e0c501eee322752bab58aa4db04
║  b3a7a2627a4f22e58221c0443406890f7617a67159eb288e8bd9422ccca892338bfd19ab6524815b85faf0298a818c08c798c0968dae3c0e5aecc70b8e1e518a
║  b1e3194083dc21da89d4a84750797c7b9f0ef6c618fe82b1c6bbe550b22b9e00b0378c3c34fd20d05136d18073c682e38f7b2d486cb2b0d82eadc1935aaf45bf
║  565fd7f740bf1269ed434660fd8b76c7a666051a17a135d4e5790115da9a62115ea306940f146a3e503d08c0a981c73339d2e0536a3c77d67eea0a5ba5005aa6
║  44cc351a595b29d22e7578fabdfca0697ecb70f3b2b1422ab5dd001af6d8b2a73cfbc649c10eee0535ecfc44e12b85b1690be6b4a5d735bacc0faeb803771d32
║  38e1c80d757028a994d9825b5a7bf54414eb018e8f4dcebb82752d1d513eeb9b456384186d1e0a958bf7aaee6557af512b4a5647fb283ee918e78b0620818c7a
║  10df056a49622256bdbad62c2c583d5f77f1d33de320f05c830aea53cb8db01b846fe66e12f9dc1a31a203a17e8358dc7bc48bc53e86cb63ab52da526aabea6c
║  4d314af94fd38abda4db7353b3196f58bdbbd67b32fb045f0e715fa5678a808b99b5a955bc3448387123f7632a2eb7d422309cc482bc8381a0e03c42839d1419
║  226d1e18d205ebdf99b56c04a3ffb61a471409fa9cab42581e3cf140201b155f0b0994d8a60c82b9ad43530dd4a8bcc40f38c77cae19af118570f04fe69b4805
║  2c892c835cfd0a5a6fa037146e47a50ddcf785ed4e124cb6dfc0825b6349ba78f3f5f21d75d302645ee64ef647f83057766a0f762df7d130b704b067721d7758
║  a1f8021eb93609bfc5a5d6221253b378aeaa4272e52889f235b98d0ed6f20edea82ef0e9259fa0799b10470d020e76ef9c8e8955fd410cba482c49e58ed4f007
║  424253fc40cf0d06bf1c5a1c4faa1e70555c563cf62d1e327db6b43d402e9520fd93bb426fbddf7218f9c782b377784aaae2707d5b5640578731cf3a0f3a15b3
║  b9d4643e08e7826b31dca463ade1a773466b45cb644a0e3da2cbabcc9b4857b1fa237645f286140985fb5f246e08254b6ce4650f740d599ca9911d7605ff0234
║  0828eea4ba8db3c5dbd1585193a5706b67ecc68d0a8b859bd8bd68ea4c60555e6e284a95099f658d1e678df447c2bf3c31d756e5c77cabbbdf0545af47ac315c
║  020ad14050505a21842877001326e84aed008c3b1561626f82445f0aae0b098ee1cf7bbe30edbaa81077cc39d927bb08465bfd8336c2b0f5e7db1fd7dd82091b
║  081f99229458d2bca5e208d64326a0ae03c1fc545b34548c8d014345073ec477389cec156bfb834ccada2df59156415c4d18eed21b5e507ccbcb67b33b79b27c
║  2540f4140ecf568b856f8f921cbe1953fb49ee126cbc59dba645121d5f528f9329d1175225a86db4e8e6d69b5b55f278a1513f6593a913603f786acb52a89be4
║  41ec9bec4fb08a5063795c43799d0895fa35226d2b4f3ee55a9103370d2ff9929dcd4b7208d8b8240cf48d1035cd9610eee156fd975a33f3aa8c780d5355d854
║  9890ce8fe516335e9068908ce9f27c2a2620339e76406eb8a75e0d2cb14199f64ebd4d0b57d1d6f23dac23792fc5a693689220f526ead05e0f196ef0e045fdd9
║  f3a4cab62bd8524e1879c76c12d4d16e40d7fa2d4d73c2bcb5e6f5d6df688f5eca5d18ee4587eb5500fe42d84b1af1cc6e35fbd2c6e43bcbe1266a2247695ee7
║  37898401945517e6a0b457492fb06c696f6b491bea9c44967bfb9b3118178c4ced8ebe0cdac30a1fde24c47dc7f0416c0bec00c3039a5cfe65ff6da177e4009a
║  2b38e7403765b91a8bb228c4f2debab63ad809b20fa9edbf5c240d5b9b7fb87a4a252ea00e3e9e78cd0a1cce923bad4a8df864151c2ff5b7842441e57d2da3c9
║  e9605e809dc6557292ba9458aa179100e1badc4420e2fe7a507089b71ae54ca08e34f8b4993f64e8a0fe4304f413369e807e289face138930a1f767fd419430e
║  fd8566930ef06ee4b41abdd6daac3122c8e5adc6ff90c4dcf8db4cc5ca080a7fe07d5da39f66267b28637865cf9ba5b7b1b9123d624e6f3a639de807ff72bb55
║  b0645014b1d8bfc2d6559dc5ea0db8b9ca99af8b4ed52d6ee958f9598a3fefd80a43b16e5437cd79b7b97e656384f1be9187b2d645eda1b38de96eb692fe8a34
║  b67d93066233d1d5bd81b5beb190020f50f6652d86eea57b98f306a93f40f9057fac2615b48ab4158dd7ea32586899ddc972babb06d2ce7fa373b44fb691aa97
║  ca40b2ae67ff8a6db3456553cee4f3e400066ee35fde9613a5e56320cfafa3314464443d4d6d958933070447b1006074c58dfff644475c9b523b991be42083af
║  adb5fa06d345c296c3b097022afc849c354ebe79acfc691037ac28cc87bd42463dbea8b347e2fc2bb2f5e2d1076ea42522107d09a5a3b6c54217747ab0cb61af
║  f82b9d65e48bbd3f7a68546680845e193ac08e3eb730af154a5efcc4794278be0abb4ddc9f81f73f05421cb46da08ce04b284ea23f04a895010cee2b3f5f493d
║  11a150838be8a71b108e3ceba2e842c1f5577cd598d4ca66d8b6a8700bd8390c8f5f295d5b1e6a0f02164fed7459abe3beabebaf6970d73dfc099ce967bd3ec2
║  2378f508cf4d13dcb77671e20f83bea8594fc4ff0720cf43f1f6c74998aa7051be079c22c24ae565d719a0bef10f68e550d93ceb1db671070252f9e383d346df
║  35fb9a7c2ceb0f6dcc363176c1df8a3b4726117d67af6546b10da5462e77e4a6c95bcbaf1ec7e4207c120ab03e4c2c5abfd0bcf9e272d0dbf44f12b47fe7cdbb
║  ad7fa3f0645aacc383e958f434120995cc2afaa79b76be00af3f0672c81393292dac30fa54f2438e9e3003fcd22a75fe0bccfb8eff37db571f763ba26072e199
║  38f0ad38c8aa2e3b0e9be50073312e73c423a0e2c85ee21853b27c1d9979a257603fcb6711ca39ecfd29fc730cf9e002000dc4ccb847d503d3e2f83e08a9dedb
║  99353e6ca0234769778d1050683ec1a4c7a4f62e370240e8780417afe26cfab09f0d294f95aad79c91d1804a6c945ed18f7f88caaa190231d36facbd941e2050
║  9ff2d654c646a777325fa1e106193d13146a74451e18ae9491db907def81cef1ceb241705af219f769df7fb586e78b209ba345eace1664c2356524e63d48a134
║  0f9b8bda5e7d2aa37cf3af2eb1c744451eb9b9909cf27d6d62802450fce7e95335e90d321a2ab420858dbd6d0ed2d2221d3e35aeae8819e1bc135e320abe5427
║  fa1712de2998440c408a99bc0ace39ae00c9e822a3935c56479a10019640927dcd8dc8aff9bc410fece3963b822c3db31bc7a1f62496d1f92c635fe8ca8cd3a9
║  72c5073df579a6004b5ec15802b9cfbaa1a31c8718f224240358b404a2f98c109fff6104f34eee95d2dc8dcf97ee4e499ec7d63c183c97f9f6898ba9ae800453
║  3b7438aee16311e9be9aebbc9764657aa1c4d45acdbc470dce913add524cedf50ab73b5aeea1f6a39fdf013f6de2a545c62b66fd43251c448dfc9234d378f8f3
║  2c687484a9c70d132c36e9f2245b9295a6ccea041f246fa9bddbe24d728fa9ac2c3b41438caeb25e818f9bf1163536608aacd5e3000000000000000000000000
║  0000000000000000000000060c131b20272c34
╚═══ 1 ═══╝
*)
