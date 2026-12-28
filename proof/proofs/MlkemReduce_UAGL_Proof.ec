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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3dda0e3e39a86a935920ee80d7f3442699d5042d1dffbe77fae482d2de80a31efdc2ca82bc6336efa9d266beee65987c0465c610120d12ddc8eeed38c4124709
║
║  e271a56b1831433cf3366283fc208544d156567aa2c5d7579009d264dddad81023c19fde548c1b77fc8f5d67d3024dd8617354815192ff295c8749180fc9a189
║  ef489728a879176bffc1787e447c0718bfa2fcb05157723aeb3c359d898e5c2f8c7bf5b68da4a29898a6dfac6df940f178a536ab3344d01b4b2da856d32499bb
║  d90e7613121a60d4bbadd9c4eb6db091c7ebe87afd4048e76718de7655802f074352777e339fcb921b6f93d7da8f435465fa7695d173748bf169841ca3fd7f5d
║  8ab222ad79b762a5ca08b449189efe29abf804e1c525e2359cbdb100893f39b662db7e6482b23855d906e671b74d639de466563ef9a3c29d19543da5158c76f2
║  ed21dfb58b4e81c51b402aa908fac9733db18a2795f7692111e7237f2c766ce44c020db53390879879bebf0dab3d22c30c825ee1b21f71df6c285ecae9d1956d
║  c4a13dcb1970e3ab5343e55081ab014a07178f438c6e86abaad905f94192d93e3637a525af6d5bd49f09b76b588b30cb845f4e6e1bca74acb4fc1de324592ef2
║  aff177ae9f2af87689bd48286dc8c2f26cd236d24e9cf09800f6e29177fb7e049e9f0d051ecf4056b82e3dceee377dd96444797558604d3bc59bd13610203fea
║  23173ab0d91e85a01ab759d14dfbe1ce67dc7ee3bf3b0047e6e2d8c0c0e87e76fd0ed5d624d6564e05552e561d3bb98679c3c5ef3ed266ed43e224eeb8ee75ac
║  c762971b45be70681b203e71504ab59b4a72f33299e8d2f8256f62df6146f27a7ffa56c701e7d6d7968cce2d24a78b2804bd2a88d077ee1f1edf34dc590cc227
║  14ac319f9b125201e381ebd797157dbeec3706fe03896c7229bc60de9fa051a013c92cabf0e3a48fd672fcd38fccdae5711f069e069c7130f1cbbd7344895b11
║  6b2caf3e60594d993db5e0f52d3c6a6e74b5cbf5c818ccac980c8c6b9e225fe8b30402977bdcccc77df0c52341070c2e5fbc3f01acfb349495dbf66c93b7fe85
║  d658bc8026862002595a6b0823b5e7cdd830e663d5252e842a851d5a578a6cdedd2214fc9a878538411276ccad81247ea373094d51c42d8da3ff134f5364618d
║  3794e46464c4f81f67a2a316fb3e47c1c2961aadd84bccc994f8c2fd0559a4ca97bef44742d807209103608cf56bb0581b96c89d0899b59d5050fad654bb96fa
║  393ce9584af81cca3402a2dd8b9571fe48f219e93a770509da3127fe31a6a26b9da8953ea86228cd6dbcef0fd5599abc7cdb7ebb57b7bd9f058d15dfc47a85e7
║  27c6d7e41a3a12768906de955ac495058e6d523b6f3dbe08fb5b08af2eec8a34b3d4915abf02b49d7ea393cf04292af1bce25c72a17f584ffce556f4f89a5a22
║  02d8ffdcadce0c01ee9401e429a134503c5b7a475aa184cb6c2d1d02c18972d2b9445c6413264fd258b404997e4a92e6bfb4e959ac19b1d1fd2179a80cfcf4e2
║  a90f3598c66090c1b2d19f3fd081a78b7e2a8b7f583e85f9170621de38a7d2935f8fe7aa61bdeca0fb1637aac5f64eeb2930e3384c80e39167234fc735463414
║  8302ab0f23fdb3194def242300a5bcc67f99db32f07a6945f2476ee3f0b420a5b5524107638a73b83cefb10f1915e57aa9aae0cdcd2962d0a05217685b19a670
║  10aabae28ac0e0f62c822be2c1ae1708e8e58880fff6a2a9a37036074b65d43eed89a43be1ec4e8357080bde3f962f9abf7803ddf32ad51c7f590a532df2b32b
║  47fd47f7b307eb9fe548cc0b785c029f0ef20b19f977b25d6804c539cfbeaf8631c74f912591f8d2abc8663b0a0d07ef697d43c283f50a20bbc2ddb9a50d1b8e
║  141f7739e7ee21142d367be7ea1babfa70566ca10a648cbec9c1799296a9d75e0a9450dcd6001b7626a47ea88d1ff93642663f6076cf168964c082e43082b861
║  f8abc8a7e66b8931fae0e656ff2a39c08ad26293f0a6a393aafcc99305ee58d64dd07581bbd486b487ce8244ccc8d950cae1a84e49adfa0928064889adc1d3e2
║  cf0b14de8ce67b9b5aa3b705aa91259c57bebacd0053847e5c56f229216c2a3521f2ec4c043b2036e263da3e8fda082303029c44cc3f85a4df31ff91af2dd6e1
║  10fb40f9eadbef1ac1f6d9ec50f91269ec378406cfefceeac821e4b28408cbdd672dfb1bd8d8e2482fa1debcb9f17ff1d37272ece2c7824d52f353e1ffa948e4
║  7049da99be5b932439b833a667edcfc9d51cfcdddb5b2d60048cbbb5d1464f7deb258b63b715aa6ee09c1ea9a717848ade0c1985ea3f23a569fc5d8542b678a2
║  6fd3339baa76f0445bd3844d0d39e75b7c05cc03ce00285155e2fd8059c7b169531fd89dd9165f6649659e315e28c3c263de6386359d5c9c7e3b4447481a2c34
║  00f8e3316f4fb50a86ec5f4ea8b89866f972cd4e2c7aeb0a90e430de2dc37565608e4f71143159f44db012e4c2b43243b5a04703a234079541a897ef5e5efd06
║  ccccf58df1cbae81d0d6609c65f7e4b69efc36838739f197d0a7035e12d276f2a6d98500a1e9259690c264fd88739ed80461d9fe8cd49070cb4e0e3b62be5eb4
║  898671dd73187236876d00db1a61d2001c5c9fe937e7c0923c64b5e0a55948c3cf1594814ba0d83b1186cbb60eed52e2258127df3b70e87036a7301a4a455cd9
║  486a62279947ae4c2c99d9eb9a25a5a3f4b26ab393cb3f599a8f90832b0db65d7d98c08b3616890c5ea487cb899ebaf869a6043f9270b4d81f47aa08d8d43129
║  69103030d960af0153b236a76fa65cfd9d8991f72bcaa95b1f3c8feb55965fb87ea409aa721332bd8c7e0934f453fa2b0d17ae9301a84e934f41c67ef5bf4cd2
║  37ee9b26b45a0b2d9e6e30b3f7a3f061534aea7d36cb5cccdbcef14afa0aa971ed48d9e71e5aaf731258b52cd221eb049d45f4d5d549b1d273d8010fbe20662a
║  5177bd4ed9e948c42f0f38c11adefd4cbbb385afc774be1a7ca548c5ee28b18b4511c9a76d0ca664adaa44e1a8f2355724517418de63a79218e5234f49254628
║  85b5b9d5182e6542ad753cee7088249c6ccbe999e8298c1d3d91d74396548c0f3ccfca8d34582b2974db20aeb749f5f77dddfb367d8d1d91933835ef95a4f134
║  bd6ec18b39ea31afbc0e3b3da8a7e80b82c757dd7b9f8f8b30488d921d831aa81b17458fa8172fae78c67bfa8cd8b205ded77d575c418077ef87454d838127cb
║  8810c89ec701265207be8f93f173fdf8e5f61b5f993f855b811712f55b98b3fab585663425faf40ba6918b23678ba7b615641f4f8b8302416679c8eb7a3b8994
║  7e73ead3102bb205ed08f9027d5f1554fbe55d34f688bf6c131cd7a16eec7a4d574b0862fe91213d864a0097f70f73f08f6a2316c9850d2df9cf4df0294a0a22
║  a239b9ba8a78201420e9a4506641b6dd3f57c00e86918ab7e682f16c035907dc2743452a643a83591d3e2372081e710db2b7c35fe395160e54289a868e5446e0
║  00d0f39959d0901b040d0879d6daf5b735b0b0bd95eb38bf5c3a6ebaba35726226378b36f25c6d4ba2a7e1989d10e0984905c8daf4d520b12c086f689183cfd8
║  bfd7a683a14fcfb264b5833670cd6beca48948064b4b99944c9a5430a282407bb6f02f6c86994eaf07a0c2512aa4006134491d88b38b54afc47043ad714a23e8
║  aefc9c3ee422cad5fcc22416aea58295dddaf5d1b1a9d498b88db8f47cd303327348af854309529108fc7fbf04268beeee2a56fe6ca8662d51c85f871dec1f87
║  29f8ba805c603843d02e98f5139e854abbd2d286b679d404f41edeb90e1f7eff590394570e49820776eaca85f33f085dc6dc8f71946b46d99a851749d0ec5749
║  f099f1da9cb75210a08db1a4d48c318895ec60a4afd40f09e46d4bbeb8b7f12f77ef62a6842678bb2f580580b644768b375a92e99c311bb730f576744e7a2e5e
║  06a1c8dc048b6de4bd4689976389815330c0210571caddaf32e6625bbb735af7b9058d90cf7762a61733b982b513c2b144095eaa89ce2d67f15dcca2f55d402f
║  345d333fcb8cd66b46ac447d4fab2bbf518dc60043b5f5c0d0c8e10031b65d29b54a6cbcbd2368d3fe95bec3ba915e9ad017b1ae18526d911889afe8ed4b8688
║  a3d2757cbb4ce6d76c5881aa48355679ba6e6e3c3fc69e7e5e7fa135447bab0871ac56498810aba5b0826a1d337ab48385fe05980e884fe4a30699fa66452cc1
║  7d7934b1b8535521b91e06418ac6b47f3396a9c5ce4852f9d6f2f43ab4a98d9e4088d706d7646a3b2633a97379ac801ec77df8ecce235ad89ac44ff6ed250ada
║  72b2dcd870b4fa31f9b91a8dd4d4ef1b013a0d0dcafddbf59246c067e0b8b700248269c8209a7d632adf15c57ba0d7a37298ec2937727b94172d5d2c6c819eb3
║  14e7fb406ca2dfd14631614ea57f9970e460d388bb2a030941c382346a565d1fd387982cd55a9070df541e9ccfce6ed73f40172e3adef7803fb095a33d2e4a4f
║  eeea30dbe2fd099a5a3fbc6407ba30fc634e4bdcbd05615a35a5ed87cc016b35cd4c6b944b7c0149246edd0e65d09e66c87e2a5de60456d78e7610364444ca52
║  409570f73264ebb12c89b5d7f047036f8ee6dcf53f0f9c9da3cb20e85b44e0783397e44c0637c8bdc536028c4c5d8a650e181a0f025326f806983252cf7ba9fe
║  e914210dc65a344afcc6bfd3f5b63a708cb784372c3e6e3f6b9f1cfe284e2f1087183947865ff3099daed9a205804c0be1f81d2581f72e4c95f4e5e167902b9f
║  f611444ee5bfa15ca7741e5bb2134a8fe6399046bfaef23e5c2c95b22cce0f2aa1f2d0a14ef8f47fa9193e50941df8d6c715af9acdd456c54933094349cf043c
║  d442408580751a632346e80489a8814b0d45f5de0f160f1289fb2c574b5c9dbf63b117244c9104874bfcec159fcdae07821fc5af861f9176ee180bb49ff894df
║  9f320ec846d88d957ea8028f18d3a8eba1026a4ac6ea9f7e8c09d0e5dc6f0f6737d3faad249ed1d4863a763b661d4bc18fc09b02f7ee4663b6b6c848fb3283ee
║  967f88d079cd195a94e5c123d5f0244b15e2fe2dc1131cd5b0e975117c3b0ee2dc4e52ee9aa52b6bd59a55c2823f83adba6dd2cc43e8f6fd2d9aca555c58fe14
║  1b8f653d108c20c67820aff370fabeab62b20c02c247da29d4d3cde7b201cf990e1b3e8a5dba426de24f86a06741e04313b5c0801c52296d8e290308467131b0
║  afddfb4747e7ae52a384e17f0718887ec92efee2ef0237797496ed458069ab918dab768b9d37b1dd411c54e55cac0d8b9b966cdc7dabc14af99dd9bc23ca86e3
║  1cec7b8f2eaa6ded075725a2baf4b3d6c5c19a9b1221c4a62f01d5e0af84b557e9e8e378f2536f06c284351acb83e1e3b978b9d4a5693e5a2caf1ecc974544f7
║  bc834d26c0e57aadb5d52af5216cf195d3b7c681542289f4c846e851912f7bee1ce8355831c45be523b190f0601a3662ab9f67f2a22edad881412ea34cfa10dd
║  7b6d2e8eea555f3607d8587356bdbbc83acd7edcbf25c681a6b7baf67b07a1e35537251645f16fd01d439f2881176d6dced52ce7d8a51847fa681cb8306506ee
║  e3fac2e8a3a9620117328e9f6c4a14feab931ad806973fdf75f21ffb029fbe1c0c9a7bb15c179d4c88ea2a9950d3f6eb0958ed9ea0c5e7febd3774a05761416a
║  19f8777c95c67e1f31189d6a7e0aa5f80b9ebc6b6f71ccaafcd62fa2fb9381b83626e788288c267750ede84cebb9cd27b0202207ab7cb99a3480fb152fbe2450
║  fdd16964ae92205ca869045d2dfb8d77982a50190e4af172758556ca3f275e6d706f4f9757f0998350ee0d6c233c8b71c46ebc2312208797ef641960e2cf8a8d
║  ca0c4d6b8d08499ab5db83c693c565b5a3cb0414f00dcda1da042f125ea1ecc6b439869dc688123bb99189300978323b76f781880fc304f7d4d5daf6beea2199
║  0fc841abd7080a13d163e295decb05536d48ec023a98b5537268fa6067e9882f238d72e8cd95dc290303276fa25f158a152d04a05ea5104ab7ee71da143da608
║  90076736f75ee969932a7de0d81d3502273748b4dcd4f1a8aa35ffb7bb14a52f30f9052b1500d9150db925b8104b52fecbf277bb86451eb7fdaf05ef698a0260
║  1b95c6751135a1489445ccfb92ef66fc340a2c219255ce9095f0f7af2424a8df122a7e1c83c527f52d0bee74120488ee8e3490656cff5c6de8f7d78c6b3402aa
║  62bde7b626e1b8d4e636fec190c088b3d4b02bf9a25116b882bdd67071c9e65aec54e520a39c5fb85ad5340a064575c402257bd06196c27f7d8d9567fdaddfe1
║  4b3100822f737356a5995b0b8d9385b7bef08dfb8155a49f3c0cb8e7ea1cf8b181d99bc2594c1f73187d55a36cfbc7760b90ec5166a8ce9a6fa3d2ebdf53aa2c
║  ef9241759ddd83f14872cfce015bcbaa580e4060f4434e46f4e94f600b3e1260c2c5bb97243b245634e4b4ba384db37f25bea5e4c03647dfca664def283a6f4c
║  296487a5aab4bdc91e38456579858f98b6fb32383c46549497a1d10d8e97bcef3e4c596fcee10a0b183b4b4e51787e8188b0e1477a475d61679ccadee3000000
║  000000000000000000000008121b202633353d
╚═══ 1 ═══╝
*)
