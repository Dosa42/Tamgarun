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
