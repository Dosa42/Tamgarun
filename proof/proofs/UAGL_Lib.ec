(* Lemmas shared by the ML-KEM, SHA-3 and ML-DSA proofs: the word operators of
   UAGL_Sem on integers in range, loop counters, INT32 polynomials and bytes in
   memory, frames, vectors of polynomials, bit streams. *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
require import BitEncoding.
(*---*) import BS2Int.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
require import UAGL_Sem.

(* ------------------------------------------------------------------------- *)
(* Integers                                                                   *)

lemma mul_cancel (a b c : int) : 0 < c => a * c = b * c => a = b.
proof. by move=> hc h; rewrite -(mulzK a c) 1:/# h mulzK /#. qed.

lemma mul_lt (a b c : int) : 0 < c => a * c < b * c => a < b.
proof. by move=> hc; rewrite ltr_pmul2r. qed.

lemma block_le (n i k : int) : 0 <= n => 0 <= i < k => 0 <= n * i /\ n * i + n <= n * k.
proof. by move=> hn hi; have := ler_wpmul2l n hn (i + 1) k _; smt(). qed.

lemma bs_cat (f : int -> bool) (n m : int) :
  0 <= n => 0 <= m =>
  bs2int (mkseq f (n + m)) = bs2int (mkseq f n) + 2 ^ n * bs2int (mkseq (fun i => f (n + i)) m).
proof. by move=> hn hm; rewrite mkseq_add // bs2int_cat size_mkseq ler_maxr. qed.

(* ------------------------------------------------------------------------- *)
(* 64-bit words                                                               *)

lemma modulusE : W64.modulus = 18446744073709551616 by done.

lemma to_uint_small n : 0 <= n < 18446744073709551616 => to_uint (W64.of_int n) = n.
proof. by move=> h; rewrite W64.of_uintK pmod_small. qed.

lemma sintK (a : W64.t) : W64.of_int (to_sint a) = a.
proof.
rewrite W64.to_sintE /W64.smod /=.
case: (9223372036854775808 <= to_uint a) => _ /=; last by [].
rewrite -W64.of_int_mod modulusE.
have ->: to_uint a - 18446744073709551616 = (-1) * 18446744073709551616 + to_uint a by ring.
by rewrite modzMDl -modulusE W64.to_uint_mod.
qed.

lemma sint_small n :
  -9223372036854775808 <= n < 9223372036854775808 => to_sint (W64.of_int n) = n.
proof. by move=> h; rewrite W64.to_sintK_small //=; smt(). qed.

lemma uaddc (x : W64.t) (c : int) :
  0 <= c => to_uint x + c < 18446744073709551616 =>
  to_uint (u_add x (W64.of_int c)) = to_uint x + c.
proof.
move=> hc hs; rewrite /u_add W64.to_uintD_small to_uint_small //; smt(W64.to_uint_cmp modulusE).
qed.

lemma uaddv (x y : W64.t) :
  to_uint x + to_uint y < 18446744073709551616 =>
  to_uint (u_add x y) = to_uint x + to_uint y.
proof. by move=> h; rewrite /u_add W64.to_uintD_small //; smt(modulusE). qed.

lemma usubv (x y : W64.t) :
  to_uint y <= to_uint x => to_uint (u_sub x y) = to_uint x - to_uint y.
proof. by move=> h; rewrite /u_sub W64.to_uintB // uleE. qed.

lemma subc (x : W64.t) (c : int) :
  0 <= c <= to_uint x => to_uint (u_sub x (W64.of_int c)) = to_uint x - c.
proof.
move=> hc; have h := W64.to_uint_cmp x; have e: to_uint (W64.of_int c) = c by rewrite to_uint_small //;
  smt(modulusE).
by rewrite usubv e //; smt().
qed.

lemma mulc (c : int) (x : W64.t) :
  0 <= c => c * to_uint x < 18446744073709551616 => c < 18446744073709551616 =>
  to_uint (u_mul (W64.of_int c) x) = c * to_uint x.
proof.
move=> hc hx hc'; have h0 := W64.to_uint_cmp x.
by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
qed.

lemma sadd1 (i n : W64.t) :
  u_lt i n => to_sint (u_add i W64.one) = to_sint i + 1.
proof.
rewrite /u_lt /u_add => h; have /= hn := W64.to_sint_cmp n; have /= hi := W64.to_sint_cmp i.
have e1: to_sint W64.one = 1 by rewrite sint_small.
by rewrite W64.to_sintD_small e1 //=; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Comparisons                                                                *)

lemma ltc (x : W64.t) (c : int) :
  0 <= c < 9223372036854775808 => to_uint x < 9223372036854775808 =>
  (u_lt x (W64.of_int c) <=> to_uint x < c).
proof.
move=> hc hx; rewrite /u_lt !W64.to_sintE /W64.smod /= to_uint_small //; smt().
qed.

lemma ltv (a b : W64.t) :
  to_uint a < 9223372036854775808 => to_uint b < 9223372036854775808 =>
  (u_lt a b <=> to_uint a < to_uint b).
proof. by move=> ha hb; rewrite /u_lt !W64.to_sintE /W64.smod /=; smt(). qed.

lemma gtv (a b : W64.t) : to_uint a < 9223372036854775808 => to_uint b < 9223372036854775808 =>
  (u_gt a b <=> to_uint b < to_uint a).
proof. by move=> ha hb; rewrite /u_gt !W64.to_sintE /W64.smod /=; smt(). qed.

lemma gev (a b : W64.t) : to_uint a < 9223372036854775808 => to_uint b < 9223372036854775808 =>
  (u_ge a b <=> to_uint b <= to_uint a).
proof. by move=> ha hb; rewrite /u_ge !W64.to_sintE /W64.smod /=; smt(). qed.

lemma subc1 (x : W64.t) : 1 <= to_uint x => to_uint (u_sub x W64.one) = to_uint x - 1.
proof. by move=> hx; rewrite /u_sub W64.to_uintB ?uleE /= /#. qed.

lemma gtc (x : W64.t) (c : int) :
  0 <= c < 9223372036854775808 => to_uint x < 9223372036854775808 =>
  (u_gt x (W64.of_int c) <=> c < to_uint x).
proof.
move=> hc hx; rewrite /u_gt !W64.to_sintE /W64.smod /= to_uint_small //; smt().
qed.

lemma gec (x : W64.t) (c : int) :
  0 <= c < 9223372036854775808 => to_uint x < 9223372036854775808 =>
  (u_ge x (W64.of_int c) <=> c <= to_uint x).
proof.
move=> hc hx; rewrite /u_ge !W64.to_sintE /W64.smod /= to_uint_small //; smt().
qed.

lemma ueq_of (a b : int) :
  0 <= a < 18446744073709551616 => 0 <= b < 18446744073709551616 =>
  u_eq (W64.of_int a) (W64.of_int b) = (a = b).
proof.
move=> ha hb; rewrite /u_eq; apply eq_iff; split => [h | -> //].
by have := to_uint_small a ha; rewrite h to_uint_small.
qed.

lemma step_ok (x : W64.t) (n : int) :
  0 <= n < 9223372036854775807 => 0 <= to_uint x <= n => u_lt x (W64.of_int n) =>
  0 <= to_uint (u_add x W64.one) <= n /\ n - to_uint (u_add x W64.one) < n - to_uint x.
proof.
move=> hn hx hlt.
have hxn: to_uint x < n by move: hlt; rewrite ltc //; smt().
by rewrite uaddc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Shifts, masks and products of integers in range                            *)

lemma sar_of (x : int) (n : int) :
  -9223372036854775808 <= x < 9223372036854775808 => 0 <= n < 64 =>
  u_sar (W64.of_int x) (W64.of_int n) = W64.of_int (x %/ 2 ^ n).
proof.
move=> hx hn; rewrite /u_sar sint_small // W64.to_uintK_small /=; 1: smt().
by rewrite (pmod_small n 64) 1:/#.
qed.

lemma shr1 (x : W64.t) : to_uint (u_shr x (W64.of_int 1)) = to_uint x %/ 2.
proof. by rewrite /u_shr W64.to_uint_shr //=. qed.

lemma sar1 (x : W64.t) :
  to_uint x < 9223372036854775808 => to_uint (u_sar x (W64.of_int 1)) = to_uint x %/ 2.
proof.
move=> h; have h0 := W64.to_uint_cmp x.
rewrite -{1}(W64.to_uintK x) sar_of //= 1:/# to_uint_small //; smt().
qed.

lemma usub1 (x : W64.t) : 1 <= to_uint x => to_uint (u_sub x (W64.of_int 1)) = to_uint x - 1.
proof. by move=> h; rewrite /u_sub W64.to_uintB //= uleE /= /#. qed.

lemma shl1 (x : W64.t) :
  to_uint x < 9223372036854775808 => to_uint (u_shl x (W64.of_int 1)) = 2 * to_uint x.
proof.
move=> h; rewrite /u_shl W64.to_uint_shl //= pmod_small; smt(W64.to_uint_cmp).
qed.

lemma shr_of (x n : int) :
  0 <= x < 18446744073709551616 => 0 <= n < 64 =>
  u_shr (W64.of_int x) (W64.of_int n) = W64.of_int (x %/ 2 ^ n).
proof.
move=> hx hn; rewrite /u_shr (to_uint_small n) 1:/# (pmod_small n 64) //.
by rewrite W64.shrDP 1:/# /= pmod_small.
qed.

lemma shl_of (x n : int) :
  0 <= n < 64 => u_shl (W64.of_int x) (W64.of_int n) = W64.of_int (x * 2 ^ n).
proof.
move=> hn; rewrite /u_shl (to_uint_small n) 1:/# (pmod_small n 64) //.
by rewrite W64.shlMP 1:/#.
qed.

lemma and_of (x k : int) :
  0 <= x < 18446744073709551616 => 0 <= k =>
  u_and (W64.of_int x) (W64.of_int (2 ^ k - 1)) = W64.of_int (x %% 2 ^ k).
proof. by move=> hx hk; rewrite /u_and W64.and_mod // to_uint_small. qed.

lemma or_of (x y k : int) :
  0 <= k < 64 => 0 <= x < 2 ^ k =>
  u_or (W64.of_int x) (W64.of_int (y * 2 ^ k)) = W64.of_int (x + y * 2 ^ k).
proof.
move=> hk hx; rewrite /u_or W64.orw_disjoint; last by rewrite W64.of_intD.
have h2: 2 ^ k <= 2 ^ 63 by apply ler_weexpn2l; smt().
apply W64.wordP => i hi; rewrite W64.andwE W64.zerowE -W64.shlMP 1:/# W64.shlwE.
case: (i < k) => hik; first by rewrite (W64.get_out _ (i - k)) /#.
rewrite W64.of_intwE hi /= /W64.int_bit (pmod_small x) /=; first by move: h2 => /= /#.
rewrite (divz_small x) //.
by have := ler_weexpn2l 2 _ k i _; smt().
qed.

lemma and_mask (x c : int) :
  -9223372036854775808 <= x < 9223372036854775808 =>
  u_and (u_sar (W64.of_int x) (W64.of_int 63)) (W64.of_int c)
  = W64.of_int (if x < 0 then c else 0).
proof.
move=> hx; rewrite sar_of //= /u_and.
case: (x < 0) => h.
+ have ->: x %/ 9223372036854775808 = -1 by smt().
  by rewrite W64.of_intN W64.minus_one W64.and1w.
have ->: x %/ 9223372036854775808 = 0 by smt().
by rewrite W64.and0w.
qed.

lemma mask_of (d : int) :
  0 <= d < 64 =>
  u_sub (u_shl W64.one (W64.of_int d)) W64.one = W64.of_int (2 ^ d - 1).
proof. by move=> hd; rewrite shl_of // /u_sub W64.of_intD W64.of_intN. qed.

lemma smul32 (a b : W64.t) :
  -2147483648 <= to_sint a <= 2147483648 => -2147483648 <= to_sint b <= 2147483648 =>
  to_sint (u_mul a b) = to_sint a * to_sint b /\
  -4611686018427387904 <= to_sint a * to_sint b <= 4611686018427387904.
proof.
move=> ha hb.
have hab: `|to_sint a * to_sint b| <= 4611686018427387904.
+ rewrite normrM.
  have ->: 4611686018427387904 = 2147483648 * 2147483648 by done.
  by apply ler_pmul; smt().
rewrite /u_mul -(sintK a) -(sintK b) W64.of_intM' !sintK sint_small; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Conversions between W64 and W32, W8                                        *)

lemma trunc_of (x : int) : u_trunc32 (W64.of_int x) = W32.of_int x.
proof.
rewrite /u_trunc32 W64.of_uintK -W32.of_int_mod modz_dvd //.
by rewrite W32.of_int_mod.
qed.

lemma sext_sint (w : W32.t) :
  to_sint (u_sext32 w) = W32.to_sint w /\
  -2147483648 <= W32.to_sint w < 2147483648.
proof.
have /= h := W32.to_sint_cmp w.
by rewrite /u_sext32 sint_small /=; smt().
qed.

lemma sintK32 (x : W32.t) : W32.of_int (W32.to_sint x) = x.
proof.
rewrite W32.to_sintE /W32.smod /=.
case: (2147483648 <= W32.to_uint x) => _ /=; last by [].
have mE: W32.modulus = 4294967296 by done.
rewrite -W32.of_int_mod mE.
have ->: W32.to_uint x - 4294967296 = (-1) * 4294967296 + W32.to_uint x by ring.
by rewrite modzMDl -mE W32.to_uint_mod.
qed.

lemma trunc_add (x : W32.t) (M : int) :
  u_trunc32 (u_add (u_sext32 x) (W64.of_int M)) = x + W32.of_int M.
proof.
by rewrite /u_add /u_sext32 W64.of_intD' trunc_of W32.of_intD sintK32.
qed.

lemma trunc_add2 (x y : W32.t) : u_trunc32 (u_add (u_sext32 x) (u_sext32 y)) = x + y.
proof. by rewrite {2}/u_sext32 trunc_add sintK32. qed.

lemma trunc_sub (x : W32.t) (M : int) :
  u_trunc32 (u_sub (u_sext32 x) (W64.of_int M)) = x - W32.of_int M.
proof.
by rewrite /u_sub /u_sext32 W64.of_intS' trunc_of W32.of_intS sintK32.
qed.

lemma trunc_sub2 (x y : W32.t) : u_trunc32 (u_sub (u_sext32 x) (u_sext32 y)) = x - y.
proof. by rewrite {2}/u_sext32 trunc_sub sintK32. qed.

lemma sadd_sext (x y : W32.t) :
  to_sint (u_add (u_sext32 x) (u_sext32 y)) = W32.to_sint x + W32.to_sint y.
proof.
have /= hx := W32.to_sint_cmp x; have /= hy := W32.to_sint_cmp y.
by rewrite /u_add /u_sext32 W64.of_intD' sint_small; smt().
qed.

lemma ssub_sext (x y : W32.t) :
  to_sint (u_sub (u_sext32 x) (u_sext32 y)) = W32.to_sint x - W32.to_sint y.
proof.
have /= hx := W32.to_sint_cmp x; have /= hy := W32.to_sint_cmp y.
by rewrite /u_sub /u_sext32 W64.of_intS' sint_small; smt().
qed.

lemma trunc8_of (x : int) : u_trunc8 (W64.of_int x) = W8.of_int x.
proof.
rewrite /u_trunc8 W64.of_uintK -W8.of_int_mod modz_dvd //.
by rewrite W8.of_int_mod.
qed.

lemma trunc8_and (x : int) :
  0 <= x < 18446744073709551616 =>
  u_trunc8 (u_and (W64.of_int x) (W64.of_int 255)) = W8.of_int x.
proof.
move=> hx; have := and_of x 8 hx _ => //= ->.
by rewrite trunc8_of W8.of_int_mod.
qed.

lemma zext8_of (w : W8.t) : u_zext8 w = W64.of_int (to_uint w) /\ 0 <= to_uint w < 256.
proof. by rewrite /u_zext8; have /= := W8.to_uint_cmp w. qed.

lemma trunc_zext8 (w : W8.t) : u_trunc8 (u_zext8 w) = w.
proof. by have [-> h] := zext8_of w; rewrite trunc8_of W8.to_uintK. qed.

lemma trunc8_bit (w : W64.t) b : 0 <= b < 8 => (u_trunc8 w).[b] = w.[b].
proof.
move=> hb; rewrite /u_trunc8 W8.of_intwE hb /= /W8.int_bit modz_pow2_div 1:/# modz_dvd.
+ by have /= := dvdz_exp2l 2 1 (8 - b); apply => /#.
by rewrite (W64.get_to_uint w b); smt().
qed.

(* ------------------------------------------------------------------------- *)
(* INT32 scalars: a slot is read as the signed value of its low 32 bits      *)

op smod32 (x : int) : int = (x + 2147483648) %% 4294967296 - 2147483648.

lemma smod32_small x : -2147483648 <= x < 2147483648 => smod32 x = x.
proof. by move=> h; rewrite /smod32 pmod_small /#. qed.

lemma smod32_bnd x : -2147483648 <= smod32 x < 2147483648.
proof. by rewrite /smod32; smt(modz_cmp). qed.

lemma smod32_cong x : exists k, smod32 x = x + k * 4294967296.
proof. by exists (- (x + 2147483648) %/ 4294967296); rewrite /smod32 modzE; ring. qed.

lemma sint32_of (x : int) : W32.to_sint (W32.of_int x) = smod32 x.
proof.
rewrite W32.to_sintE /W32.smod W32.of_uintK /= /smod32.
by have := modz_cmp x 4294967296 _ => //; smt().
qed.

lemma ldrsw_of (x : int) : u_ldrsw (W64.of_int x) = W64.of_int (smod32 x).
proof. by rewrite /u_ldrsw trunc_of /u_sext32 sint32_of. qed.

lemma ldrsw_small (x : int) :
  -2147483648 <= x < 2147483648 => u_ldrsw (W64.of_int x) = W64.of_int x.
proof. by move=> h; rewrite ldrsw_of smod32_small. qed.

lemma ldrsw_u (v : W64.t) : to_uint v < 2147483648 => u_ldrsw v = v.
proof.
move=> h; have h0 := W64.to_uint_cmp v.
by rewrite -{1}(W64.to_uintK v) ldrsw_small 1:/# W64.to_uintK.
qed.

lemma ldrsw_sint (v : W64.t) :
     u_ldrsw v = W64.of_int (to_sint (u_ldrsw v))
  /\ -2147483648 <= to_sint (u_ldrsw v) < 2147483648.
proof. by rewrite sintK /u_ldrsw; have [-> h] := sext_sint (u_trunc32 v). qed.

lemma smull_of (x y : int) :
  -2147483648 <= x < 2147483648 => -2147483648 <= y < 2147483648 =>
  u_smull (W64.of_int x) (W64.of_int y) = W64.of_int (x * y).
proof. by move=> hx hy; rewrite /u_smull !trunc_of !sint32_of !smod32_small. qed.

lemma smull_sext (x y : W32.t) :
     u_smull (u_sext32 x) (u_sext32 y) = W64.of_int (W32.to_sint x * W32.to_sint y)
  /\ to_sint (W64.of_int (W32.to_sint x * W32.to_sint y)) = W32.to_sint x * W32.to_sint y
  /\ -4611686018427387904 <= W32.to_sint x * W32.to_sint y <= 4611686018427387904.
proof.
have [ex hx] := sext_sint x; have [ey hy] := sext_sint y.
have [_] := smul32 (u_sext32 x) (u_sext32 y) _ _; 1,2: by rewrite ?ex ?ey /#.
rewrite ex ey => hb; rewrite sint_small 1:/#; split => //.
by rewrite /u_sext32 smull_of.
qed.

(* (a << 32) >> 32 on an INT64: the signed low half                          *)
lemma low32 (a : int) :
  u_sar (u_shl (W64.of_int a) (W64.of_int 32)) (W64.of_int 32) = W64.of_int (smod32 a).
proof.
rewrite shl_of //=.
have [k ek]: exists k, a = smod32 a + k * 4294967296.
+ by have [k ->] := smod32_cong a; exists (-k); ring.
have ->: W64.of_int (a * 4294967296) = W64.of_int (smod32 a * 4294967296).
+ rewrite {1}ek -W64.of_int_mod modulusE.
  have ->: (smod32 a + k * 4294967296) * 4294967296
           = k * 18446744073709551616 + smod32 a * 4294967296 by ring.
  by rewrite modzMDl -modulusE W64.of_int_mod.
have h := smod32_bnd a.
by rewrite sar_of //=; [smt() | rewrite mulzK].
qed.

(* ------------------------------------------------------------------------- *)
(* INT32 elements and polynomials of 256 coefficients in memory               *)

lemma store_load32_eq m p w : loadW32 (storeW32 m p w) p = w.
proof.
apply W4u8.wordP => i hi.
by rewrite loadW32_bits8 // /loadW8 get_storeW32E /#.
qed.

lemma store_load32_neq m p p' w :
  p + 4 <= p' || p' + 4 <= p => loadW32 (storeW32 m p w) p' = loadW32 m p'.
proof.
move=> h; apply W4u8.wordP => i hi.
by rewrite !loadW32_bits8 // /loadW8 get_storeW32E /#.
qed.

lemma addr32 (s i : W64.t) :
  to_uint s + 1024 <= 18446744073709551616 => 0 <= to_uint i < 256 =>
  u_addr32 s i = to_uint s + 4 * to_uint i.
proof.
move=> hs hi.
have e: to_uint (i `<<<` 2) = 4 * to_uint i by rewrite W64.to_uint_shl //= pmod_small; smt().
by rewrite /u_addr32 W64.to_uintD_small e //; smt(modulusE).
qed.

op coefs_at (m : global_mem_t) (p : int) : W32.t Array256.t =
  Array256.init (fun i => loadW32 m (p + 4 * i)).

op frame32 (m0 m : global_mem_t) (p : int) =
  forall a, !(p <= a < p + 1024) => m.[a] = m0.[a].

op part (f : W32.t -> W32.t) (C : W32.t Array256.t) (n : int) : W32.t Array256.t =
  Array256.init (fun j => if j < n then f C.[j] else C.[j]).

lemma coefs_load m p i :
  0 <= i < 256 => loadW32 m (p + 4 * i) = (coefs_at m p).[i].
proof. by move=> hi; rewrite /coefs_at Array256.initiE. qed.

lemma coefs_store m p i w :
  0 <= i < 256 =>
  coefs_at (storeW32 m (p + 4 * i) w) p = (coefs_at m p).[i <- w].
proof.
move=> hi; apply Array256.tP => j hj.
rewrite /coefs_at Array256.initiE // Array256.get_setE //.
case: (j = i) => [->> | hne]; first by rewrite store_load32_eq.
by rewrite store_load32_neq 1:/# Array256.initiE.
qed.

lemma frame32_store m0 m p i w :
  frame32 m0 m p => 0 <= i < 256 => frame32 m0 (storeW32 m (p + 4 * i) w) p.
proof. by move=> hf hi a ha; rewrite get_storeW32E hf //; smt(). qed.

lemma frame32_trans m0 m1 m2 p : frame32 m0 m1 p => frame32 m1 m2 p => frame32 m0 m2 p.
proof. by move=> h1 h2 a ha; rewrite h2 // h1. qed.

lemma part_step f C n :
  0 <= n < 256 => (part f C n).[n <- f C.[n]] = part f C (n + 1).
proof.
move=> hn; apply Array256.tP => j hj.
rewrite Array256.get_setE // /part !Array256.initiE //=; smt().
qed.

lemma part_at f C n : 0 <= n < 256 => (part f C n).[n] = C.[n].
proof. by move=> hn; rewrite /part Array256.initiE. qed.

lemma part0 f C : part f C 0 = C.
proof. by apply Array256.tP => j hj; rewrite /part Array256.initiE //= /#. qed.

lemma part256 f C : part f C 256 = Array256.map f C.
proof. by apply Array256.tP => j hj; rewrite /part Array256.initiE //= mapiE /#. qed.

(* ------------------------------------------------------------------------- *)
(* Memory regions                                                             *)

op frameN (m0 m : global_mem_t) (p n : int) =
  forall x, !(p <= x < p + n) => m.[x] = m0.[x].

op disjN (a n b l : int) = a + n <= b \/ b + l <= a.

op sepN (r a n : int) = a = r \/ disjN r n a n.

lemma coefs_frameN m0 m p n x :
  frameN m0 m p n => disjN p n x 1024 => coefs_at m x = coefs_at m0 x.
proof.
move=> hf hd; apply Array256.tP => i hi; rewrite /coefs_at !Array256.initiE //=.
apply W4u8.wordP => j hj.
by rewrite !loadW32_bits8 // /loadW8 hf //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Vectors: polynomial i of the vector at p starts at p + 1024 i              *)

op vec_at (m : global_mem_t) (p i : int) : W32.t Array256.t =
  coefs_at m (p + 1024 * i).

lemma vec_frameN m0 m p n a k i :
  frameN m0 m p n => disjN p n a (1024 * k) => 0 <= i < k => vec_at m a i = vec_at m0 a i.
proof. by move=> hf hd hi; apply (coefs_frameN _ _ p n) => //; smt(). qed.

lemma vec_frame32 m0 m p i k j :
  frame32 m0 m (p + 1024 * i) => 0 <= i < k => 0 <= j < k => j <> i =>
  vec_at m p j = vec_at m0 p j.
proof. by move=> hf hi hj hne; apply (coefs_frameN _ _ (p + 1024 * i) 1024) => //; smt(). qed.

(* pointer to polynomial i, as computed by the code: v + (256 i << 2)         *)
lemma lea_poly (v i : W64.t) (k : int) :
  to_uint v + 1024 * k <= 18446744073709551616 => 0 <= to_uint i < k =>
     to_uint (u_mul (W64.of_int 256) i) = 256 * to_uint i
  /\ to_uint (u_lea32 v (u_mul (W64.of_int 256) i)) = to_uint v + 1024 * to_uint i.
proof.
move=> hv hi; have h0 := W64.to_uint_cmp v.
have e: to_uint (u_mul (W64.of_int 256) i) = 256 * to_uint i.
+ by rewrite /u_mul W64.to_uintM_small /=; smt().
split => //.
have es: to_uint (u_mul (W64.of_int 256) i `<<<` 2) = 1024 * to_uint i.
+ by rewrite W64.to_uint_shl //= e pmod_small; smt().
by rewrite /u_lea32 W64.to_uintD_small es //=; smt().
qed.

op cf (m : global_mem_t) (p i : int) : W32.t = loadW32 m (p + 4 * i).

lemma cf_store m r a k i j w :
  sepN r a (1024 * k) => 0 <= i < 256 * k => 0 <= j < 256 * k =>
  cf (storeW32 m (r + 4 * i) w) a j = if a = r /\ j = i then w else cf m a j.
proof.
move=> hs hi hj; rewrite /cf.
case: (a = r /\ j = i) => [[->> ->>] | hne]; first by rewrite store_load32_eq.
by rewrite store_load32_neq //; smt().
qed.

lemma cf_vec m p i j : 0 <= j < 256 => (vec_at m p i).[j] = cf m p (256 * i + j).
proof.
move=> hj; rewrite /vec_at /coefs_at Array256.initiE //= /cf.
by congr; ring.
qed.

(* ------------------------------------------------------------------------- *)
(* Loops that apply one polynomial function to every element in place         *)

op [opaque] vinv (P : W32.t Array256.t -> W32.t Array256.t -> bool) (v k : int)
                 (m0 m : global_mem_t) (n : int) =
     (forall j, 0 <= j < n => P (vec_at m0 v j) (vec_at m v j))
  /\ (forall j, n <= j < k => vec_at m v j = vec_at m0 v j)
  /\ frameN m0 m v (1024 * k).

lemma vinv0 P v k m0 : vinv P v k m0 m0 0.
proof. by rewrite /vinv /frameN; smt(). qed.

lemma vinv_cur P v k m0 m n :
  vinv P v k m0 m n => 0 <= n < k => coefs_at m (v + 1024 * n) = vec_at m0 v n.
proof. by rewrite /vinv => [#] _ h _ hn; rewrite -h //; smt(). qed.

lemma vinvS P v k m0 m m' n :
  vinv P v k m0 m n => 0 <= n < k =>
  P (vec_at m0 v n) (coefs_at m' (v + 1024 * n)) => frame32 m m' (v + 1024 * n) =>
  vinv P v k m0 m' (n + 1).
proof.
rewrite /vinv => [#] h1 h2 hf hn hP hf'; do! split.
+ move=> j hj; case: (j = n) => [->> // | hne].
  by rewrite (vec_frame32 m m' v n k j) // 1:/#; apply h1; smt().
+ by move=> j hj; rewrite (vec_frame32 m m' v n k j) // 1,2:/#; apply h2; smt().
by move=> x hx; rewrite hf' 1:/#; apply hf.
qed.

lemma vinv_end P v k m0 m :
  vinv P v k m0 m k =>
  (forall j, 0 <= j < k => P (vec_at m0 v j) (vec_at m v j)) /\ frameN m0 m v (1024 * k).
proof. by rewrite /vinv => [#] h _ hf; split. qed.

(* ------------------------------------------------------------------------- *)
(* Bytes in memory                                                            *)

(* bytes in memory                                                           *)
op bat (m : global_mem_t) (p i : int) : W8.t = loadW8 m (p + i).

lemma addr8 (s i : W64.t) :
  to_uint s + to_uint i < 18446744073709551616 => u_addr8 s i = to_uint s + to_uint i.
proof. by move=> h; rewrite /u_addr8 W64.to_uintD_small. qed.

lemma addr32g (s i : W64.t) :
  to_uint s + 4 * to_uint i < 18446744073709551616 => u_addr32 s i = to_uint s + 4 * to_uint i.
proof.
move=> h; have h0 := W64.to_uint_cmp s; have h1 := W64.to_uint_cmp i.
have e: to_uint (i `<<<` 2) = 4 * to_uint i by rewrite W64.to_uint_shl //= pmod_small; smt().
by rewrite /u_addr32 W64.to_uintD_small e //; smt(modulusE).
qed.

lemma lea32_at (p : W64.t) (x : int) :
  0 <= x => to_uint p + 4 * x < W64.modulus => to_uint (u_lea32 p (W64.of_int x)) = to_uint p + 4 * x.
proof.
move=> h0 /= h1; have h2 := W64.to_uint_cmp p.
have e: to_uint (W64.of_int x) = x by rewrite to_uint_small //=; smt().
by have := addr32g p (W64.of_int x); rewrite e /u_addr32 /u_lea32 => h3; apply h3.
qed.

lemma bat_store m p i j w :
  bat (storeW8 m (p + i) w) p j = if j = i then w else bat m p j.
proof. by rewrite /bat /loadW8 storeW8E get_setE; smt(). qed.

lemma frameN_store8 m0 m p n i w :
  frameN m0 m p n => 0 <= i < n => frameN m0 (storeW8 m (p + i) w) p n.
proof. by move=> hf hi x hx; rewrite storeW8E get_setE; smt(). qed.

lemma lea_bytes (v i : W64.t) (n k : int) :
  0 < n < 18446744073709551616 =>
  to_uint v + n * k <= 18446744073709551616 => 0 <= to_uint i < k =>
     n * to_uint i + n <= n * k
  /\ to_uint (u_mul (W64.of_int n) i) = n * to_uint i
  /\ to_uint (u_lea8 v (u_mul (W64.of_int n) i)) = to_uint v + n * to_uint i.
proof.
move=> hn hv hi; have h0 := W64.to_uint_cmp v.
have h1: n * to_uint i + n <= n * k by have := ler_wpmul2l n _ (to_uint i + 1) k _; smt().
have h2: 0 <= n * to_uint i by smt().
have e: to_uint (u_mul (W64.of_int n) i) = n * to_uint i by rewrite mulc //; smt().
by do! split => //; rewrite /u_lea8 W64.to_uintD_small e //=; smt().
qed.

lemma idx8 (i j : W64.t) :
  to_uint i < 32 => to_uint j < 8 =>
  to_uint (u_add (u_mul (W64.of_int 8) i) j) = 8 * to_uint i + to_uint j.
proof.
move=> hi hj; have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp j.
by rewrite uaddv mulc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Stack frames, regions filled with zero bytes                               *)

op fr2 (m0 m : global_mem_t) (p n q l : int) =
  forall x, !(p <= x < p + n) => !(q <= x < q + l) => m.[x] = m0.[x].

lemma lea80 (p : W64.t) : u_lea8 p W64.zero = p.
proof. by rewrite /u_lea8. qed.

lemma iteri_store (f : int -> W8.t) (m : global_mem_t) (p n x : int) :
  0 <= n =>
  (iteri n (fun i m => storeW8 m (p + i) (f i)) m).[x]
  = if p <= x < p + n then f (x - p) else m.[x].
proof.
elim: n => [| n hn ih]; first by rewrite iteri0 //= /#.
rewrite iteriS //= storeW8E get_setE; case: (x = p + n) => [-> | hx]; first by smt().
by rewrite ih; smt().
qed.

lemma frame_at (s0 : W64.t) (F o : int) :
  F <= to_uint s0 => 0 <= o < F =>
     to_uint (u_frame (u_sub s0 (W64.of_int F)) o) = to_uint s0 - F + o
  /\ to_uint (u_lea8 (u_frame (u_sub s0 (W64.of_int F)) o) W64.zero) = to_uint s0 - F + o.
proof.
move=> hs ho; have h0 := W64.to_uint_cmp s0.
have e2: to_uint (u_frame (u_sub s0 (W64.of_int F)) o) = to_uint s0 - F + o.
+ rewrite /u_frame W64.to_uintD_small subc 1,3:/# to_uint_small //; smt(modulusE).
by rewrite lea80 e2.
qed.

lemma zero_get m p n x :
  0 <= n => (u_zero m p n).[x] = if p <= x < p + n then W8.zero else m.[x].
proof. by move=> hn; rewrite /u_zero (iteri_store (fun _ => W8.zero)). qed.

lemma frame_o (s0 : W64.t) (F o : int) :
  F <= to_uint s0 => 0 <= o < F => to_uint (u_frame (u_sub s0 (W64.of_int F)) o) = to_uint s0 - F + o.
proof. by move=> h1 h2; have [-> _] := frame_at s0 F o h1 h2. qed.

lemma memcpy_get m d s n x :
  0 <= n => disjN d n s n =>
  (u_memcpy m d s n).[x] = if d <= x < d + n then m.[s + (x - d)] else m.[x].
proof.
move=> hn hd; rewrite /u_memcpy.
have h: forall k, 0 <= k => k <= n => forall x,
          (iteri k (fun i m => storeW8 m (d + i) (loadW8 m (s + i))) m).[x]
          = if d <= x < d + k then m.[s + (x - d)] else m.[x].
+ elim => [_ y | k hk ih hkn y]; first by rewrite iteri0 //= /#.
  rewrite iteriS //= storeW8E get_setE /loadW8 !ih 1,2:/#.
  by case: (y = d + k) => [-> | hy]; smt().
by apply h.
qed.

lemma memset_get m p v n x :
  0 <= n => (u_memset m p v n).[x] = if p <= x < p + n then v else m.[x].
proof. by move=> hn; rewrite /u_memset (iteri_store (fun _ => v)). qed.

lemma lea8_at (p : W64.t) (x : int) :
  0 <= x => to_uint p + x < W64.modulus => to_uint (u_lea8 p (W64.of_int x)) = to_uint p + x.
proof.
move=> h0 /= h1; have h2 := W64.to_uint_cmp p.
have e: to_uint (W64.of_int x) = x by rewrite to_uint_small //=; smt().
by rewrite /u_lea8 W64.to_uintD_small e //=.
qed.

(* the address of a local at offset o of a frame of n bytes                   *)
lemma loc8 (s0 : W64.t) (n o : int) :
  n <= to_uint s0 => 0 <= o < n =>
  to_uint (u_lea8 (u_frame (u_sub s0 (W64.of_int n)) o) W64.zero) = to_uint s0 - n + o.
proof. by move=> h1 h2; rewrite lea80 frame_o. qed.

lemma loc8x (s0 : W64.t) (n o x : int) :
  n <= to_uint s0 => 0 <= o < n => 0 <= x => o + x < n =>
  to_uint (u_lea8 (u_frame (u_sub s0 (W64.of_int n)) o) (W64.of_int x)) = to_uint s0 - n + o + x.
proof.
move=> h1 h2 h3 h4; have /= h5 := W64.to_uint_cmp s0.
by have e := frame_o s0 n o h1 h2; rewrite lea8_at ?e //=; smt().
qed.

(* writes inside [p, p+n)                                                     *)
lemma fr_refl m p n : frameN m m p n.
proof. by []. qed.

lemma fr_zero m0 m p n q l :
  0 <= l => p <= q => q + l <= p + n => frameN m0 m p n => frameN m0 (u_zero m q l) p n.
proof. by move=> h0 h1 h2 h x hx; rewrite zero_get // ifF 1:/# h. qed.

lemma fr_memset m0 m p n q v l :
  0 <= l => p <= q => q + l <= p + n => frameN m0 m p n => frameN m0 (u_memset m q v l) p n.
proof. by move=> h0 h1 h2 h x hx; rewrite memset_get // ifF 1:/# h. qed.

lemma fr_memcpy m0 m p n q s l :
  0 <= l => p <= q => q + l <= p + n => disjN q l s l => frameN m0 m p n => frameN m0 (u_memcpy m q s l) p n.
proof. by move=> h0 h1 h2 hd h x hx; rewrite memcpy_get // ifF 1:/# h. qed.

lemma fr_store8 m0 m p n q v :
  p <= q < p + n => frameN m0 m p n => frameN m0 (storeW8 m q v) p n.
proof. by move=> h1 h x hx; rewrite storeW8E get_setE ifF 1:/# h. qed.

(* ------------------------------------------------------------------------- *)
(* Bit streams and the accumulator of the packing loops                       *)

op ibit (x i : int) : bool = (x %/ 2 ^ i) %% 2 <> 0.

(* bit j of the byte sequence f                                              *)
op bbit (f : int -> W8.t) (j : int) : bool = (f (j %/ 8)).[j %% 8].

op acb (s : int -> bool) (acc : W64.t) (p n : int) =
  forall b, acc.[b] = (0 <= b < n /\ s (p + b)).

lemma acb0 s p : acb s W64.zero p 0.
proof. by move=> b; rewrite W64.zerowE /#. qed.

lemma of_int_bit (x m b : int) :
  0 <= m <= 64 => 0 <= x < 2 ^ m => 0 <= b < 64 =>
  (W64.of_int x).[b] = (b < m /\ ibit x b).
proof.
move=> hm hx hb; rewrite W64.of_intwE hb /= /W64.int_bit /ibit.
have hle: 2 ^ m <= 2 ^ 64 by apply ler_weexpn2l; smt().
rewrite (pmod_small x) /=; first by move: hle => /= /#.
case: (b < m) => hbm //=; rewrite (divz_small x) //.
by have := ler_weexpn2l 2 _ m b _; smt().
qed.

lemma acb_or s acc (J : W64.t) p n m x :
  acb s acc p n => 0 <= n => 0 <= m => n + m <= 64 => n < 64 => to_uint J = n =>
  0 <= x < 2 ^ m => (forall b, 0 <= b < m => ibit x b = s (p + n + b)) =>
  acb s (u_or acc (u_shl (W64.of_int x) J)) p (n + m).
proof.
move=> h hn hm hnm hn64 hJ hx hs b.
rewrite /u_or /u_shl hJ pmod_small 1:/# W64.orwE W64.shlwE h.
case: (0 <= b < 64) => hb; last by smt().
case: (b < n) => hbn; first by rewrite (W64.get_out _ (b - n)) /#.
rewrite (of_int_bit x m) 1..3:/#.
case: (b - n < m) => hbm; last by smt().
have e: p + n + (b - n) = p + b by ring.
by rewrite hs 1:/# e; smt().
qed.

lemma acb_shr s acc (J : W64.t) p n m :
  acb s acc p n => 0 <= m < 64 => n <= 64 => to_uint J = m =>
  acb s (u_shr acc J) (p + m) (n - m).
proof.
move=> h hm hn hJ b; rewrite /u_shr hJ pmod_small 1:/# W64.shrwE h.
have ->: p + (b + m) = p + m + b by ring.
by smt().
qed.

lemma acb_byte s acc p n :
  acb s acc p n => 8 <= n =>
  u_trunc8 (u_and acc (W64.of_int 255)) = W8.init (fun b => s (p + b)).
proof.
move=> h hn.
have ->: u_trunc8 (u_and acc (W64.of_int 255)) = u_trunc8 acc.
+ have /= -> := and_of (to_uint acc) 8 _ _ => //; first by have /= := W64.to_uint_cmp acc.
  by rewrite trunc8_of W8.of_int_mod.
apply W8.wordP => b hb; rewrite trunc8_bit // W8.initiE //= h.
by smt().
qed.

lemma acb_val s acc p n d :
  acb s acc p n => 0 <= d <= n =>
  to_uint acc %% 2 ^ d = bs2int (mkseq (fun j => s (p + j)) d).
proof.
move=> h hd; have := W64.bits_divmod acc 0 d _ _ => //; first by smt().
rewrite /= => <-; congr; rewrite W64.bitsE; apply eq_in_mkseq => j hj /=.
by rewrite h /#.
qed.

(* one byte of f appended to the accumulator                                  *)
lemma bb_push f acc (J : W64.t) p n l :
  acb (bbit f) acc p n => 0 <= n <= 56 => p + n = 8 * l => to_uint J = n =>
  acb (bbit f) (u_or acc (u_shl (u_zext8 (f l)) J)) p (n + 8).
proof.
move=> h hn hp hJ; have [-> hb] := zext8_of (f l).
apply acb_or => //; 1..3: smt().
move=> b hb'; rewrite hp /bbit.
have ->: (8 * l + b) %/ 8 = l by smt().
have ->: (8 * l + b) %% 8 = b by smt().
by rewrite W8.get_to_uint /ibit hb'.
qed.

(* ------------------------------------------------------------------------- *)
(* h | (x ^ y) = 0 for a comparison byte by byte                              *)

lemma zext8_bit (w : W8.t) k : (u_zext8 w).[k] = w.[k].
proof.
case: (0 <= k < 64) => hk; last by rewrite W64.get_out // W8.get_out /#.
have [-> h] := zext8_of w; rewrite W64.of_intwE hk /= /W64.int_bit (pmod_small _ 18446744073709551616) 1:/#.
case: (k < 8) => hk8; first by rewrite W8.get_to_uint /#.
rewrite W8.get_out 1:/# divz_small //.
by have := ler_weexpn2l 2 _ 8 k _; smt().
qed.

lemma zext8_0 (w : W8.t) : (u_zext8 w = W64.zero) <=> (w = W8.zero).
proof.
split => [h | ->]; last by rewrite /u_zext8.
by apply W8.wordP => i hi; rewrite -zext8_bit h W64.zerowE W8.zerowE.
qed.

lemma zext8_lt (w : W8.t) : to_uint (u_zext8 w) < 256.
proof. by have [-> h] := zext8_of w; rewrite to_uint_small //= /#. qed.

lemma zext8_inv (h : W64.t) : to_uint h < 256 => h = u_zext8 (u_trunc8 h).
proof.
move=> hh; have h0 := W64.to_uint_cmp h; rewrite /u_zext8 /u_trunc8 W8.of_uintK /= pmod_small 1:/#.
by rewrite W64.to_uintK.
qed.

lemma or8_0 (a x y : W8.t) : (a `|` (x `^` y) = W8.zero) <=> (a = W8.zero /\ x = y).
proof.
split => [h | [-> ->]]; last by rewrite W8.xorwK W8.orw0.
have hb: forall k, !a.[k] /\ x.[k] = y.[k].
+ by move=> k; have := W8.zerowE k; rewrite -h W8.orwE W8.xorwE /#.
by split; apply W8.wordP => k hk; have := hb k; rewrite ?W8.zerowE /#.
qed.

lemma diff_step (h : W64.t) (x y : W8.t) :
  to_uint h < 256 =>
     to_uint (u_or h (u_xor (u_zext8 x) (u_zext8 y))) < 256
  /\ (u_or h (u_xor (u_zext8 x) (u_zext8 y)) = W64.zero <=> (h = W64.zero /\ x = y)).
proof.
move=> hh; have e: u_or h (u_xor (u_zext8 x) (u_zext8 y)) = u_zext8 (u_trunc8 h `|` (x `^` y)).
+ rewrite {1}(zext8_inv _ hh); apply W64.wordP => k hk.
  by rewrite /u_or /u_xor W64.orwE W64.xorwE !zext8_bit W8.orwE W8.xorwE.
by rewrite e zext8_lt zext8_0 or8_0 /= -zext8_0 -(zext8_inv _ hh).
qed.

(* ------------------------------------------------------------------------- *)
(* 64-bit words in memory                                                     *)

lemma get_sto64 (m : global_mem_t) (p : int) (w : W64.t) (x : int) :
  (storeW64 m p w).[x] = if p <= x < p + 8 then w \bits8 (x - p) else m.[x].
proof. by rewrite storeW64E /= get_storesE /= /#. qed.

lemma loadW64_ext (m m' : global_mem_t) (p : int) :
  (forall x, p <= x < p + 8 => m.[x] = m'.[x]) => loadW64 m p = loadW64 m' p.
proof. by move=> h; rewrite /loadW64; congr; apply W8u8.Pack.init_ext => i hi /=; apply h => /#. qed.

(* the n bytes of the memory at p                                             *)
abbrev mbytes (m : global_mem_t) (p n : int) = mkseq (bat m p) n.
