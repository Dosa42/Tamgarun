(*
UAGL ─ UAGL_Lib.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ UAGL_Lib.ec ◇
║  kapsam ─ 34730 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8420d137762cf11d687ec3de7dda912bdce07224ebf23d591a3780df9cd727ebf217631e5b1d8785d3fa05b343a60df6c289f22c0d2222d6fe90fbc631bb9506
║
║  070bfd64dd0f4494e174c40de952d3fab8a8249fc79a9ce0551ec90f11be79909297ff962467856f5247259081dc7164e8634b23d09a9621bbd2972b0c47d49c
║  9a2986a85232661a2759b7d053583f54ce91f1fe3b88cacdb045bdd5773f1242888b2ed0adf2f8b75e35f553795105dff14b8a2c23c60f3f7b5ef9453738f94b
║  47cbba85973ada9d3473859542287fcf72f110901dd0ec424c89fbd4d2ed678ce7a60e073e09ca9b234b6d45e282a6f821a5f3771c390b72171147fd02a5aae5
║  77a1e6962f75228817916ff71bfe036bac371091853aa2ea5019119af2d81d873729b562c3f602f2ffac5c2a269710cd8f6bda8d20faed960299897fafe72bd0
║  cfca79b5809d1007c8f351a97c683eb2e331ff36f2e7ae4c90f108116d9c78be47eff0d4b7c7e57c71817ef485bf22294e6700c774bbc40a9fb2e17e80eb5c74
║  f1185691b5c13d2a1d254b363982404ed118dab83cfcce77a9c7e70927c4568ca9c30b7a75de09fa3e1bfd6b169170f248815294b2cb97f857ea787a9f3ef768
║  7348440d676185f7b920503eb46e9b6d500a10197f5d375f57a4310c7bcc439058423a508d5dd9c6ed1210ec1db30e9f65b8e1ddc72679d8f2dfed9a037a226c
║  7f17e75a4badb232a6613c28bb9e934f5ff94216c6f029de6a5a567076c2c3e638300527722722fd81bddc3812367233a23934b708dd108177a8a91bc15016f0
║  780317d573579af309accd4b577f8ceb8ff81b2d680c617d57ac650ec6a2a8be3cb110125249b13570c2453e21c930885c98271a44ea9a5f19ba7b1733f3acdd
║  4d75501d37059bdd6fcb50a267127e068811dafcf04468b7c40b068bfdce869d2ea75bb58407f0a038e93625331c9ee3041dd635510760015829b7cb080eea41
║  b47b290a66b1d12ae2448608857ba91a303836acfd7da2d254ac2283802b7cd21e423cb60c17570a79f83074baac0b9e6bcdc27bd2998efb0269f14ad4d89157
║  856f99ccddb8d4ad81aba86b0df8e60ac8f9716fc0d2826b130ed81d1ac2033f67bf86af8249b7bdbb9ea1b9587fb2d730403cc6c1e230b5b031a8a905733009
║  25c33beb9b163f91208d0d1fe21b2cd9acb6a3c3ca98cb76d28f75358d7c6dc8a974659d209d4ae154f5eede0814a5031980401d023267553ed098fd85d050af
║  aef85afe548ed016e5e9356b74335359303c6d173e81d53990c4bb4123856129a52e55f25f5df05dc8846c9e6a501ce42b032b4946604245f3f67066fd64e47d
║  b1a386b63175df43cfc7982a36f5faa0a9676352df504948124b5638a3cb7941a7b454b975ae15fda2c9ea17e4ae1d14d44dcf648f37ee7ece3101d47110dc0f
║  4c59ccb035b55329d7d0cea78ab6c8cf07bbc484fdf1fef41e0f43aa61a8a6f4dd2969f5a98ad1cb73179013627fc302f8b23da66adf2d9fa5c534e2cbe25016
║  59cf92d8eff79b154efb160eb98cd7700bbb293524ac8c6409d0ca1807ae1da3b2a119f1d842a55e6aadf19527ea892efd1eafbab2380a97d12213c33c39636c
║  4f080c2581e9b0b9d923ac4e35be1f69663b5da7a8d804155945eefed86f994917bf9e56379695a58e824488ce227b99ef121f1f164e65313de9b86fd216dc58
║  c201eee910dbeaf4560b5f9924513a5146b174a49516536efa9298e0a2d242870c7612ba90e725ee86fc7d5dd97729e90c8e0c76fdacaeface135d4421002558
║  d4d29bdea60fdcf10074ba9cf112387a8ec7eb618b494aa910ff55bfa89e2466be893e482b8df696e8b835fb2aeb1a659c66b5efa3a530aa84ba1a88677633a5
║  c107344b20b63c01d83c4d69368b829d15780d297a490e83dc632e633052cff92dd81884a245dd6d600184bf7638ea8cbe7a6f5f71160fb79b19a42d39e4bd5b
║  302e88b05a546c32c13e29a3c0b81dc53003b6f7e2010ccc23eaacafbc214783eb276821906b1c4dfc4926df9877a42d9de896804c8ea45457c051b07d36a242
║  2d97f3afa128ce357c6af3d190e9e304f64ed47e858e29e333c3c309f196dc5e85e48b1481e22795f10bf89294adaac59374d26ecd789b0fba6fa24f6c6bdf0e
║  918379749a45494c7644f44f83cba5a118b1b0952e026013f6c66a4f20a8a11f0a8ed63ab29a76fb1a23a2bd89d5d7ccb9573752d4e7558ef026096aaed83787
║  60aeb19b73d5951921312691482d35942050fa1d6430ad0df441ec8e1ae8c839de26544bc3e1f0cb86258a8e777a4864791159a5bda18e478a306f2a85efa1b3
║  811c86fe8f43f88fcf4c89c6ff1a0d41cf1d71c8e1b2e743b4e2f7fc59dc028c2cadfd1507faaa7d0d631e9fe446446664ccfcbac66c5e11531ee6d354be00b6
║  6e46a4c1fc34f4f9b2f23f218a98c33f97aa671d461492d923338f699ca8e835654ecd311de9f91fa6d3ac3daec2d22d4cc78331a4785aea4327024650aa9212
║  fb6e5a114e5609f8828e09e6be80f8fd4a658ad18023b6e64fa09e8282776d778e2ed0646e66c0f4883842f003a7ad948d53400de283c6c5140cefcec8098755
║  25017f4752d96f86a337088d95c6b2ba09ecd6fd90410c6c761ceef131e87e561de99baf2a9d0f9f77c478ab65f23f70a3f978beaef931e673875d3efe7683af
║  b5c003f65ebb50ef3a65afc6e14638931cc27ae71259b867c22adfa24e23cb5c9bc201c8df6e4adcedc56b5d4383b7c6909f84f0c24d9a2c75ba1d1da4fe56b6
║  77391c6451487bae896a601236213f22a2ef1ad146f8a9ebee17b9a23e6db79f7662d955522f5133621c6819bbf1abf9ec898db2eb0ef43f5d69c8a8c6d7690d
║  f3cb1ce95fec1945f64bdae6d07abaeb1b40aab629521e0028d9eb9c129c038c34b1a07e95919d59fa8efc44602fa3eaa862a6ccc41be1dedcfde97e2e672ed0
║  0282d2726e9473dbbf728cb919ecc9258e81906801d67ac479aceb415331dda5c5fc85439ff14877205e486b844c56c117d0f4b1fc24b62281997a622293684a
║  d64af1d4dd3cb03f988ecf5a8859403763c5ba9b09c27556c0da6ab8f3934e792e447f66a121c97c3496abd18e6019f86e377773c2c7495955aea94f68005020
║  62da55d71b92a6a7815b4d611fa1982e8d2aed85dc05449c58a05d7f764853ddf3e59bbbbe9e47e26ef87281599c923b31bea8e978235d53adef09ac005335bb
║  14ca3e5bb01624a7c9e8a822ca8063e5116e95259323e6f5f16707d43fe439ce5305319364f70cfb8a6ce7cf8a9fc7c8ca1dc03df95f7bfdbd6dff101a463561
║  44d493340464e9f883862d73b9f0ce46c1ddc9bc2154a040637a951529f72ee0c363995c439624508652cc546d3063a080093c985d2c4c84b57f3749bedd7a21
║  b8f5a9a64d1dcf21529b7daa29d75ccd367b7a6ee1a202e08110df9097459f415c7b00a76448f8f2217409466a2b85bd1e7efcab3e1255f8edb5932f6a20dbf4
║  96de7442f62fe135cd01526515dad74a540e599f44816491a031abaa9c144a9a3a31c159a82ee2759557e34aa5d23f13f5414a36e37eddae3840a965d3c7bed4
║  d65051658024f1404ecd5599ccb4769d8978ba2c3e110cb868acf95e46896b32e2596aa3a12225fb04611ead20908b4b7c512db9cf4c39a2624e858c9bd04629
║  f7ab2cd71f68ccc63d5fb39408f95340df0ae88c2385fea8f7f315a512f7fe4b5e528d736855dd5a79b5567a725b6b74da75ff7d0170a36d84aa549664d9dd5d
║  11775be83ce64f62ca571cdc19e4fa6366389c1d959e00d614bcb4c8ba87377b098ba464d7bbf4a1c32e9db76b0bfe59aeaa62c10348795d074afe8373181702
║  352a9ed98fdaaa4ab218627fe727b6ae75fe1704f5aabd2c0f0c5f4141e86c84ac65820f2d298db7ec08ddeca993d2264ae881c4a3ff4fc2845b947aecddc6ba
║  9a2de22f67af76de7fb55bc3af23d7430c1272fb1fc797fbb756a2a5b9d507d9ee532de8442931f6943eeb62770135651231588712461c06f50536c85a9f38bd
║  3dc4fb95dd4f777ebb95f79588a722d00e4b7768f6f823c2ef22c4525eb140221b2c7b3672f101fc965bcfe86ecac8b07e023e1d5d9433d085c6a209ababb202
║  d1fccceb0737bc45df61def898bc4ef373d854c5548c28a9646f8921f6669433ac24ae9298c0f73ff5a9cdcb92c55e8784d8c1d46ee70a622081009d53557ee4
║  bbfb51b1d06828a3ca25187b4113409879b884b6bcc815ea0982471308869ea4144883caf572b4731491de206e32928047e5fa9c16f50381c6a69554ea21a138
║  63850df87af99e0eb8a08c8b581b94c85d0c6067ec547358298e301a4faea82366cfcc2180fedb2e3288cafe2a8eaf0a4dbd3a31a7bea02e560cb4fe4ad3fab7
║  b7d45d9f245feac8d3cb72c516998060267575679bfa9ca97c04a70c388814d82fb837eaecc0b915d2713d70d42cba2dcfa8cbabe4c9c82b04446da58cd3861f
║  736dd036a36680885d988317296f0609b344412d4adf40ded6e9246ab98c55fbbbb8d70d7466a766eed815760ab38f82d6688a3b8081092744cd6e3691ddb7bf
║  df4f7a93a9d3894562b748c8b4a1cbff6bc80f489426fd92c06a77534e9a688688bd87ee43e2442a6c00adb1f020c7a9df8ae0fdf4db1f75f65fc028fd3bd999
║  df34b4464ec1efebce83f7ff4552c94740a8a9085aa56c0af495481aca9fa5a5b759deb4d1ad9798cea77fee163502b473051867ff55c151430b9f3ecdd82b73
║  a00211c2aa5c58f7641f76c3c111d12bcef75d448092bb54ec29018a2938ec88f78d9ed44eaed4a23e61e4985853e273ae1129b1ed20cb0973a6c154b4c0ac9e
║  d681a9b7490dcd4c21d5769dd3f1f0ccce85b27af08489c8b0e6e75cc6f6a8eae297c661fa294f1794b77f8762fc3e2feed1f6f6e28ddc0a4fd9de9025f35eaa
║  beebb8109a797701593f95543dbfc84ef766092b3ee9b8a3f9a048988717001ee826555e78df2ffaf47c3839af03c5cb8faa3f136b2989bd5dc97feb795d4fa7
║  c93dc001162ee3cd331d65b159da3a6b0ff76464edc20d1d6d01052257ee10a075ca4bb0b01968ace3c042ddb80b5b53795986189024878ae5cb88eeea967eb6
║  5b60f0ee1a1b1f5a640930a34907eb94f61ce1d3135fd53297eb83d89c8877132285acfd798f7a86767cf23fc2f1f680a196d81316e5852df1ebe07d076b6df2
║  36d1d82d705572f5ca08e91de1ebe416796a0e541d43389e739b342e87c9275a281761d641d0192beaf51f91f21f17890156975d4149892a96c751ca03bbd6b9
║  6b9100f1211f1da7bf82b9f059eb4837daa1c3cb617d84a3e9dbae6e3189d0dc7e7fee5b0241ee5c648d4bc72268c6020ad6fe6f7f96723eba972140393a6256
║  000bf7a776950f3056cf1ce5dcf578e7dedb789ac0874cf8bddae4ed9f3a0e5ecbbfe8e9cd57013653f67d11528bbe5c654d84677277bace2168604e6d1cc0b5
║  18d1f4c36da1f6060b8f13ee510b2ae57dd419c85ebfb820511b0d2d792176a3fa85c8865528f167a30d0415d6c2aee6cf73fb6e568ac91547b9d72ff9dc63ca
║  855c48786627ffa42410e3f3611dd54f914cac14687405df94425fa1f7aaa041ba771fa8833c5fbee6696b390c3d6e16c057354f73f5795896aa7c16991eb14f
║  20f7b28316b79e08e4206cda5afbc7d84a19df8d30fdc80ad8327bd151dfc1a10c17cdc9b7de369a575ea2fb06b32468be58c03c4601032bc35dfc2295482976
║  c55e5485e1feca8961d4602a39ae980574f904a690d888aa5597160773415bef81f3153c3544570af3e74836cd28830f45dc52d43144a370a90388e7726196c9
║  4a2d5ceb7a2131c5fbde28896df5da0f68518b71927edf9af52c5f42e86e87321f7dd01442b88dd2102965f1035a60523a7f566de3ea4de23643591102f6a2f4
║  194261544ddca35c6f5030d21c78634b81d93bf321e631b3dceab49323c7868db777671e8db48279108874a9d9748c427dead1a6c39ea8ac7fc6db68eba5bc59
║  dd985816e8688787600ac72d47cb403a62727eae7e2e9909dda7e8381d5276e52b06ba8b5644a8f896e431d4d1405db05fa1b8ed67c851e1e1cbd15670df6665
║  1b05930714023ba541c3e8c99dfd15d5bbc57131c6dbe62572f346e93572edd47c64aad2ad89a06cd8fdd552a8455eb920b1e137b5e23833f81fd3a961ab29cf
║  4b30230e391beb9feefd975c727fad883bca28bcbe50dace3a819bae5ee57e10c7423289d4cc5cbf613d8294f9793ace9719f9d99684059a1f61c67c1534ebbb
║  d54efc9dc5acc64e8f972e28d8328a556448e53714ee629edd3fc13a0240f732c893ca4a09fb9b2dea65a8bf2f54beedb051471adb094abaa82d9ead6a8bc7bb
║  4b3264d6e9db3693d74c00033c3b216e12b7e5b34c3820d924f0b7ba0ed209a5249cab80a88a52172e3cb2865c76b45724d93493b3073ff16bf4d504bdb23a69
║  04527d9de5eef9204f5a646bde485b678fdee54b95a7fe373a9fa1c10b7083f0f91d2b414a4c545b6b8ab3cee1ff6380a8b4ceef000000000000000000000000
║  0000000000000000000000070d13171c212e34
╚═══ 1 ═══╝
*)
