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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fe18456abf5951547349469400c064a9f4c2bb584345368ed00191f021de3efc0cb041441085aa5f9d98ad2876c83831ea2b178653bb4c8bad422732c3e2ed09
║
║  d202faa109c11c155f714f73d16ee04fbf0be7208d8daede1b206ae24101a9559f5a799c72c56a4d5d0dc878f5afb3954c26da6ea0ac4eeb2e43efbc5232d0ea
║  64c0519fbd5eb00a8d44ef551a14beab49f8e8b95b7504590597e67ab68117c9918a84c1bc3ea5a74f5183fcc68cba4940ce55c8a8017afd03477e4be6222a70
║  b9688521c21d6dd75c32303ba328a419153338c649fbea18d716f11348913dfdd936e1d1a80106d372f0d3ed17c2a7f32cd1c771abc40827618d5ef70e0a185d
║  a9879d0e4edea0143f1e142b7999c425b8fbed90cc8eb50b6ac3ee80c278c5c6daa0a885cd2ca944f70a66774c20b6732084f29c86028d18c48484132c79e6ba
║  9007b049097bbd81c0715f43e780298ca2543f56e26ae4542198442fe286456e913006c37487041381fdd485a0cfa4f78a5a6702ac2ac8d11914aa1b09dd840a
║  06676c1336b55197b4dd1088dfc41d22971023d7e4f8bedc042dafde4b6325638ab5f44424c523ef3cafbdb8aba9eea2d1f5d33249890fd18fff4c1bfcbb0911
║  85467f6d5edd34ea7a7cdba3b5d2eeecfc3bd736f393072ea5eacda8990372977a5cedece7f54fc2cd19da8e4fe02baa0b6e17598ad04764e9110dcf35d996d9
║  c56016315cb321d6291d02811a4faddf98c6e4a757ba6679cd13dea184cb2873ba3500f1a47a7c4b950ca3fe756e753820d17f64a44d8ecea6636e7b94ebabd8
║  de260742fc813e313885426412645305908dd778a3f1d00980b934f40d41ab429f790e176f937aa3609d5fcfbbfbfa5ee01cb91a7c3dc1387e291cf5d533661d
║  9849b8d1bdf98483a99be9b41dec78413a7839eed073963f418fb366da2fd71352be1ee6a68c962ff77a24570d0744e6190523cd5b11b7a3657f41c611ddc9fe
║  8626bd8b5ae363bf61e26fa2a73d668fbe8e59182b767b92421f1d41d4366c3b556f686846ae48ac1f2ef49721a504305f558bf776abb422777d6e255d94ce9e
║  a715765c9392b46831a95b615d47f6f884d30257b2fe34cb41002001dcd7e7eb036fed4b7ce5ace2e0a620acaa9ea55d921482640d6ad5ad4ed5abe45457c58a
║  bc75600e79c1b28c3d98fdea01730a3a7ad25fba303221034e82352c45f67af84a937007dab151167c2aafde2689c5010f4cd716c687b9b84d013f3b1705539a
║  1ec25a96a69137c6c6789a4e1d41e66418405d88c8540c90efd9ac6d802ff27a85f5cb4517760d4236dd1c4c99e79f18c13b035f5479374a8bc3284b9fc45b26
║  19a4ca6fd2a1142c3f179dcfc6abb8291d2b56368579233aea604ad99b8e9d26dfb575bed6650cb78d52782d5641f4f795e865b19de64119215c5ef722e7ce56
║  8b3193f44bca26f3fef2d589fdbff0790874f6559ec8e3fdb5081c223c18cfdfac1680308c3908a52071815146146345f3268cbed40bf5289c3d61fb2e47e8eb
║  bc7bc9a3b4a85455ddc6aca18e6d1c2609f1539b9295564895648fdd3f4b4743b38157faad8fa50ec917f9d8f2ed9b7930b83a1c4355ec853d8bf5eec3cf372e
║  919d0715f2904031b8592f83df7335472cb74f8363540b877d580fbd8b6bf20e8f6bd368e856e93b43a6c04ea0604245d5b0081bab6b367e0cc118f80d52a576
║  b471fb7cd2b60d0de5b0029794b7020e2cbf18de7ef76611740662bf6cef0f11b0eda6a2cda6659918e7281518936431331cbbdf7b1f7d6526b4d56e1306e1dc
║  46740fbab5c1fb6e1872edd230044477565dbfb04826c924f21094bf16d7a00d7769adfd2093a4b67728c7151951bea1e574aa20476e443d946c88e035da6a93
║  e5e7f111f0e3e245072f9c0b81f74312e8ea207d541a47d0f696661efd6bc4d3dd8dc04b9d9c50d67f83ceb369e391820ef01e203a53e5f9552f645cb7fa5ff3
║  cd6cf6815abd14dffe8a4f797ff3087383f62c8394237b3f1b43fdb251e5777a0159ab87d5940fefa1a5443dfc4594436ec75b73625dc6fee881c50f8a21da60
║  b3143230e9ac1cf21390e023472e198ba2d921f550bdcf025d0767cdf1b219582b8f170ecaa28d9f8ebc4f2b73bbf02cfe2fabc31a600d792f4a4128605b0f5a
║  d666774332a82dbd8505b8cba546239825d1c0ee2df657d1cfa46deba294ab1961a11ae052f68b2738ebce5494bacf78acb39c41114cc6f2ff3e88a94af50490
║  02d4dcbf1f8e1418b9b3f59021f4a168884ef611ae480f7eaa95dfa2c4eb7eac2056e0612d03fbae876520bcb48ca80bd5e97d873747eaaea69c26b0c8451b64
║  cd911434b82faced554bcb25d767d8154f669f2cef5b7fdfbbc7b3eeaf073444f69149713730822ba0156f54b79a1e717a8864ef069b5197a5ff12d41715c511
║  94982eddc8229bdcb38321e36ddb5aeeef6ba61b884b235c9d914c20093029956aad7a6c7a61be1eea65bc20bc81aca4d725a71eafaeb18939310f2407005229
║  59efc284fbb3df9c57ba9bdb87444834d02f8cb7e81f1fe37dbca1aba21452fec4be7f93005f7bc5a0309a027a134a7dca6f1a6106f505f4a70aaee4f562716d
║  baab3b6e72d675b1f7619cac3a38588737199a9380486713c02f8cb1529d5b569055be84fb1469a0b3886cb8fb416b36466bcf102d8e4e330af478aa58cea8a4
║  d13ea7e773c52c594452592f995404ac864ad130e4ee68f67836ee165c06aeee0a2f2c207c54fb459a3245b1123f9a6e4da078f8e8a2e44bb7b335ab88f1e7fd
║  65c8b857499681853049d3c2f634656a9bbffb71fb30b76620eccbcbcd3cc097f5eac48926348d044aa30f8dd4816474a2175f95a3f0f464b7d0c60e92b3a081
║  7f063da8156f553b6d2d3614dbe67abe42b4f98b4eda89afcde2f2d310db7f319438e19464bfe8d2ca13d0d0bd6c53c6ccf6558ea2ff7e2be914b6da7b03c629
║  73680e5e5ae633f4b5329d729edae9ab621deca0d657a496d5e50ccca3198c79432958f40a53f985227a83b389598594a644a14f8ca4b409faf33f6fb50b4e10
║  3b233fc01c055f9391ef99458c73e1c15886200ec587846c76dda6c89f7abac42315df81c1947f7f8795db2c7806822a157e30ee3d97a74896acf185a7fe3450
║  26aef694ae1d5c0776ccc62cc693d31c881056321117da542609f0bc43e8f31a6f81dc9b151a674f05847345302a539622144038b69e56760ccaf5881e51b363
║  e43bcb95c24f590529894f49884cc6b635166f80a42d7ad34d10527871b07913ed7c95b5d5c92e9aebe7b11330767e992c31d700e880b54e49e00cd22480feb5
║  dae10f028c9dc0c4da344ad3fe990d2c4103939cacd2550013d8cca0e9001b3796fba7a23b8f4c5d2584ae3b33e32b979a46b6845e2b6657192ca1cc215074d7
║  d53cad329be8da3970836bc43132074bb81d374664bac03136a8c6b826b42587b4c98403fc64df100fac047270fe89f9ac7b716cdfc99cdfd21e37cb9f1e1466
║  dd2b712bf2d2f2c209b30ce9f0f45bfd7ce18d013696361f4ae52977c333107f727dc77291b341140d087731a968fe482150ad8175d6fd99ed7caa62bc4731fb
║  b4a48d81031a3cad929dfcb09b4befc3552347abb9eaa64c101beb09706eac10babeeeacc321a2206b172fb9e25e7be477c30925324fda5d8f410e33861991ad
║  f1ba48d01168a640bfebd40f1dea6c356dc7c81bc645cc360c592abc2282f7e449aa95a5d84b15a0121c09069ea420baa8042ae9adca74b363c2cfaf6646e92d
║  7edeedb1ef923ba328dc234a89cb9ec79675af6676a4411ed04b7192a47131f9bc7b1f54b342c246f3ee4c7873acc512e87ce26426a8e1e021c21d65b65ee26b
║  6720a794f7748d37a654763d68eb64683e61c780f1b07e24e4336c1fc1c7806a6081bd520428af8f4f30d316be23692f59f44c9432aca556c1cb7d8bfa3e7b12
║  4cf24403dbb830ee2514a4ee85ac580963d1ced2ce473f760c63629976a6d4cd17e34cc80558e320d5dd6a0de155311a41ae9e17690e526cc28f6d81824a0273
║  44ade60fc6a7ab3ae8aca2574f272816d1fe8ea801b46d152080b9375a7e6317d136cd03ed4f7359f321d608f9bcf8beb9ce3e573e8a774b59c6fe0362b0a369
║  6d0b32195024fc8716d44647e355a53ddc1507b0909831c1810033f005578e8fea9c1cb8c1accd3e8aa116efd3c4923911d03467f64089e06bd60b959c155bae
║  91e076334e70ff36f8393d62a5b2c59383f63843d9d6473476d758ee79150d39443b61840b0ae1e22a4bae66a18cde873c563451315485cf2f8c612c9182ce3a
║  1249d11a25499c71e7851e8137e4f52ea5462c1b47bc911e0693735f78e6a069bf77fc79966398ed488f230d2e82512feebfa41945ee751e6cd512f79bf85e39
║  e628e9903fc47f41bb0355bf21c588a00856c78d08ee141072735bfe2f08d868168a4b6d3097d36a48d5dcb53d98c9b200a5b75de24ae9fd08965bd6a9d2f795
║  caaab0165007968ba09cc9b81c314ff221d00c247106d110757aeeb7da3f0da56fe6f92fed4f64832776c6258a1b311f8607eb047f7212b41c87ae923d8b4386
║  5988163cf3b37f8362aa0bb9a143af18978a3bba5f3bd705229d30fcb0547775480d7fc2f98f9250ab953bfea51c5210222982084fb48df413e1af90d608d035
║  fdce9b1e48212a60f89e7cbc28810033aa395ed8461139cab4a56cefeb59975ce9fb8922024f329fdf2e41ffa5e5382a79f99a416062822292f17adb65f4a303
║  d22a8b607980f27e2561d0ff8e991c4061ece64a4d58fde8e0f13fa86d5b40c1efeb41f4e9f23cf63617160f947edb403136fa5075b0d909ac2f05bbbb1639b0
║  b782c66456040e1f93ba7d1331d83c3b81d4dad59db42fb56bd5aced8eefd1db04245670c0beac1b774bd02358897c745d4edb4abeb287b7bde35aa754dd148f
║  4f5dfcac15d7298a05dc9e14b5d54942e77b241a3c3789df4a7f3c2bfb6403595fbb4352047baadd263329a52d30c8d1c88084ccea4976a45fd9eb4eb4466656
║  378e3afe17ed5efbe24b1d11bd6abfaa9038ef3ae9c4aa9751a6a5f137b71ff310599f78fdd9a680aa9d6b08ae371a9a3eb8d5f97d31f170e6d8aca18335d710
║  7215ddb8b56bfeca04e92bd938fded9aeb8dbf74776d2968cdf63b6e0f6bc536e1fb38ca083cad1d8164b9cb4a14151c4394981848f06143b7e1709d9b38453c
║  ee5fe4a1155204503dee8e114238c35c09083b4e07c8de0cb0a56daff22f336b1649f8fc79e4d7f161a2508b5ed54a4d6cd764d25519af5199ac125d13fd3267
║  f7c06a5fb3e7a44a73cff4aa40fb13061703c32f59486775ab8b06eedf4570fba8f5768de998b583d1ef969ce0c4ff13f890915c33421dd23e3b8ac32b3ab615
║  186e04a04459e3e9116a94784b19117d5b72c4b2d4ff78a050c8cde21d5ba57adf67690e05f9b44f22f325be8b61e2b9366678531f0b72109a4c6ea643646e5f
║  f18819e710c8d06649519cba2bda8818e86fa208e4f70a5818c98805f87491887b258c44b7c236b62371c864ee608f548ba899695824ce32b12195622cd17cd6
║  c4e6e6a55711e5d22aada81090f7954e5ae54c10e5dc352b400f38dd81896f8b8b26ce028f09a9688ff806765b46b01a4d7dd9b5d3bebbf7150910f01728ba7b
║  30360d4ced2c025873128467bc798618718ce9e34bd2b4a6cbb19a1d2fb99f13955992354fee92e834bff61e2e6fc17a6d2295b6202f408559ba46a62c098272
║  4268d1b1ad5e18442d6f6b5d81a2c4cc6e04e75dec1e03ad7a2605c58832cf69b49eb0ab00f8589ead513830635e9a012707b2483e4d3f645b98bf97ebfc7a4d
║  5578cb6af6b065a6940c8c30c97099a906ead564a5942d420d3afd4e1ccf5a52d7ffa562e369268c405cd270530dc07bb7d921d67769b994ceff2e3efb3e4db1
║  ebe5c938431f91a52f542f78f279eb03ec70961ddeed42b8eb5ae16807625af5334587927c28a92a788c7aecd9c016feb82517858f5a77ee359114f944967369
║  2ca617706dab0c8e8fd021ffbfdb9f2a3324e3e0e1c26d6f8dae734bd7b95c844a3f7d274aee213d3d47eec99f082debdee12af9147bf265ae4acb699de1cdf2
║  b45bacdc3606ef3b5b4a0814a847adc3bebdec5eb4de008ce951ebae4acd51a7835e0fa9c27e7f751a99834cd1504a6081c8b2410eced4ba9bafe3ce70f9ca82
║  770a7d7e1d8698bbda0bb08e6b14db97648499c8b0056502e7fdc436b67ba17e8c292d15eb981b47582c2a2a312bc4f432d8796aced96f295bed4f9897b29ea5
║  e9c31cb6814126e1ed0f1f184d0349732f3bacffd370a97e34f450ad94df242fd63dbe3ed8c2e3f445c15a9213a4f946f0122580db44685ba68c922a9f47a408
║  b2beae544bed3530ed06eee00c2c7a65b917d21d52a8846ab87c23f08c2e7884b23962c935af52a72b640daf3043affbcfe78460f4ba4b9cd4f528ff1d384ce2
║  1f2b5065809097cbe7ee0f1258859c9dbac3daf1ff192654cf12314f507598daf02e648795caf1fb252a2b41617679ecf57e8d99d1ed07284d507a9ba0a1a9ab
║  add8f400000000000000000a15192128313643
╚═══ 1 ═══╝
*)
