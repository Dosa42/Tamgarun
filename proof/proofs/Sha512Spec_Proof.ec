(* The constants of the SHA-512 specification (theories/SHA512_Spec.ec) are the
   ones defined by FIPS 180-4.  No program occurs in this file.               *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JUtils.
require import SHA512_Spec.

(* ------------------------------------------------------------------------- *)
(* FIPS 180-4, 4.2.3 and 5.3.5: the first 64 bits of the fractional parts of
   the cube roots of the first 80 primes, and of the square roots of the first
   8 primes                                                                   *)

op primes80 : int list =
  [2; 3; 5; 7; 11; 13; 17; 19; 23; 29; 31; 37; 41; 43; 47; 53; 59; 61; 67; 71; 73; 79; 83; 89; 97; 101; 103; 107; 109; 113; 127; 131;
   137; 139; 149; 151; 157; 163; 167; 173; 179; 181; 191; 193; 197; 199; 211; 223; 227; 229; 233; 239; 241; 251; 257; 263; 269; 271;
   277; 281; 283; 293; 307; 311; 313; 317; 331; 337; 347; 349; 353; 359; 367; 373; 379; 383; 389; 397; 401; 409].

(* 2^64 p^(1/e) lies in [2^64 a + k, 2^64 a + k + 1)                          *)
op frac_root (e p a k : int) =
  0 <= k < 18446744073709551616 /\
  (18446744073709551616 * a + k) ^ e <= p * 18446744073709551616 ^ e < (18446744073709551616 * a + k + 1) ^ e.

(* no divisor in 2, ..., 20 other than n itself                               *)
op nodiv (n : int) = all (fun d => n %% d <> 0 \/ d = n) [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20].

lemma nodivP n : 2 <= n < 441 => nodiv n <=> prime n.
proof.
move=> hn; have e : [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20] = iota_ 2 19 by rewrite -iotaredE.
rewrite /nodiv e allP; split.
+ move=> h; split; first by smt().
  move=> q hq; have [c hc] : exists c, n = c * q by move: hq; rewrite dvdzP.
  have h1 : n = `|c| * `|q| by rewrite -normrM -hc /#.
  have [q1 | q1] : `|q| = 1 \/ `|q| <> 1 by smt(). by left.
  have [qn | qn] : `|q| = n \/ `|q| <> n by smt(). by right.
  have q0 : 0 <= `|q| by smt(). have c0 : 0 <= `|c| by smt().
  have q2 : 2 <= `|q| by smt(). have c2 : 2 <= `|c| by smt().
  have [hs | hs] : `|q| <= 20 \/ `|c| <= 20 by smt().
  + have := h `|q| _; first by rewrite mem_iota /#.
    by rewrite /= {1}h1 modzMl /= eq_sym => h2; move: qn; rewrite h2.
  have := h `|c| _; first by rewrite mem_iota /#.
  by rewrite /= {1}h1 modzMr /=; smt().
move=> [_ h] d; rewrite mem_iota /= => hd; case: (n %% d = 0) => //= h0.
by have := h d _; smt().
qed.

lemma primes80P n : n < 410 => n \in primes80 <=> prime n.
proof.
move=> hn; case: (2 <= n) => h2; last first.
+ have -> : prime n = false by apply/negbTE/negP => -[h _]; smt().
  have : all (fun p => 2 <= p) primes80 by rewrite /primes80 /=.
  by rewrite allP => h; split => // hi; have /= := h n hi; smt().
rewrite -nodivP 1:/#.
have : all (fun n => (n \in primes80) = nodiv n) (iota_ 2 408) by rewrite /primes80 /nodiv -iotaredE /=.
by rewrite allP => /(_ n _) /=; [rewrite mem_iota /# | move=> ->].
qed.

(* the integer parts of the roots                                             *)
op fl3 (p : int) : int = if p < 8 then 1 else if p < 27 then 2 else if p < 64 then 3 else if p < 125 then 4 else if p < 216 then 5 else if p < 343 then 6 else 7.
op fl2 (p : int) : int = if p < 4 then 1 else if p < 9 then 2 else if p < 16 then 3 else 4.

lemma K512P i : 0 <= i < 80 => frac_root 3 (nth 0 primes80 i) (fl3 (nth 0 primes80 i)) (nth 0 K512 i).
proof.
move=> hi; have : all (fun i => frac_root 3 (nth 0 primes80 i) (fl3 (nth 0 primes80 i)) (nth 0 K512 i)) (iota_ 0 80).
+ by rewrite /frac_root /primes80 /fl3 /K512 -iotaredE /=.
by rewrite allP => /(_ i _); [rewrite mem_iota /# | done].
qed.

lemma H512P i : 0 <= i < 8 => frac_root 2 (nth 0 primes80 i) (fl2 (nth 0 primes80 i)) (nth 0 H512 i).
proof.
move=> hi; have : all (fun i => frac_root 2 (nth 0 primes80 i) (fl2 (nth 0 primes80 i)) (nth 0 H512 i)) (iota_ 0 8).
+ by rewrite /frac_root /primes80 /fl2 /H512 -iotaredE /=.
by rewrite allP => /(_ i _); [rewrite mem_iota /# | done].
qed.
