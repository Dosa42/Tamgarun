(*
UAGL ─ MldsaChallenge_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* poly_challenge of ML-DSA-87 and ML-DSA-65 against SampleInBall (FIPS 204,
   Algorithm 29).

   cur m s b A pos p   the 136-byte buffer at b holds the block of the stream of
                       A that contains position p, pos is the index of p in it
   mv A q i v          steps left in the search for a byte at most i, from
                       stream position q, v the last value read
   sign_w              the coefficient -1 or 1 selected by the lowest sign bit
   poly_challenge_*    the array is SampleInBall(seed), coefficients in
                       {-1, 0, 1}; memory frame, array bounds, termination     *)
require import AllCore IntDiv List StdOrder IntMin.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array25 Array256.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Sponge_UAGL Keccakf1600_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL.
require import MldsaNtt_UAGL_Proof MldsaPoly_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof.
require import MldsaStream_UAGL_Proof MldsaRej_UAGL_Proof MldsaUniform_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* The buffered stream                                                        *)

op [opaque] cur (m : global_mem_t) (s b : int) (A : state) (pos p : int) =
     0 <= pos <= 136 /\ 0 <= p - pos /\ (p - pos) %% 136 = 0
  /\ lanes_at m s = st_i A ((p - pos) %/ 136 + 2)
  /\ forall j, 0 <= j < 136 => bat m b j = xb 136 A (p - pos + j).

lemma cur_ext m m' s b A pos p : cur m s b A pos p =>
  (forall x, s <= x < s + 200 \/ b <= x < b + 136 => m'.[x] = m.[x]) => cur m' s b A pos p.
proof.
rewrite {1}/cur => -[h0 [h1 [h2 [h3 h4]]]] hf; rewrite /cur h0 h1 h2 /=; split.
+ by rewrite -h3; apply lanes_ext => x hx; apply hf; left.
by move=> j hj; rewrite -h4 // /bat /loadW8 hf // /#.
qed.

lemma cur_pos m s b A pos p : cur m s b A pos p => 0 <= pos <= 136 /\ pos <= p /\ (p - pos) %% 136 = 0.
proof. by rewrite /cur /#. qed.

lemma cur_read m s b A pos p : cur m s b A pos p => pos < 136 =>
  bat m b pos = xb 136 A p /\ cur m s b A (pos + 1) (p + 1).
proof.
rewrite {1}/cur => -[h0 [h1 [h2 [h3 h4]]]] hp; split; first by rewrite h4 /#.
rewrite /cur; have ->: p + 1 - (pos + 1) = p - pos by ring.
by rewrite h1 h2 h3 /=; split; [smt() | exact h4].
qed.

lemma cur_next m m' s b A p : cur m s b A 136 p =>
  lanes_at m' s = st_i A ((p - 136) %/ 136 + 3) =>
  (forall i, 0 <= i < 136 => bat m' b i = xb 136 A (136 * ((p - 136) %/ 136 + 1) + i)) => cur m' s b A 0 p.
proof.
rewrite {1}/cur => -[h0 [h1 [h2 [h3 h4]]]] hL hn; rewrite /cur /=.
have e: p = 136 * ((p - 136) %/ 136 + 1) by smt().
split; first by smt().
split; first by rewrite e modzMr.
by split; [rewrite hL; congr; smt() | move=> j hj; rewrite hn // -e].
qed.

(* the byte at distance t from the current position                           *)
op zz (m : global_mem_t) (s b pos t : int) : W8.t =
  if pos + t < 136 then bat m b (pos + t) else ys 136 (lanes_at m s) (pos + t - 136).

lemma zzE m s b A pos p t : cur m s b A pos p => 0 <= t => zz m s b pos t = xb 136 A (p + t).
proof.
rewrite {1}/cur => -[h0 [h1 [h2 [h3 h4]]]] ht; rewrite /zz; case: (pos + t < 136) => h.
+ rewrite h4 1:/#; congr; ring.
rewrite h3; have ->: (p - pos) %/ 136 + 2 = ((p - pos) %/ 136 + 1) + 1 by ring.
by rewrite ysE // 1,2:/#; congr; smt().
qed.

op mv (A : state) (q i v : int) : int =
  if i < v then 1 + argmin idfun (fun t => to_uint (xb 136 A (q + t)) <= i) else 0.

op mz (m : global_mem_t) (s b pos i v : int) : int =
  if i < v then 1 + argmin idfun (fun t => to_uint (zz m s b pos t) <= i) else 0.

op found (A : state) (q i : int) = exists t, 0 <= t /\ to_uint (xb 136 A (q + t)) <= i.

lemma mzE m s b A pos q i v : cur m s b A pos q => found A q i => mz m s b pos i v = mv A q i v.
proof.
move=> hc [t [ht h]]; rewrite /mz /mv; case: (i < v) => // _; congr.
have [h1 [h2 h3]] := argminP_r idfun (fun t => to_uint (xb 136 A (q + t)) <= i) t ht h.
apply argmin_eq => //=; first by rewrite (zzE _ _ _ A _ q) //; move: h2; rewrite /idfun.
by move=> j hj; rewrite (zzE _ _ _ A _ q) 1:// 1:/#; move: (h3 j hj); rewrite /idfun.
qed.

lemma mv_gt0 A q i v : found A q i => i < v => 0 < mv A q i v.
proof.
move=> [t [ht h]] hv; rewrite /mv hv /=.
by have [h1 _] := argminP_r idfun (fun t => to_uint (xb 136 A (q + t)) <= i) t ht h => /#.
qed.

lemma found_S A q i : found A q i => i < to_uint (xb 136 A q) => found A (q + 1) i.
proof.
move=> [t [ht h]] hq; exists (t - 1); case: (t = 0) => [e | hne]; first by move: h; rewrite e /= /#.
by split; [smt() | have ->: q + 1 + (t - 1) = q + t by ring].
qed.

lemma found_q A p q i : found A p i => p <= q => (forall t, p <= t < q => i < to_uint (xb 136 A t)) => found A q i.
proof.
move=> [t [ht h]] hq hn; exists (p + t - q); split; last by have ->: q + (p + t - q) = p + t by ring.
by case: (p + t < q) => hc; [have := hn (p + t) _; smt() | smt()].
qed.

(* no byte before q is at most i when the last one read is not                *)
lemma srch A p q i v : p <= q => (forall t, p <= t < q - 1 => i < to_uint (xb 136 A t)) =>
  (q = p /\ v = i + 1 \/ p < q /\ v = to_uint (xb 136 A (q - 1))) => i < v =>
  forall t, p <= t < q => i < to_uint (xb 136 A t).
proof. by move=> hq hn hv hi t ht; case: (t = q - 1) => [-> | hne]; smt(). qed.

lemma mv_S A q i v : found A q i => i < v => mv A (q + 1) i (to_uint (xb 136 A q)) < mv A q i v.
proof.
move=> hf hv; case: (i < to_uint (xb 136 A q)) => hq; last by rewrite {1}/mv hq /=; apply mv_gt0.
have [t [ht h]] := found_S A q i hf hq; rewrite /mv hv hq /=.
have [h1 [h2 h3]] := argminP_r idfun (fun t => to_uint (xb 136 A (q + 1 + t)) <= i) t ht h.
pose a := argmin idfun (fun t => to_uint (xb 136 A (q + 1 + t)) <= i).
rewrite (argmin_eq idfun (fun t => to_uint (xb 136 A (q + t)) <= i) (a + 1)) /idfun /=; first by smt().
+ by have ->: q + (a + 1) = q + 1 + a by ring.
+ move=> j hj; case: (j = 0) => [-> /= | hne]; first by smt().
  by have := h3 (j - 1) _; [smt() | rewrite /idfun /=; have ->: q + 1 + (j - 1) = q + j by ring].
by smt().
qed.

lemma sqs_st L f p A : sqs L f p A 0 => L = st_i A 1.
proof. by rewrite /sqs => [#] h0 h1 h2 h3 -> h4; congr; smt(). qed.

lemma mz_S m s b A pos q i v : cur m s b A pos (q + 1) => found A q i => i < v =>
  mz m s b pos i (to_uint (xb 136 A q)) < mv A q i v.
proof.
move=> hc hf hv; have h := mv_S A q i v hf hv; case: (i < to_uint (xb 136 A q)) => hq.
+ by rewrite (mzE _ _ _ _ _ _ _ _ hc) //; apply found_S.
by have := mv_gt0 A q i v hf hv; rewrite /mz hq.
qed.

(* ------------------------------------------------------------------------- *)
(* The sign bits                                                              *)

lemma sign_w (w : W64.t) :
  u_trunc32 (u_ldrsw (u_sub W64.one (u_mul (W64.of_int 2) (u_and w W64.one)))) = W32.of_int (if w.[0] then -1 else 1).
proof.
have h0 := W64.to_uint_cmp w; have e: w.[0] = (to_uint w %% 2 <> 0) by rewrite W64.get_to_uint.
have /= := and_of (to_uint w) 1 h0 _ => // ->.
rewrite /u_mul W64.of_intM /u_sub -W64.of_intS e.
have: to_uint w %% 2 = 0 \/ to_uint w %% 2 = 1 by smt().
by case => -> /=; rewrite /u_ldrsw /u_sext32 !trunc_of sint32_of /smod32.
qed.

(* ------------------------------------------------------------------------- *)
(* The coefficients                                                           *)

op [opaque] tern (m : global_mem_t) (a : int) (p : poly) = reps (coefs_at m a) p (-1) 1.

lemma tern_set m a p i (w : W32.t) v : tern m a p => 0 <= i < 256 => W32.to_sint w = v => -1 <= v <= 1 =>
  tern (storeW32 m (a + 4 * i) w) a p.[i <- incoeff v].
proof.
rewrite /tern /reps => -[hp hb] hi hw hv; rewrite coefs_store //; split.
+ apply Array256.tP => j hj; rewrite lifts_wpolyE // !Array256.get_setE //.
  by case: (j = i) => hji /=; [rewrite hw | rewrite -hp lifts_wpolyE].
by move=> j hj; rewrite Array256.get_setE //; case: (j = i) => hji /=; [rewrite hw | apply hb].
qed.

lemma tern0 m a : (forall j, 0 <= j < 256 => cf m a j = W32.zero) => tern m a poly_zero.
proof.
move=> h; have e: W32.to_sint W32.zero = 0 by rewrite (sint32_of 0) /smod32.
rewrite /tern /reps; split; last by move=> j hj; rewrite vc_at // /vc h // e.
by apply Array256.tP => j hj; rewrite lifts_wpolyE // vc_at // /vc h // e poly_zeroE // incoeff0.
qed.

(* c[i] <- c[j]; c[j] <- v                                                    *)
lemma tern_swap m a p i j (w : W32.t) v : tern m a p => 0 <= i < 256 => 0 <= j < 256 =>
  W32.to_sint w = v => -1 <= v <= 1 =>
  tern (storeW32 (storeW32 m (a + 4 * i) (loadW32 m (a + 4 * j))) (a + 4 * j) w) a
       p.[i <- p.[j]].[j <- incoeff v].
proof.
move=> h hi hj hw hv; have [hp hb]: reps (coefs_at m a) p (-1) 1 by move: h; rewrite /tern.
apply tern_set => //.
have ->: p.[j] = incoeff (vc m a j) by rewrite -hp lifts_wpolyE // vc_at.
by apply tern_set => //; have := hb j hj; rewrite vc_at.
qed.

lemma tern_ext m m' a p : tern m a p => (forall x, a <= x < a + 1024 => m'.[x] = m.[x]) => tern m' a p.
proof.
rewrite /tern => h hf; have -> // : coefs_at m' a = coefs_at m a.
apply Array256.tP => i hi; rewrite /coefs_at !Array256.initiE //=.
by apply loadW32_ext => x hx; apply hf => /#.
qed.

(* ------------------------------------------------------------------------- *)
(* SampleInBall of ML-DSA-87 on the stream of SHAKE256                        *)

op Act_87 (ct : MLDSA87.BytesCT.t) : state = SHAKE256_ABSORB (MLDSA87.BytesCT.to_list ct).

lemma sib_byte_87 ct t : 0 <= t => MLDSA87.sib_byte ct t = to_uint (xb 136 (Act_87 ct) t).
proof. by move=> ht; rewrite /MLDSA87.sib_byte nth_shake256 1:/#. qed.

lemma sib_signs_87 ct n : 0 <= n < 64 => nth witness (MLDSA87.sib_signs ct) n = bbit (xb 136 (Act_87 ct)) n.
proof.
move=> hn; rewrite /MLDSA87.sib_signs /MLDSA87.BytesToBits /MLDSA87.H_sib.
have ->: MLDSA87.Bytes8.to_list (MLDSA87.Bytes8.of_list (SHAKE256 (MLDSA87.BytesCT.to_list ct) 8))
    = mkseq (xb 136 (Act_87 ct)) 8.
+ rewrite MLDSA87.Bytes8.of_listK; first by rewrite size_SHAKE256.
  apply (eq_from_nth witness); first by rewrite size_SHAKE256 // size_mkseq.
  by move=> i; rewrite size_SHAKE256 // => hi; rewrite nth_shake256 // nth_mkseq.
rewrite (nth_change_dfl false); first by rewrite size_b2b.
by rewrite (nth_b2b _ 8).
qed.

lemma sib_iter0_87 ct : (MLDSA87.sib_iter ct 0).`1 = poly_zero /\ (MLDSA87.sib_iter ct 0).`3 = 8.
proof. by rewrite /MLDSA87.sib_iter iota0. qed.

(* the stream position is at least 8                                          *)
lemma sib_pos_87 ct n : 0 <= n <= 60 => 8 <= (MLDSA87.sib_iter ct n).`3.
proof.
move=> [hn0]; elim: n hn0 => [| n hn0 ih] hn1; first by rewrite /MLDSA87.sib_iter iota0.
have [h _] := MLDSA87.sib_skipP ct (256 - 60 + n) (MLDSA87.sib_iter ct n).`3 (MLDSA87.sib_terminates ct n _); 1: smt().
by rewrite MLDSA87.sib_iterS // /MLDSA87.sib_step /=; smt().
qed.

lemma sib_found_87 ct n : 0 <= n < 60 => found (Act_87 ct) (MLDSA87.sib_iter ct n).`3 (256 - 60 + n).
proof.
move=> hn; have [k [hk h]] := MLDSA87.sib_terminates ct n hn; exists k; split => //.
by rewrite -sib_byte_87 //; have := sib_pos_87 ct n _; smt().
qed.

(* one iteration: the byte at position q - 1 is the first one at most i       *)
lemma sib_next_87 ct n q : 0 <= n < 60 =>
  (MLDSA87.sib_iter ct n).`3 < q => to_uint (xb 136 (Act_87 ct) (q - 1)) <= 256 - 60 + n =>
  (forall t, (MLDSA87.sib_iter ct n).`3 <= t < q - 1 => 256 - 60 + n < to_uint (xb 136 (Act_87 ct) t)) =>
  let c = (MLDSA87.sib_iter ct n).`1 in let j = to_uint (xb 136 (Act_87 ct) (q - 1)) in
     (MLDSA87.sib_iter ct (n + 1)).`3 = q
  /\ (MLDSA87.sib_iter ct (n + 1)).`1
     = c.[256 - 60 + n <- c.[j]].[j <- incoeff (if bbit (xb 136 (Act_87 ct)) n then -1 else 1)].
proof.
move=> hn hq h1 h2 c j; have hp := sib_pos_87 ct n _; first by smt().
have hs: MLDSA87.sib_skip ct (256 - 60 + n) (MLDSA87.sib_iter ct n).`3 = q - 1 - (MLDSA87.sib_iter ct n).`3.
+ rewrite /MLDSA87.sib_skip; apply argmin_eq => /=; first by smt().
  + rewrite /idfun /= sib_byte_87 1:/#.
    by have ->: (MLDSA87.sib_iter ct n).`3 + (q - 1 - (MLDSA87.sib_iter ct n).`3) = q - 1 by ring.
  by move=> t ht; rewrite /idfun /= sib_byte_87 1:/# -ltzNge h2 /#.
rewrite MLDSA87.sib_iterS 1:/# /MLDSA87.sib_step /= hs.
have ->: (MLDSA87.sib_iter ct n).`3 + (q - 1 - (MLDSA87.sib_iter ct n).`3) = q - 1 by ring.
rewrite sib_byte_87 1:/# -/c -/j; split; first by ring.
have ->: 256 - 60 + n + Params87.tau - 256 = n by ring.
have ->: MLDSA87.tau = 60 by done.
by rewrite /MLDSA87."_.[_]" sib_signs_87 1:/# /=; case: (bbit _ n).
qed.

(* ------------------------------------------------------------------------- *)
(* SampleInBall of ML-DSA-65 on the stream of SHAKE256                        *)

op Act_65 (ct : MLDSA65.BytesCT.t) : state = SHAKE256_ABSORB (MLDSA65.BytesCT.to_list ct).

lemma sib_byte_65 ct t : 0 <= t => MLDSA65.sib_byte ct t = to_uint (xb 136 (Act_65 ct) t).
proof. by move=> ht; rewrite /MLDSA65.sib_byte nth_shake256 1:/#. qed.

lemma sib_signs_65 ct n : 0 <= n < 64 => nth witness (MLDSA65.sib_signs ct) n = bbit (xb 136 (Act_65 ct)) n.
proof.
move=> hn; rewrite /MLDSA65.sib_signs /MLDSA65.BytesToBits /MLDSA65.H_sib.
have ->: MLDSA65.Bytes8.to_list (MLDSA65.Bytes8.of_list (SHAKE256 (MLDSA65.BytesCT.to_list ct) 8))
    = mkseq (xb 136 (Act_65 ct)) 8.
+ rewrite MLDSA65.Bytes8.of_listK; first by rewrite size_SHAKE256.
  apply (eq_from_nth witness); first by rewrite size_SHAKE256 // size_mkseq.
  by move=> i; rewrite size_SHAKE256 // => hi; rewrite nth_shake256 // nth_mkseq.
rewrite (nth_change_dfl false); first by rewrite size_b2b.
by rewrite (nth_b2b _ 8).
qed.

lemma sib_iter0_65 ct : (MLDSA65.sib_iter ct 0).`1 = poly_zero /\ (MLDSA65.sib_iter ct 0).`3 = 8.
proof. by rewrite /MLDSA65.sib_iter iota0. qed.

(* the stream position is at least 8                                          *)
lemma sib_pos_65 ct n : 0 <= n <= 49 => 8 <= (MLDSA65.sib_iter ct n).`3.
proof.
move=> [hn0]; elim: n hn0 => [| n hn0 ih] hn1; first by rewrite /MLDSA65.sib_iter iota0.
have [h _] := MLDSA65.sib_skipP ct (256 - 49 + n) (MLDSA65.sib_iter ct n).`3 (MLDSA65.sib_terminates ct n _); 1: smt().
by rewrite MLDSA65.sib_iterS // /MLDSA65.sib_step /=; smt().
qed.

lemma sib_found_65 ct n : 0 <= n < 49 => found (Act_65 ct) (MLDSA65.sib_iter ct n).`3 (256 - 49 + n).
proof.
move=> hn; have [k [hk h]] := MLDSA65.sib_terminates ct n hn; exists k; split => //.
by rewrite -sib_byte_65 //; have := sib_pos_65 ct n _; smt().
qed.

(* one iteration: the byte at position q - 1 is the first one at most i       *)
lemma sib_next_65 ct n q : 0 <= n < 49 =>
  (MLDSA65.sib_iter ct n).`3 < q => to_uint (xb 136 (Act_65 ct) (q - 1)) <= 256 - 49 + n =>
  (forall t, (MLDSA65.sib_iter ct n).`3 <= t < q - 1 => 256 - 49 + n < to_uint (xb 136 (Act_65 ct) t)) =>
  let c = (MLDSA65.sib_iter ct n).`1 in let j = to_uint (xb 136 (Act_65 ct) (q - 1)) in
     (MLDSA65.sib_iter ct (n + 1)).`3 = q
  /\ (MLDSA65.sib_iter ct (n + 1)).`1
     = c.[256 - 49 + n <- c.[j]].[j <- incoeff (if bbit (xb 136 (Act_65 ct)) n then -1 else 1)].
proof.
move=> hn hq h1 h2 c j; have hp := sib_pos_65 ct n _; first by smt().
have hs: MLDSA65.sib_skip ct (256 - 49 + n) (MLDSA65.sib_iter ct n).`3 = q - 1 - (MLDSA65.sib_iter ct n).`3.
+ rewrite /MLDSA65.sib_skip; apply argmin_eq => /=; first by smt().
  + rewrite /idfun /= sib_byte_65 1:/#.
    by have ->: (MLDSA65.sib_iter ct n).`3 + (q - 1 - (MLDSA65.sib_iter ct n).`3) = q - 1 by ring.
  by move=> t ht; rewrite /idfun /= sib_byte_65 1:/# -ltzNge h2 /#.
rewrite MLDSA65.sib_iterS 1:/# /MLDSA65.sib_step /= hs.
have ->: (MLDSA65.sib_iter ct n).`3 + (q - 1 - (MLDSA65.sib_iter ct n).`3) = q - 1 by ring.
rewrite sib_byte_65 1:/# -/c -/j; split; first by ring.
have ->: 256 - 49 + n + Params65.tau - 256 = n by ring.
have ->: MLDSA65.tau = 49 by done.
by rewrite /MLDSA65."_.[_]" sib_signs_65 1:/# /=; case: (bbit _ n).
qed.

(* ------------------------------------------------------------------------- *)
(* poly_challenge, ML-DSA-87                                                  *)

lemma poly_challenge_87_ph (_c _d _sp : W64.t) (_m : global_mem_t) (ct : MLDSA87.BytesCT.t) :
  MLDSA87.BytesCT.to_list ct = mbytes _m (to_uint _d) 64 =>
  phoare [ UMldsa87Gen.f_poly_challenge :
      v_c = _c /\ v_seed = _d /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ disjN (to_uint _d) 64 (to_uint _sp - 560) 560
      ==>
      tern Glob.mem (to_uint _c) (MLDSA87.sampleInBall ct).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
move=> hct; proc.
seq 16 : true 1%r 1%r 0%r 1%r
     (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_signs = W64.zero /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_87 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_87 ct) 136 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560) => //.
+ seq 13 : (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_signs = W64.zero /\ lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_87 ct) 1 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560).
  + call (finalize256_fr (u_frame (u_sub _sp (W64.of_int 560)) 16) (to_uint _sp - 560) 560 (mbytes _m (to_uint _d) 64) _m).
    call (absorb256_fr (u_frame (u_sub _sp (W64.of_int 560)) 16) _d 64 (to_uint _sp - 560) 560 [] _m); wp.
    call (init256_fr (u_frame (u_sub _sp (W64.of_int 560)) 16) (to_uint _sp - 560) 560 _m).
    auto => /> &hr hs hc hd hsp h1 h2; have h0 := W64.to_uint_cmp _sp.
    have e := frame_o _sp 560 16 _ _; 1,2: smt().
    have e8 := frame_o _sp 560 368 _ _; 1,2: smt().
    have e9: to_uint _sp - 560 + 16 = to_uint _sp - 544 by ring.
    rewrite e e8 e9; split.
    + split; first by move: h0; rewrite modulusE /#.
      split; first by rewrite /inside /#.
      by move=> x hx; rewrite !zero_get // !ifF /#.
    move=> _ hin _ mem safe ha hf _; split; first by move: h2; rewrite /disjN /#.
    move=> _ mem2 safe2 ha2 hf2 _ mem3 safe3 /sqs_st -> hf3 _.
    by rewrite /Act_87 hct.
  wp; ecall (sqb_h (u_frame (u_sub _sp (W64.of_int 560)) 16) (u_lea8 (u_frame (u_sub _sp (W64.of_int 560)) 368) W64.zero)
           136 0 (Act_87 ct) Glob.mem).
  auto => /> &hr hs hc hsp h1 hL hf; have h0 := W64.to_uint_cmp _sp.
  have e := frame_o _sp 560 16 _ _; 1,2: smt().
  have [_ e8] := frame_at _sp 560 368 _ _; 1,2: smt().
  rewrite e e8 /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ mem safe hL2 hb hf2 _; split => //; split.
  + by move=> i hi; rewrite hb.
  by move=> x hx; rewrite hf2 1,2:/# hf.
+ wp; call squeeze_block_ll; wp; call shake256_finalize_ll; call (shake256_absorb_ll 64); wp.
  by call shake256_init_ll; auto.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ acb (bbit (xb 136 (Act_87 ct))) v_signs 0 64 /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_87 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_87 ct) 136 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560) => //.
+ while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ to_uint v_i <= 8 /\ acb (bbit (xb 136 (Act_87 ct))) v_signs 0 (8 * to_uint v_i) /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_87 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_87 ct) 136 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560); last first.
  + auto => /> &hr hs hc hsp h1 hL hfl hf; split; first by apply acb0.
    move=> safe i sg hn _ hi ha; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: ha; rewrite e.
  auto => /> &hr hs hc hsp h1 hi ha hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp v_i{hr}; have h2 := W64.to_uint_cmp _sp.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have em := mulr_at v_i{hr} 8 8 _ _ _ => //.
  have e8 := frame_o _sp 560 368 _ _; 1,2: smt().
  have e9: to_uint _sp - 560 + 368 = to_uint _sp - 192 by ring.
  have ea: u_addr8 (u_frame (u_sub _sp (W64.of_int 560)) 368) v_i{hr} = to_uint _sp - 192 + to_uint v_i{hr}.
  + by rewrite addr8 e8 e9; smt(modulusE).
  rewrite ei ea; split; first by smt().
  split; first by smt().
  have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + 8 by ring.
  rewrite -/(bat _ _ _) hfl 1:/#.
  by apply (bb_push (xb 136 (Act_87 ct)) _ _ _ _ (to_uint v_i{hr})) => //; smt().
+ while (to_uint v_i <= 8) (8 - to_uint v_i); last by auto => /> &hr *; smt(ltc).
  by move=> z; auto => /> &hr hi; rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
seq 4 : true 1%r 1%r 0%r 1%r (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ 196 <= to_uint v_i <= 256 /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_87 ct) (to_uint v_pos) (MLDSA87.sib_iter ct (to_uint v_i - 196)).`3 /\
      acb (bbit (xb 136 (Act_87 ct))) v_signs (to_uint v_i - 196) (64 - (to_uint v_i - 196)) /\
      tern Glob.mem (to_uint _c) (MLDSA87.sib_iter ct (to_uint v_i - 196)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ to_uint v_i = 196) => //.
+ wp; while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ to_uint v_i <= 256 /\ v_pos = W64.of_int 8 /\
      acb (bbit (xb 136 (Act_87 ct))) v_signs 0 64 /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_87 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_87 ct) 136 /\
      (forall j, 0 <= j < to_uint v_i => cf Glob.mem (to_uint _c) j = W32.zero) /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560); last first.
  + auto => /> &hr hs hc hsp h1 hsg hL hfl hf; split.
    + by split; [smt() | move=> x hx1 hx2; rewrite hf].
    move=> mem safe i hn _ hi hL2 hfl2 hz hf2; have [-> ->] := sib_iter0_87 ct; split.
    + by rewrite /cur /= hL2 /=; move=> j hj; rewrite hfl2.
    by apply tern0 => j hj; apply hz; move: hn; rewrite ltc // /#.
  auto => /> &hr hs hc hsp h1 hi hsg hL hfl hz hf hlt.
  have hi': to_uint v_i{hr} < 256 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp v_i{hr}; have h2 := W64.to_uint_cmp _sp.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite ei addr32g 1:/#; split; first by smt().
  split; first by smt().
  split; first by rewrite -hL; apply lanes_ext => x hx; rewrite get_storeW32E ifF //; move: h1; rewrite /disjN /#.
  split.
  + by move=> j hj; rewrite -hfl // /bat /loadW8 get_storeW32E ifF //; move: h1; rewrite /disjN /#.
  split; last by move=> x hx1 hx2; rewrite get_storeW32E ifF 1:/# hf.
  move=> j hj0 hj1; rewrite /cf; case: (j = to_uint v_i{hr}) => [-> | hne]; first by rewrite store_load32_eq.
  by rewrite store_load32_neq 1:/#; have := hz j _; [smt() | rewrite /cf].
+ wp; while (to_uint v_i <= 256) (256 - to_uint v_i); last by auto => /> &hr *; smt(ltc).
  by move=> z; auto => /> &hr hi; rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ 196 <= to_uint v_i <= 256 /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_87 ct) (to_uint v_pos) (MLDSA87.sib_iter ct (to_uint v_i - 196)).`3 /\
      acb (bbit (xb 136 (Act_87 ct))) v_signs (to_uint v_i - 196) (64 - (to_uint v_i - 196)) /\
      tern Glob.mem (to_uint _c) (MLDSA87.sib_iter ct (to_uint v_i - 196)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560) (256 - to_uint v_i); last first.
+ skip => /> &hr hs hc hsp hd hi1 hi2 hcur hsg hct1 hf _ mem safe i pos sg; split; first by move=> *; rewrite ltc /#.
  move=> hn _ h1 h2 _ _ ht hf2; have e: to_uint i = 256 by move: hn; rewrite ltc /#.
  by move: ht; rewrite e /= frame_back.
move=> z; exists* v_i, v_signs; elim* => i0 sg0.
wp; while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_i = i0 /\ v_signs = sg0 /\ 196 <= to_uint i0 < 256 /\ 256 - to_uint i0 = z /\ to_uint v_b <= 256 /\
      acb (bbit (xb 136 (Act_87 ct))) sg0 (to_uint i0 - 196) (64 - (to_uint i0 - 196)) /\
      tern Glob.mem (to_uint _c) (MLDSA87.sib_iter ct (to_uint i0 - 196)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\
      exists q, (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 <= q /\
        cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_87 ct) (to_uint v_pos) q /\
        (forall t, (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 <= t < q - 1 =>
           to_uint i0 < to_uint (xb 136 (Act_87 ct) t)) /\
        (q = (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 /\ to_uint v_b = to_uint i0 + 1 \/
         (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 < q /\ to_uint v_b = to_uint (xb 136 (Act_87 ct) (q - 1))))
  (mz Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (to_uint v_pos) (to_uint v_i) (to_uint v_b)); last first.
+ auto => /> &hr hs hc hsp hd hi1 hi2 hcur hsg ht hf hlt; have h0 := W64.to_uint_cmp i0.
  have hi3: to_uint i0 < 256 by move: hlt; rewrite ltc /#.
  have ei: to_uint (u_add i0 W64.one) = to_uint i0 + 1 by rewrite uaddc // /#.
  have hfd: found (Act_87 ct) (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 (to_uint i0).
  + by have := sib_found_87 ct (to_uint i0 - 196) _; [smt() | have ->: 256 - 60 + (to_uint i0 - 196) = to_uint i0 by ring].
  rewrite ei hi3 /=; split.
  + split; first by smt().
    by exists (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3; split => //; split => // /#.
  move=> mem safe b pos; split.
  + move=> _ hb _ _ q hq hcq hn hbq hv; rewrite gtv 1,2:/#; apply/negP => hgt.
    have hn2 := srch _ _ _ _ _ hq hn hbq hgt; have hfq := found_q _ _ _ _ hfd hq hn2.
    by move: hv; rewrite (mzE _ _ _ _ _ q _ _ hcq hfq); have := mv_gt0 _ _ _ _ hfq hgt => /#.
  move=> hge _ hb ht2 hf2 q hq hcq hn hbq; have h1 := W64.to_uint_cmp b; have h2 := W64.to_uint_cmp _sp.
  move: hge; rewrite gtv 1,2:/# => hge.
  have [hq2 hb2]: (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 < q /\ to_uint b = to_uint (xb 136 (Act_87 ct) (q - 1)) by smt().
  have hb3: to_uint b < 256 by smt().
  have ex: 256 - 60 + (to_uint i0 - 196) = to_uint i0 by ring.
  have en: to_uint i0 - 195 = to_uint i0 - 196 + 1 by ring.
  have := sib_next_87 ct (to_uint i0 - 196) q; rewrite ex -hb2 /= => hnx.
  have [hp3 hp1] := hnx _ hq2 _ _; [smt() | smt() | exact hn |].
  have esg: sg0.[0] = bbit (xb 136 (Act_87 ct)) (to_uint i0 - 196) by rewrite hsg /#.
  rewrite en hp3 hp1 !addr32g 1,2:/# trunc_sext sign_w esg; split; last by smt().
  split; first by smt().
  split; first by smt().
  split.
  + apply (cur_ext mem) => // x hx; rewrite !get_storeW32E !ifF //; move: hsp h2 hd; rewrite /disjN /#.
  split.
  + have := acb_shr _ _ W64.one _ _ 1 hsg _ _ _ => //; first by smt().
    by have ->: 64 - (to_uint i0 - 196) - 1 = 64 - (to_uint i0 - 196 + 1) by ring.
  split; last by move=> x hx1 hx2; rewrite !get_storeW32E !ifF 1,2:/# hf2.
  pose v := if bbit (xb 136 (Act_87 ct)) (to_uint i0 - 196) then -1 else 1.
  have hv: -1 <= v <= 1 by rewrite /v /#.
  by apply (tern_swap mem) => //; [smt() | smt() | rewrite sint32_of /smod32 /#].
move=> z2; conseq (: exists q, v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_i = i0 /\ v_signs = sg0 /\ 196 <= to_uint i0 < 256 /\ 256 - to_uint i0 = z /\ to_uint v_b <= 256 /\
      acb (bbit (xb 136 (Act_87 ct))) sg0 (to_uint i0 - 196) (64 - (to_uint i0 - 196)) /\
      tern Glob.mem (to_uint _c) (MLDSA87.sib_iter ct (to_uint i0 - 196)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 <= q /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_87 ct) (to_uint v_pos) q /\
      (forall t, (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 <= t < q => to_uint i0 < to_uint (xb 136 (Act_87 ct) t)) /\
      to_uint i0 < to_uint v_b /\ found (Act_87 ct) q (to_uint i0) /\ mv (Act_87 ct) q (to_uint i0) (to_uint v_b) = z2 ==> _).
+ auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf q hq hcq hn hbq hgt.
  have hgt2: to_uint i0 < to_uint v_b{hr} by move: hgt; rewrite gtv 1,2:/#.
  have hfd: found (Act_87 ct) (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 (to_uint i0).
  + by have := sib_found_87 ct (to_uint i0 - 196) _; [smt() | have ->: 256 - 60 + (to_uint i0 - 196) = to_uint i0 by ring].
  have hn2 := srch _ _ _ _ _ hq hn hbq hgt2; have hfq := found_q _ _ _ _ hfd hq hn2.
  by exists q; rewrite (mzE _ _ _ _ _ q _ _ hcq hfq).
elim* => q.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_i = i0 /\ v_signs = sg0 /\ 196 <= to_uint i0 < 256 /\ 256 - to_uint i0 = z /\ to_uint v_b <= 256 /\
      acb (bbit (xb 136 (Act_87 ct))) sg0 (to_uint i0 - 196) (64 - (to_uint i0 - 196)) /\
      tern Glob.mem (to_uint _c) (MLDSA87.sib_iter ct (to_uint i0 - 196)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 <= q /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_87 ct) (to_uint v_pos) q /\
      (forall t, (MLDSA87.sib_iter ct (to_uint i0 - 196)).`3 <= t < q => to_uint i0 < to_uint (xb 136 (Act_87 ct) t)) /\
      to_uint i0 < to_uint v_b /\ found (Act_87 ct) q (to_uint i0) /\ mv (Act_87 ct) q (to_uint i0) (to_uint v_b) = z2 /\ to_uint v_pos < 136) => //.
+ if; last first.
  + auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf hq hcq hn hgt t0 ht0 ht1 hge.
    by have := cur_pos _ _ _ _ _ _ hcq; move: hge; rewrite gev ?small_of /#.
  wp; ecall (sqb_h (u_frame (u_sub _sp (W64.of_int 560)) 16) (u_lea8 (u_frame (u_sub _sp (W64.of_int 560)) 368) W64.zero)
           136 ((q - 136) %/ 136 + 1) (Act_87 ct) Glob.mem).
  auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf hq hcq hn hgt t0 ht0 ht1 hge.
  have h0 := W64.to_uint_cmp _sp; have [hp0 [hp1 hp2]] := cur_pos _ _ _ _ _ _ hcq.
  have ep: to_uint v_pos{hr} = 136 by move: hge; rewrite gev ?small_of /#.
  move: hcq hp1 hp2; rewrite ep => hcq hp1 hp2.
  have hL: lanes_at Glob.mem{hr} (to_uint _sp - 544) = st_i (Act_87 ct) ((q - 136) %/ 136 + 2) by move: hcq; rewrite /cur.
  have e := frame_o _sp 560 16 _ _; 1,2: smt().
  have [_ e8] := frame_at _sp 560 368 _ _; 1,2: smt().
  have e9: to_uint _sp - 560 + 16 = to_uint _sp - 544 by ring.
  have e10: to_uint _sp - 560 + 368 = to_uint _sp - 192 by ring.
  rewrite e e8 e9 e10 /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ mem safe hL2 hx hf2 _; split.
  + by apply (tern_ext Glob.mem{hr}) => // x hx1; rewrite hf2 //; move: hd; rewrite /disjN /#.
  split; first by move=> x hx1 hx2; rewrite hf2 1,2:/# hf.
  by apply (cur_next _ _ _ _ _ _ hcq hL2 hx).
+ by if; [wp; call squeeze_block_ll; auto | auto].
auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf hq hcq hn hgt t0 ht0 ht1 hp.
have hfq: found (Act_87 ct) q (to_uint i0) by exists t0.
have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_pos{hr}; have [hr1 hr2] := cur_read _ _ _ _ _ _ hcq hp.
have e8 := frame_o _sp 560 368 _ _; 1,2: smt().
have ea: u_addr8 (u_frame (u_sub _sp (W64.of_int 560)) 368) v_pos{hr} = to_uint _sp - 192 + to_uint v_pos{hr}.
+ by rewrite addr8 e8; smt(modulusE).
have ei: to_uint (u_add v_pos{hr} W64.one) = to_uint v_pos{hr} + 1 by rewrite uaddc // /#.
rewrite ea -/(bat _ _ _) hr1 ei; have [-> hx] := zext8_of (xb 136 (Act_87 ct) q); rewrite small_of 1:/#.
split; last by apply (mz_S _ _ _ _ _ _ _ _ hr2 hfq hgt).
split; first by smt().
split; first by smt().
exists (q + 1); split; first by smt().
split; first by exact hr2.
by split; [exact hn | right; smt()].
qed.

phoare poly_challenge_87 (_c _d _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_challenge :
      v_c = _c /\ v_seed = _d /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ disjN (to_uint _d) 64 (to_uint _sp - 560) 560
      ==>
      reps (coefs_at Glob.mem (to_uint _c))
        (MLDSA87.sampleInBall (MLDSA87.BytesCT.of_list (mbytes _m (to_uint _d) 64))).`1 (-1) 1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
have h: MLDSA87.BytesCT.to_list (MLDSA87.BytesCT.of_list (mbytes _m (to_uint _d) 64)) = mbytes _m (to_uint _d) 64.
+ by rewrite MLDSA87.BytesCT.of_listK // /mbytes size_mkseq.
by conseq (poly_challenge_87_ph _c _d _sp _m _ h) => // &hr _ mem safe s0; rewrite /tern.
qed.

(* ------------------------------------------------------------------------- *)
(* poly_challenge, ML-DSA-65                                                  *)

lemma poly_challenge_65_ph (_c _d _sp : W64.t) (_m : global_mem_t) (ct : MLDSA65.BytesCT.t) :
  MLDSA65.BytesCT.to_list ct = mbytes _m (to_uint _d) 48 =>
  phoare [ UMldsa65Gen.f_mldsa65_poly_challenge :
      v_c = _c /\ v_seed = _d /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ to_uint _d + 48 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ disjN (to_uint _d) 48 (to_uint _sp - 560) 560
      ==>
      tern Glob.mem (to_uint _c) (MLDSA65.sampleInBall ct).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
move=> hct; proc.
seq 16 : true 1%r 1%r 0%r 1%r
     (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_signs = W64.zero /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_65 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_65 ct) 136 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560) => //.
+ seq 13 : (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_signs = W64.zero /\ lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_65 ct) 1 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560).
  + call (finalize256_fr (u_frame (u_sub _sp (W64.of_int 560)) 16) (to_uint _sp - 560) 560 (mbytes _m (to_uint _d) 48) _m).
    call (absorb256_fr (u_frame (u_sub _sp (W64.of_int 560)) 16) _d 48 (to_uint _sp - 560) 560 [] _m); wp.
    call (init256_fr (u_frame (u_sub _sp (W64.of_int 560)) 16) (to_uint _sp - 560) 560 _m).
    auto => /> &hr hs hc hd hsp h1 h2; have h0 := W64.to_uint_cmp _sp.
    have e := frame_o _sp 560 16 _ _; 1,2: smt().
    have e8 := frame_o _sp 560 368 _ _; 1,2: smt().
    have e9: to_uint _sp - 560 + 16 = to_uint _sp - 544 by ring.
    rewrite e e8 e9; split.
    + split; first by move: h0; rewrite modulusE /#.
      split; first by rewrite /inside /#.
      by move=> x hx; rewrite !zero_get // !ifF /#.
    move=> _ hin _ mem safe ha hf _; split; first by move: h2; rewrite /disjN /#.
    move=> _ mem2 safe2 ha2 hf2 _ mem3 safe3 /sqs_st -> hf3 _.
    by rewrite /Act_65 hct.
  wp; ecall (sqb_h (u_frame (u_sub _sp (W64.of_int 560)) 16) (u_lea8 (u_frame (u_sub _sp (W64.of_int 560)) 368) W64.zero)
           136 0 (Act_65 ct) Glob.mem).
  auto => /> &hr hs hc hsp h1 hL hf; have h0 := W64.to_uint_cmp _sp.
  have e := frame_o _sp 560 16 _ _; 1,2: smt().
  have [_ e8] := frame_at _sp 560 368 _ _; 1,2: smt().
  rewrite e e8 /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ mem safe hL2 hb hf2 _; split => //; split.
  + by move=> i hi; rewrite hb.
  by move=> x hx; rewrite hf2 1,2:/# hf.
+ wp; call squeeze_block_ll; wp; call shake256_finalize_ll; call (shake256_absorb_ll 48); wp.
  by call shake256_init_ll; auto.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ acb (bbit (xb 136 (Act_65 ct))) v_signs 0 64 /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_65 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_65 ct) 136 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560) => //.
+ while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ to_uint v_i <= 8 /\ acb (bbit (xb 136 (Act_65 ct))) v_signs 0 (8 * to_uint v_i) /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_65 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_65 ct) 136 /\
      frameN _m Glob.mem (to_uint _sp - 560) 560); last first.
  + auto => /> &hr hs hc hsp h1 hL hfl hf; split; first by apply acb0.
    move=> safe i sg hn _ hi ha; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: ha; rewrite e.
  auto => /> &hr hs hc hsp h1 hi ha hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp v_i{hr}; have h2 := W64.to_uint_cmp _sp.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have em := mulr_at v_i{hr} 8 8 _ _ _ => //.
  have e8 := frame_o _sp 560 368 _ _; 1,2: smt().
  have e9: to_uint _sp - 560 + 368 = to_uint _sp - 192 by ring.
  have ea: u_addr8 (u_frame (u_sub _sp (W64.of_int 560)) 368) v_i{hr} = to_uint _sp - 192 + to_uint v_i{hr}.
  + by rewrite addr8 e8 e9; smt(modulusE).
  rewrite ei ea; split; first by smt().
  split; first by smt().
  have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + 8 by ring.
  rewrite -/(bat _ _ _) hfl 1:/#.
  by apply (bb_push (xb 136 (Act_65 ct)) _ _ _ _ (to_uint v_i{hr})) => //; smt().
+ while (to_uint v_i <= 8) (8 - to_uint v_i); last by auto => /> &hr *; smt(ltc).
  by move=> z; auto => /> &hr hi; rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
seq 4 : true 1%r 1%r 0%r 1%r (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ 207 <= to_uint v_i <= 256 /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_65 ct) (to_uint v_pos) (MLDSA65.sib_iter ct (to_uint v_i - 207)).`3 /\
      acb (bbit (xb 136 (Act_65 ct))) v_signs (to_uint v_i - 207) (64 - (to_uint v_i - 207)) /\
      tern Glob.mem (to_uint _c) (MLDSA65.sib_iter ct (to_uint v_i - 207)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ to_uint v_i = 207) => //.
+ wp; while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ to_uint v_i <= 256 /\ v_pos = W64.of_int 8 /\
      acb (bbit (xb 136 (Act_65 ct))) v_signs 0 64 /\
      lanes_at Glob.mem (to_uint _sp - 544) = st_i (Act_65 ct) 2 /\
      filled Glob.mem (to_uint _sp - 192) 136 (Act_65 ct) 136 /\
      (forall j, 0 <= j < to_uint v_i => cf Glob.mem (to_uint _c) j = W32.zero) /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560); last first.
  + auto => /> &hr hs hc hsp h1 hsg hL hfl hf; split.
    + by split; [smt() | move=> x hx1 hx2; rewrite hf].
    move=> mem safe i hn _ hi hL2 hfl2 hz hf2; have [-> ->] := sib_iter0_65 ct; split.
    + by rewrite /cur /= hL2 /=; move=> j hj; rewrite hfl2.
    by apply tern0 => j hj; apply hz; move: hn; rewrite ltc // /#.
  auto => /> &hr hs hc hsp h1 hi hsg hL hfl hz hf hlt.
  have hi': to_uint v_i{hr} < 256 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp v_i{hr}; have h2 := W64.to_uint_cmp _sp.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite ei addr32g 1:/#; split; first by smt().
  split; first by smt().
  split; first by rewrite -hL; apply lanes_ext => x hx; rewrite get_storeW32E ifF //; move: h1; rewrite /disjN /#.
  split.
  + by move=> j hj; rewrite -hfl // /bat /loadW8 get_storeW32E ifF //; move: h1; rewrite /disjN /#.
  split; last by move=> x hx1 hx2; rewrite get_storeW32E ifF 1:/# hf.
  move=> j hj0 hj1; rewrite /cf; case: (j = to_uint v_i{hr}) => [-> | hne]; first by rewrite store_load32_eq.
  by rewrite store_load32_neq 1:/#; have := hz j _; [smt() | rewrite /cf].
+ wp; while (to_uint v_i <= 256) (256 - to_uint v_i); last by auto => /> &hr *; smt(ltc).
  by move=> z; auto => /> &hr hi; rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ 207 <= to_uint v_i <= 256 /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_65 ct) (to_uint v_pos) (MLDSA65.sib_iter ct (to_uint v_i - 207)).`3 /\
      acb (bbit (xb 136 (Act_65 ct))) v_signs (to_uint v_i - 207) (64 - (to_uint v_i - 207)) /\
      tern Glob.mem (to_uint _c) (MLDSA65.sib_iter ct (to_uint v_i - 207)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560) (256 - to_uint v_i); last first.
+ skip => /> &hr hs hc hsp hd hi1 hi2 hcur hsg hct1 hf _ mem safe i pos sg; split; first by move=> *; rewrite ltc /#.
  move=> hn _ h1 h2 _ _ ht hf2; have e: to_uint i = 256 by move: hn; rewrite ltc /#.
  by move: ht; rewrite e /= frame_back.
move=> z; exists* v_i, v_signs; elim* => i0 sg0.
wp; while (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_i = i0 /\ v_signs = sg0 /\ 207 <= to_uint i0 < 256 /\ 256 - to_uint i0 = z /\ to_uint v_b <= 256 /\
      acb (bbit (xb 136 (Act_65 ct))) sg0 (to_uint i0 - 207) (64 - (to_uint i0 - 207)) /\
      tern Glob.mem (to_uint _c) (MLDSA65.sib_iter ct (to_uint i0 - 207)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\
      exists q, (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 <= q /\
        cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_65 ct) (to_uint v_pos) q /\
        (forall t, (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 <= t < q - 1 =>
           to_uint i0 < to_uint (xb 136 (Act_65 ct) t)) /\
        (q = (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 /\ to_uint v_b = to_uint i0 + 1 \/
         (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 < q /\ to_uint v_b = to_uint (xb 136 (Act_65 ct) (q - 1))))
  (mz Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (to_uint v_pos) (to_uint v_i) (to_uint v_b)); last first.
+ auto => /> &hr hs hc hsp hd hi1 hi2 hcur hsg ht hf hlt; have h0 := W64.to_uint_cmp i0.
  have hi3: to_uint i0 < 256 by move: hlt; rewrite ltc /#.
  have ei: to_uint (u_add i0 W64.one) = to_uint i0 + 1 by rewrite uaddc // /#.
  have hfd: found (Act_65 ct) (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 (to_uint i0).
  + by have := sib_found_65 ct (to_uint i0 - 207) _; [smt() | have ->: 256 - 49 + (to_uint i0 - 207) = to_uint i0 by ring].
  rewrite ei hi3 /=; split.
  + split; first by smt().
    by exists (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3; split => //; split => // /#.
  move=> mem safe b pos; split.
  + move=> _ hb _ _ q hq hcq hn hbq hv; rewrite gtv 1,2:/#; apply/negP => hgt.
    have hn2 := srch _ _ _ _ _ hq hn hbq hgt; have hfq := found_q _ _ _ _ hfd hq hn2.
    by move: hv; rewrite (mzE _ _ _ _ _ q _ _ hcq hfq); have := mv_gt0 _ _ _ _ hfq hgt => /#.
  move=> hge _ hb ht2 hf2 q hq hcq hn hbq; have h1 := W64.to_uint_cmp b; have h2 := W64.to_uint_cmp _sp.
  move: hge; rewrite gtv 1,2:/# => hge.
  have [hq2 hb2]: (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 < q /\ to_uint b = to_uint (xb 136 (Act_65 ct) (q - 1)) by smt().
  have hb3: to_uint b < 256 by smt().
  have ex: 256 - 49 + (to_uint i0 - 207) = to_uint i0 by ring.
  have en: to_uint i0 - 206 = to_uint i0 - 207 + 1 by ring.
  have := sib_next_65 ct (to_uint i0 - 207) q; rewrite ex -hb2 /= => hnx.
  have [hp3 hp1] := hnx _ hq2 _ _; [smt() | smt() | exact hn |].
  have esg: sg0.[0] = bbit (xb 136 (Act_65 ct)) (to_uint i0 - 207) by rewrite hsg /#.
  rewrite en hp3 hp1 !addr32g 1,2:/# trunc_sext sign_w esg; split; last by smt().
  split; first by smt().
  split; first by smt().
  split.
  + apply (cur_ext mem) => // x hx; rewrite !get_storeW32E !ifF //; move: hsp h2 hd; rewrite /disjN /#.
  split.
  + have := acb_shr _ _ W64.one _ _ 1 hsg _ _ _ => //; first by smt().
    by have ->: 64 - (to_uint i0 - 207) - 1 = 64 - (to_uint i0 - 207 + 1) by ring.
  split; last by move=> x hx1 hx2; rewrite !get_storeW32E !ifF 1,2:/# hf2.
  pose v := if bbit (xb 136 (Act_65 ct)) (to_uint i0 - 207) then -1 else 1.
  have hv: -1 <= v <= 1 by rewrite /v /#.
  by apply (tern_swap mem) => //; [smt() | smt() | rewrite sint32_of /smod32 /#].
move=> z2; conseq (: exists q, v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_i = i0 /\ v_signs = sg0 /\ 207 <= to_uint i0 < 256 /\ 256 - to_uint i0 = z /\ to_uint v_b <= 256 /\
      acb (bbit (xb 136 (Act_65 ct))) sg0 (to_uint i0 - 207) (64 - (to_uint i0 - 207)) /\
      tern Glob.mem (to_uint _c) (MLDSA65.sib_iter ct (to_uint i0 - 207)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 <= q /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_65 ct) (to_uint v_pos) q /\
      (forall t, (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 <= t < q => to_uint i0 < to_uint (xb 136 (Act_65 ct) t)) /\
      to_uint i0 < to_uint v_b /\ found (Act_65 ct) q (to_uint i0) /\ mv (Act_65 ct) q (to_uint i0) (to_uint v_b) = z2 ==> _).
+ auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf q hq hcq hn hbq hgt.
  have hgt2: to_uint i0 < to_uint v_b{hr} by move: hgt; rewrite gtv 1,2:/#.
  have hfd: found (Act_65 ct) (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 (to_uint i0).
  + by have := sib_found_65 ct (to_uint i0 - 207) _; [smt() | have ->: 256 - 49 + (to_uint i0 - 207) = to_uint i0 by ring].
  have hn2 := srch _ _ _ _ _ hq hn hbq hgt2; have hfq := found_q _ _ _ _ hfd hq hn2.
  by exists q; rewrite (mzE _ _ _ _ _ q _ _ hcq hfq).
elim* => q.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_c = _c /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ v_i = i0 /\ v_signs = sg0 /\ 207 <= to_uint i0 < 256 /\ 256 - to_uint i0 = z /\ to_uint v_b <= 256 /\
      acb (bbit (xb 136 (Act_65 ct))) sg0 (to_uint i0 - 207) (64 - (to_uint i0 - 207)) /\
      tern Glob.mem (to_uint _c) (MLDSA65.sib_iter ct (to_uint i0 - 207)).`1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 <= q /\
      cur Glob.mem (to_uint _sp - 544) (to_uint _sp - 192) (Act_65 ct) (to_uint v_pos) q /\
      (forall t, (MLDSA65.sib_iter ct (to_uint i0 - 207)).`3 <= t < q => to_uint i0 < to_uint (xb 136 (Act_65 ct) t)) /\
      to_uint i0 < to_uint v_b /\ found (Act_65 ct) q (to_uint i0) /\ mv (Act_65 ct) q (to_uint i0) (to_uint v_b) = z2 /\ to_uint v_pos < 136) => //.
+ if; last first.
  + auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf hq hcq hn hgt t0 ht0 ht1 hge.
    by have := cur_pos _ _ _ _ _ _ hcq; move: hge; rewrite gev ?small_of /#.
  wp; ecall (sqb_h (u_frame (u_sub _sp (W64.of_int 560)) 16) (u_lea8 (u_frame (u_sub _sp (W64.of_int 560)) 368) W64.zero)
           136 ((q - 136) %/ 136 + 1) (Act_65 ct) Glob.mem).
  auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf hq hcq hn hgt t0 ht0 ht1 hge.
  have h0 := W64.to_uint_cmp _sp; have [hp0 [hp1 hp2]] := cur_pos _ _ _ _ _ _ hcq.
  have ep: to_uint v_pos{hr} = 136 by move: hge; rewrite gev ?small_of /#.
  move: hcq hp1 hp2; rewrite ep => hcq hp1 hp2.
  have hL: lanes_at Glob.mem{hr} (to_uint _sp - 544) = st_i (Act_65 ct) ((q - 136) %/ 136 + 2) by move: hcq; rewrite /cur.
  have e := frame_o _sp 560 16 _ _; 1,2: smt().
  have [_ e8] := frame_at _sp 560 368 _ _; 1,2: smt().
  have e9: to_uint _sp - 560 + 16 = to_uint _sp - 544 by ring.
  have e10: to_uint _sp - 560 + 368 = to_uint _sp - 192 by ring.
  rewrite e e8 e9 e10 /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ mem safe hL2 hx hf2 _; split.
  + by apply (tern_ext Glob.mem{hr}) => // x hx1; rewrite hf2 //; move: hd; rewrite /disjN /#.
  split; first by move=> x hx1 hx2; rewrite hf2 1,2:/# hf.
  by apply (cur_next _ _ _ _ _ _ hcq hL2 hx).
+ by if; [wp; call squeeze_block_ll; auto | auto].
auto => /> &hr hs hc hsp hd hi1 hi2 hb hsg ht hf hq hcq hn hgt t0 ht0 ht1 hp.
have hfq: found (Act_65 ct) q (to_uint i0) by exists t0.
have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_pos{hr}; have [hr1 hr2] := cur_read _ _ _ _ _ _ hcq hp.
have e8 := frame_o _sp 560 368 _ _; 1,2: smt().
have ea: u_addr8 (u_frame (u_sub _sp (W64.of_int 560)) 368) v_pos{hr} = to_uint _sp - 192 + to_uint v_pos{hr}.
+ by rewrite addr8 e8; smt(modulusE).
have ei: to_uint (u_add v_pos{hr} W64.one) = to_uint v_pos{hr} + 1 by rewrite uaddc // /#.
rewrite ea -/(bat _ _ _) hr1 ei; have [-> hx] := zext8_of (xb 136 (Act_65 ct) q); rewrite small_of 1:/#.
split; last by apply (mz_S _ _ _ _ _ _ _ _ hr2 hfq hgt).
split; first by smt().
split; first by smt().
exists (q + 1); split; first by smt().
split; first by exact hr2.
by split; [exact hn | right; smt()].
qed.

phoare poly_challenge_65 (_c _d _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_challenge :
      v_c = _c /\ v_seed = _d /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _c + 1024 <= 18446744073709551616 /\ to_uint _d + 48 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ disjN (to_uint _d) 48 (to_uint _sp - 560) 560
      ==>
      reps (coefs_at Glob.mem (to_uint _c))
        (MLDSA65.sampleInBall (MLDSA65.BytesCT.of_list (mbytes _m (to_uint _d) 48))).`1 (-1) 1 /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 560) 560 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
have h: MLDSA65.BytesCT.to_list (MLDSA65.BytesCT.of_list (mbytes _m (to_uint _d) 48)) = mbytes _m (to_uint _d) 48.
+ by rewrite MLDSA65.BytesCT.of_listK // /mbytes size_mkseq.
by conseq (poly_challenge_65_ph _c _d _sp _m _ h) => // &hr _ mem safe s0; rewrite /tern.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaChallenge_UAGL_Proof.ec ◇
║  kapsam ─ 52646 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b0ed6111d0abeb295ab1c436dc6a1c7ceb7a42002640c7db74494a871fbd834122dd9e5f8a570d06bdb0ec16989a7ea15ae37dfa04b98ae7a57b15832230eb0a
║
║  9af88d39ff7235d078e13f1216c6fd74a2593ba94ee76eaabd0a2124265a1f299ba37b33260820e26c5c0f97915ae3267088f71d4ff728873a8193ce66b2aae1
║  d1ad6b5bc475b3daaa26d7d5df6443287970ca6ee8ed1e2f550bdb7317e866505282438626ad342595ddabcdd6b4e0ef71c4de971dced6f7bf4318fc99a1ce6f
║  50e61eae568c50fd5075f52191fbe6dd810e0527d011a7c749dc3ca96ee065da0ebad793ad7a6242d4ac24aa8bb285c4aaf1cad111e0f35df3ddbc9235bac2f5
║  e212c2ea1ff875d77abb734bd0aa5f6a16c3dd6729c40deb2ce4cef8a5ed43b496e90c301e46cfcdea7609dfa5981184aad419550761778f64804f1df6cb36ca
║  7d20e03f37596a7655b8feecbd2b1ec11b827fb959aab98c4986873048a533e2d95c10d81fabea3aba06a1cbcdb348cc211b225272455366a0a13135107791ad
║  891176905667e647278c898f1c000d792957911f31694bfc8243080b9199221e797f95b5cb10bf3463e9ed516f74b996813e25603db71d4e4b4e0ee765369522
║  59b62e6990abc8d54f0c7b1f64deeb358c0d47dafe7c871f6d0ac18a7e7cb3b35553e830a6648b6a40ce40ce06a7b0cc894d19863dabbbbc9ec57306c13f1105
║  fc44878dd07b099f36c3c59b1c0e5e29466ae0a7af0c1e5d5086ae18091bff1c72dc5bab3926779c8fed4cbc0b5935fddf4ff887f96f9608e7fcef7cfcbac745
║  0f4bb7b2786b291ca70d9ab18989e2c2b192d7a8967808c879cbc13a4fc0cf46df82a6f7e1a02dbecd164b9c92c589352fd5493f9c665b8021dc1ac92b4fe3de
║  23c476e91b8167f70c0d1265f7903a302f24e092d40a7e139a7061c7a568d4cd252959329ddcbe1f9419bb63c10d0c9e0469dfb5db17bbfa72661e63d5df6e0d
║  68438bd4425f2d65a1b4fe786816d3ff17d7c120e1dc1b780bd6ba0e3d67b88f5ee81982cee1afd15093ab863e29c32ad6df328cc94240bbf5a16d38d37b49e0
║  49f244dbe27692641225bd78cf697f7084f379b0a9ed82c005505f0dcc19860bdd2bc7c3b5def858dc4fe60de91e71c0b30aa8697f98a53cc1f6fb46266dd4a4
║  ce43bb74b79fa9df1650e4e755b261a5bd6e8840a45fce92b534850044de7cb046c67cb6cf6c9a688b9207abea064bdee338fd15d5065c5974d6ec5591a75cf6
║  f24a8d2dedf25090bab5322b9dfa4fc4e6dac66fbe19e676231d24eb0547be8aebf75e69578e95214c86708bce79f20fe30c0b4f2c43d4119c99a499b2f51be2
║  43d93927d115eb5c26612217438696c2dae3023972310453d180a267b72dbd56af1c4389e017d573d8cd748803434eb2dc2707b16bcaa87e7b06609830dc42b1
║  90d716ea6c98b01e07ca9ffac8970c066f206cc37e1da874a20447d007969a1b432bcf1f93e0165e2efa1d252fe0dcb93a594a71b447335e3274f0f1b3794cdb
║  98c0d10f7313761bf9fe60dbf6ee374f7c9d309c6477ebd7508e0e26ba9b19f4dc00984a304f005918f13539ff1bcb54945f41c1b5bb8cdbebd442ec0ac47a01
║  405d502ca2609e520d34691fa1b53456e5d3afb7d2b620fe0fedd494c38dfb67ad7a3ea51149fd5d3ac3e8ecc5a11b57ddafba2bba785cadba93687d7d7a3fa4
║  7070f86a44fdfbbcfecf08b4480eb47fe02e64893cb41edda251834b80a3a9fbfe187f883acf21b92cef1a0125a8e2e6ec9c0ac916d34c2dd48ae96fbccc806e
║  0e18a614d8f3873e820fbd45b8ebce9154e783a3051e7daa9ce05ee073d5f81506676f7e2ebb52cc9b2b309f1beebf3714829a2904004f7947293fb2939db6ac
║  7bb3c68385060860c0977be136a0e1ded1699c361b32a4c64e161885bc4e90d8517a9e9a769b23b372791b07a30cb67cab0540c1d7041859f77a0e317f1422cc
║  f51f803c5ba9acc5b2f6d964826781ce2033ab7b31b61294ad0a5642b23118924c99d44e10f8570c582583b3c015c52865be561e963462c393c5087695d27d4b
║  15f365aec503ce8d409d03f206af80d6c65c69450d7b407b02d2b0fea63b5ca3eb357f082b16efa8bc3e9587a7c623b2fdee237b7738ac4cd46fcde40964a531
║  11e15b804c0b5422f86a191e116e0be893573b17296f9548990215250343ae18ea8475dc05bdeb04d4f56928d448c9989d6847fa790f870a5f67fcf723cc740a
║  1de610679785e2cc8fa32e0c7d3d8d499749028c7609f9b61c1a772b1ffa22f2e88fa15d4eb5d2ddebb4790b5c7b137b6be452aa41e937c87aa0ff6ad7eb58b5
║  c984b63341355c439b28a6de9b4d4385791f70d403bbf9a8383b649030ffcb36f39f11b7a779677c09dc69a339098ac4f1ea6670469524254bb6843396e75037
║  91e35beb66d61853c41bddc5ff3eda0c7da6551ba51335fc09d9c3634b74cbe832de23de8ca562c9bdf20c3fd9de1cd95f84f415c3c2d44a8636ff179671ba3b
║  47bb37905a71b880f6a8ecfdf0ab0f3190cc77df89e5227b00e9432979cc01dde2cfd862930cbc9c382c0d8099701dd434b0b2a8dce260cc332f7320a455948a
║  938a6ae2eee577b4aceb9f630b3551c28daa84efdc45073008173cd7d2757a1b04f09fe73cd86c0011af5437fd8abce4ee78d51ca61596f571f83fbc616b2e9f
║  f9f2ea859c7d2ffeb8c86f0afb3d61f0934deab24a98444e0e11eaa88955021df261d11812669221f998d3f504d3acf99bbfa1d60d01fc9570add37977556f6b
║  349198785f313abe7ea910aeb63b5bd1f13741f6505dbf5bb0193baa3ceb09eea084d7e1eb0cdabdba67fc8dbdafaa37e562fa3c6d63cbc48da7a7d8959b2f14
║  41a63ca0b65897d5cb5d40c2de527ca68ec488c6f87c7a994d54b7822bb897f7a247a0b0c6ccf3acfb0492c65413f837350ad1da874d9c1224cefff8d0b915de
║  40bcbf1d389746cb6461d72af14ea8cf0677ab144ef5df9f660855b3beabf483f2876e8ef7f46ad65b3094dd914045b810dbdc87561af6e22b445a1dd2110ca0
║  f16057189f2ab0f6779ae6465ba50c039ae1e9a0aca892bec989441ca7486232d9fb1b12cf53c045285a873be9498c9eb6e0b29d9530c81c95b4c7b74f699d07
║  5c194e42c1bc16e9cfdeadb13c1df3efb4e152b80ffaf58a6264817636c78b320b644f656c9d7d1e9f7f5b590e8fac48a14563830748e8315903045147036d23
║  a920ee5002ea61237ae6327a345a836c5370cd4740f4e94337641d9114d9ed609f904caa3d4a8a58b8bb4ba6ab19644768b812d2d375ca78bf68bd944bab1f83
║  1b3337f8b83321b257c1dc1ede80df90a4059b8281f672f4cbce06fe62a6df128ccc69032ea49764b71fa8f86523b750cbe64d9dd319d8bb38fe4333259a6d38
║  7cd06519a4b5d3cefa4b31c5fc933ac5a0e0f8ecb4780949bf00dc46dd729b3f444b1730c80f0a7d0754e5c098013bdd6868d276604c39a6db987c8b0902c9a8
║  628c9cff19fe74731329bd6a0ed6d27ae477efe6fe36d5367f51d035daa8ea887c2c23285ecbff43160464cebf1c882afd24d2941f22b69cced26c354b40f8ae
║  64f3c0c253636328f00a310a752c0f7f118581a40f9c5ef4b59c3fd0ef6e6d5eb7d5b0b032e3626c6de618b1f8d59c2aa99a1ee714fbec69ce7ce21765017abf
║  5a10108572f87564ff0677766393df1f66b302ab52f7a6a1ab73d9826580ad6ce3a743da8eeb3b772dde4f797b8fca7199c710524d1e44d73945af47d1dcdac8
║  e4db4488ddfe440296d13e238385e3e9677f385a1dd45f28855c1d8542ad7ed7365065ddb409558eb89c27cc924d28a05a0f0f430d23035cbcb7c621d625e2ab
║  3f790513f07dbf7a6efceff7cc457bf453c8ec778b9cb5d89275422bf63629981197e08bb93d0a8ec8ab36b330329b6d573f64e6cf943caa70f916171f51ef8e
║  762edb2e7ed6490cc19649bd4098b0c67b46d683fea273fb6fc436ee137e601a322d8720fb45a66b001527030a2ca981e33116384deb6e2d2d1ed2391a52a138
║  f2b2e7f3925b884d153c8f86f52d9e11f2cb8253354342eb9f913de3447a7447367b875e294328dde49d4f09322cb80565b8c62e7e1be162a811915c19543bb9
║  9ff2bb7ddf1073827040d7dfddc4923997e41a698966afd72de2a92de1c40110a098b9eaf9c3aa959fbadc73b7486cc80367c57ed2c3ad5a66d7ab9feb6df151
║  010ec008247515a626bc61ffc67d29fcc4944a905bd3a93989fc49bedd2e212c45b236886ad17bd92e77e9c11586f6dac6bfabed722d9587963db158c0033b42
║  d3817a2c383426fc15eeada9b51b58e7895ff9cd8b2936b1a9046a1e650365cb07eaf7c43129e63076dea091d9e3d00fd09d8147f927e3550f07758e52ea83b4
║  83120c20b2acffd7419806bcc4daf07213dcd18c017f25e1b3dae4bfb283503e80089cbf6c10c952dd04dfb88bbb384d61b0c5c50235dc463eb564d673bae225
║  68e5b74e4fde338e5a69fd305b9aa6d5f69b4fc5234e16fbf6fe60ccdb0dbb578e830ba0e25915628df995c4af91ffbe291f1af3173597d4b25f5e99c7b9ff16
║  96000f02c7bb93e0ebd285673879fe256e2b63649162e3d361b0ad0b1e2c1eaf4e3509f8c715371f94475d4f1538481326c95f5204a34aa1d851cb9edabc6533
║  f20cc33f6134f9c199f06d1a1ae3730ecf1f57d4cd8719daf9a5a8833a6a270ce046dd983ce2d2bb3b1c4fcd57a67bdbab9f3b316565dd9372af2c3ad262f37b
║  58be33c7e87e14ff5215adeb3ee8194d419d002ac89f79cea7c3e5a6cc78d051f17091ede388f3290bbc875b660b36a851d31a0a5635b8525715a87050b956d0
║  762b1529e78c10b7fe13f0c8d9dfa89b5d1bb76236341bfc93afcf25aff828ac6b9689524c341435fcda79370ca1f404c2f032e98533810f263448458aae834d
║  f41db721c6bf8df7abd4f927a8b6c2152f71aa8e9f0d1b3a747d01fac65ae1b75a95f139ac80745b602a33c4e6f80d38a27878edf8a081c4842363dd4120d01a
║  8f49e1a05dd7185c15f94edc90c15b725de347128c28bc145356c99093dd3118290feada077a5dc0502af5e0212955d19610494b639f1522f9d62a6c5d469813
║  8dbd7e3ddbc611d00fd80b0cce02b9c46ab15164013debc3ec6a068e285e66d6df3ed500da96bf57f1c6a08fd59cc82fe93f8829155d90d8e09f57535c89fa20
║  9590dcafdab51bc124895e5ebae4f3162047e33a8bec49b8ba456676989248d0855eb1cdcdc1b8d048d6ed979471bc40690052157a4124efe29e165e4bcca61d
║  f8b210b5c4611d5e572fdf6500bfceb9d45ae1f91afcfcd6dc3b1e5bf793e7de6d59a96ef246a38faef7bc1d767b0cf20d3caba61ca071665130920ac469ecf3
║  fe2ff4d9c3d7c0c36cce206ba41f82d232b49e74dbe35438c39b0e2a9dfa8efc7d3b7a70b49cd3ca0f37a6867bfc2746cf71b9b5c36c900b96d757394165abcb
║  cfe4849d6ddee8499db166fe1ea64c0477cd4dd8ec160f6c4f824cacfa90d4d2d5af4600d9ddf1fdfbf72a93147962177245d71cb8befdd84b0d0257cc53ad27
║  1b0b9af926a2788c667a46ae7b6b8c22920f5a7680d9164e6a7e44bc64ae35944dbe746a118b30aab830e219b80b58837015cdeacc8241020fe4f44e0311ab75
║  0ce98771367de7f748a21579b70fd26bf1a55662e5f613088ec373a20f2adb5fda05015e412c4c83cd438bb2de564d686058c63e50f39704599ca7af7160b419
║  d9d4ca3938fd42db0e2df6ecc2b3f1bd7e547aa49776648041986b7e448e3a47be2e685de537a9c97ba216010bc630fe24d5b2870bed408a5268321924d2cb56
║  07653b387b8e8f67f3e467c1279f8c14304055118429ee7e514d972de15a3a9e589ce7b2b4dda6030553e57d8c458eb025ec1a6cc8be0c7c748c568dca2c7947
║  3504891824b569394ff578fbd91f2f1c744fb82163d6f9b46ac86832867f74b1d49a957a2cbc38141b4884323427eba33dd3b5abd21aa7c09c661d0d8c080a20
║  d6fbaccbd7b098ea823083abc60a25945e9d05dbbae05c12d198a0acd5329bae3f13557e78041679166bfdcb3a6ba43f9b1053d388038bab96c91145dfc2d8ef
║  e98c10464f62183dfb87b05bf7891269dee51da2c38e892bca3e4c0f1eb1dc266f9037c590f1b7c871d8dbedad9083af4177cf1b60d39cdc5def566456dfa51c
║  99d8e979a5cd7e60829e2e8d9e8e797ffacc47c47d1d2c2a351eed0f6887689f45b6a98445fa2038c9d7e8a1cf2a1a37fd95c007a9352578f8f1b5990c02710b
║  4dd0c295c345decacc4974ba3ee6b5f38d9eccd6235cb6a8b25c71545c58b187f05e1648c8c71974bc6ccafb779b6b850511c96bd42271992f70acb52b4f8a17
║  1fd19b586c6442212bb338656b5164f137e25eebacd0450b348201f45047f4c34848c7d5100ff83dee31453e8d41bdaa01af1bad2e4cc6a8d3e9e8b4efbec73a
║  99b5f910242f555780999dbedde4e504222b4079878ac0dffa0a0c3336404985d2d728747ae1e6f504486173959b9ea5daea2970bfee3a4f5ba4abd1d7e7ebed
║  0000000000000000000000030f192228323640
╚═══ 1 ═══╝
*)
