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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  56d39334ed7af3852ce9014ff6f94ce1891adb2aa93f386b5ce9ca9d9aa6c571df887cbaeb423ea4ffd4fa9833616767888ce6b77f700f51ad6de9f34d5de50c
║
║  7900f4ac015194e69ee8b8b2354dc3067257d9f6fd521a2975711b5cfe3a37324ec777eda6fb36eaf072a77ed47320ffa3af483414d31c4650e269fbfce76288
║  82b02d73d3a3e07dc6136776d9358f9e6c64f43ed3210b2eb3001576cff80f1b504883ea1a382b415a08e4f4deb3fe15d6859d4098e97e40a3dc31ad24132a1b
║  371736a675672e63bbad327fa3ee8725055fde0a2f9c81a7e19fa0beeb56e3aa769662832e9ff01eebde76ffe6f785212be12bdb5a17cae700451a93995b7ed5
║  f5b6d8c9d05bc250d7346ec1ccbb0a0577ef57ca2cdb49119647e53ed4c1b87bba1a8d1c73eae100c278f718db4091ffa3b1e95e5c48ed6c24d875c38a0e34c3
║  ac3ac1c9e567c921f6278158ff9c75685de6936d6a5641c991b0a9bf0082b30802bf97126285bce109e65308e5aef95bbf2c74432ca9580d7af5fe9b44c2161d
║  696881bcf35ef72baecde7b39fde7cbdaf7365144f4a596b7784be908b1b23bc5ea9bd8726fb2929fbf5cd3d8befe29eab862ac05016c36aaf4724554e994442
║  4ac851f31193bf5c60ef16502e76be402bafe6281cf6bdc2cc9b18a6faed3d006c902bf8b07562befe57bc78eefd67f3998dacf29c1babddaa6302b6358729af
║  a1e3b9e41bdd2207a6500436c44cebe3d666a8a347b06808f1ab01b6fdd2709f67e4ba1ecb4210e63f885270c523a056be2f505cb01b8e23f9fae8eb53d337a7
║  fdd7553c5c6582ce48b05fc8877a9b83d079be2d8b612208965771e6b71bc9d59f2a4ebe8d806d966521feadb011159ebdc8e054eb0fa1871e92ce22f8bf5543
║  98ace6eb77de81b132117865242b804e4e17464c57d0aa4eb7270d13bf174706e95d91fd6e938ae2b7bba5fb7c711e043afe60a972e9052667ef189ffa0ccaa1
║  28b57ac2fc61d35b269860fc85ee78648c2a62c93a0ed0a6ad4ab430f45e269f1e26d39b50674e1e53c9de389acedaabe1fc01d07fa781a6efacee3272d537d3
║  c18742e07dcf215e6c6db3eadda9d7e4054c39b85232f697cf6eebe8a31fba208391452738a4b0b49c299fc2a7100bb183e9b905e95e64e2748910cba346982e
║  596c21dd932bf55789d95338c9e5e765cc74504dfc8cb521805a1a9528559a4a91f01c5e3554e47beea0c5c437fc1d507f9ea9f31bd3206663d9336390e996b3
║  4bc1aa44cf21f3adf024935658709366b4a1a7151e5e295f82465e8a1807fa76dac0a94efc266807ac641559817aa7849fa8992231bb2fb55d99357baeb2a981
║  23c928a6a5935d1e1c360832788412351dcabc7c2be7f017cf53f320d0a2c00a098e32e505f05a942adbea68e2e3cce22d98b5b22c25277bcdbefd0dd9526801
║  8ab4aa42107ae3b11b94a278fb6b2d540ebb529f128b870191b9c2afaacd0ba4cc7e1504d54882a95c9eedefc43d93582b8b8c1704f6ff8dbab1a1a35dfa8e25
║  eb08b9e4ca01b54d7815325cf182f21c433f6717f8ba6f19871fedc418d598e76c95dc1461ad6c3eaecd2ccd89bd0fce5944b542a9a7b78bb0d04ff87fb03b2b
║  165ff069f8a7f67cce76423e3f64bbbccd9fcb6b10418bb34a8d35fe9fb26ba78722ae9acecd51d618c53416fbbc08154a95b4ead44a1503ef8837987ca2ad49
║  a36cf93413c4bc0c4dd0e8de27a6cb29194f63c564e90a42ef48c7f05f80ed2313c2b83fd4b448204875f0575b989b329494908a415c90997ee62c1a600abb06
║  c061d94c8e9a97789f309c36563cf843f93ca48af86139199e70246a49e1aa84e93b06dff29ecef005cbc7e2700fc9c91fa5706b8be920d6ca5b485e5ef437ae
║  eeff9ab1ebd678858f5c5b4812c53df7af5fdb6776f436de98ec17dfb29b833edc41af2f84deb4162e1aa08e2f80fea75803e522f69623cbb9049d0a8ae059c9
║  a01fca079d3e3a11dd375ffbba96e0bcad36b95a9b5a4c2fd6017088af703bb5f27cf756d1db975df31431060c51d0420ac1b181b3d429db5ee1fc2b787b395a
║  cdfe1c4c5c85b4d78ef1326ce382ac9cbdfe4616e27ee46576ab6fd09aaa16139035eee102a461bf064f4f91ef286b64db03de64f68b15a35fc2034aad1637ec
║  fa5817f7479df23d5e22dd66b40afa1ddce7c1e055d5aea51f24363992cc6e7a44004eea54ba64b17deb1e8754ce9b7cb4d0bf60e5464552d4c2fc9a7dbb61b3
║  93e8b25a67e6fcfb8b32af44ed64602b92a3d7b1c100c42f67ce7069474275e624b7d27a5236d186d94a693062555c441dd33e5e6397d2b8fda92aeeef77e97c
║  42e0aefc6e405cefdf2cdb4113e37c46b7d816b18b880d221a0338d815be3b746422fd267ba8c6d358e2c6c9eda2e036b23246802ce0f25d19d209605574d0b1
║  c0415140ac451946babb0a5e0187eaf0ab648d72d8395a0ac7122a4f100acaf547c1f88f9332c0a0182353b22afcd1eb0670e938453e041c2be3f9729914e42d
║  91f8eb8dc96a2de512251fb1d22a5db000819616a5506e6a8327f7498cdcc2569f0c8ab0ba982c349aade1d3c5a9a84098da7684996163c8d4158ef9f6f1ccfc
║  de48409dd25d7f358b7c6fa5b9322b26014e6684a009c8394df800e838bf813d5414b5d21536ff30e3271c42eabd1e62a6f292c2fde1fbaafe8608472432398e
║  f4614fe93f18316c6800ae7478f7b9b810a6401c757cb8f2170573a9fae0da7d2e454698e93df4fbcc119b6ba7656b43cbbee863adb211475eac18a212fb31b9
║  15c87026e7e53f06b66ed2ac13ac96e417b52c1deef954a6bcab30daacdff7101eb8535776eb7a47c4d427b732f6757c0113192f7ba527aa63855138a33d1622
║  c0cafff754792ee829abf8e33359916cb552f3a2397a861797c2009e55d3dc8fe9284b51a2e39432a870e9b36d7aae61edbd6d012d64ec1686b9c804bb95c0d3
║  833f3437c222e007d28dc91adcf8c6726193b9a2b8644bb50bd36d5ac9c1bb77f895dec0522cc8e48d35d543cb91c3c32d78478da1090c713b4860f957b6acc4
║  da4e38b16306ebe3a8b1512d6d4bfd0cbe34f37e8d33374be55e71f6bded285e2157b1740b56b9077078162f427df45ebc85351300fe5427cb3d7f7164b1da49
║  df0b929a120ffa7b80ff7c3a5146c17ed0080cd8253ea20a2567f093e599429f843f1f4c49fc785a7cee034e16afd327d129329d71e78d67c8c9dbd5d139e4a3
║  2f5c82a819d20eb9db1fa06de795b8afb459b5452ccda2e6e89ac19a533ac4ac6438c81ca674e240e1a965445e4e1c0be4c24d7a383fad1f03a91ddb2f8bc316
║  b603ce6fe7d71bd2b6cd3b9c3d1a13cf1cbb67026f01274a5ae3bc8c6d43db0446f02a6990d91cdba75b0122b8c684b58d5e61539e195fc4a5491dfb4862c34b
║  da1ae1b407b47f1771b3253cf9c6bdc3ffce02ada8e7ee157a6e71fbd39339d4e2ed99ad2219942b6c127e682901190c32aed3abe0d016786990cb963f039e1a
║  75a5260f5d1547a746191b62481a19bfc5c24c05ba1a4211be3e4838d40a4e333d25afd50a1faff14644385bc4fdf5af30bccc4d5f7f40bb2809ef7cc5c59135
║  79d1949abc2ff892dfe9eeec5508dbcab95e5644d50a3d1a84059b29a4b3624b9d33a21842b65ad5d5a44d825df7c1bf7dcca02cebe7d90657102da39ef0d7d3
║  4056683c66ab12613f00c14e16b34724395c9d7099c6c35e50a064b6257aac2deea54c324a4a8d246a37d571a44d598784ca3abfeb4625c3cc9b070f1bd908c8
║  9b1ca1f46dcce86281a99b34a578e6640c600815db9d3973f1af7aae2f68b6d7ddb9e6ae87a853fcb8f2f88c0ab73037cf6806985a2a17d97dcf1ce350444911
║  092f7a45814975fb34e0ea295d024087a671a302ae44164b1d4100b9244e5d6cc99c466556aedbb4b9c15698aacf5a50dbd099c59e3c96d578f29124e98a1e03
║  178f404dfcfda96b077bcb8a3cd3e7c257cdbc9af6d39887f1d703d0ae5e7d076ade58a970ca91bcadb5c2ccd55c0e8849d1c843327f5940ad587281dd31f4b7
║  c0a04f8b72eed41d8980e360dae70149d27ead984bb4684b1413311e57f409c46f3944a0584eed13339116d904a5d1223b6ba0bd176acbc01959215acda82406
║  8e5d3451789c3f439dab0b3a9453d11d4ec7e09af25252a51cc66d59a289a37c89ac37d8d076308c41e77d42dbb08fa9f2e7ea40c0103a6d6654ba73573e9ab0
║  79bb692b10e2407cd72c2d4e4ac50c5387518e7b9971686af1263df72e297e9b30760814d12ed510050240f93e94e5053024eef9af0b62fdc96bea19ef6626b1
║  1771942e1d85ccc8f6a4c03c9f5ad6accae7a2490ded732358b40ad4f0d97da4791ce275d4328e88c187a27a3aca1f7d601343132b28661975e57bfd241c831e
║  d0249519ab2b84dc04099d06cf9f20b4ee15a232d57cc6c89293cb5dc2797495e422bbc33fc6fc8ae70c8af2ce3521bc0df53e81548d1eafd7c4279758996258
║  1f07425993b5346afcc7acce340af3475ba4e272a08cb75c7ab4bd5df95281430c1e28ab03b89b369110657c71b4a4b02b8d9e805cca36b144a2d115ad95f966
║  95515bd15ce79a53112bdda2d8b65561caa5f54ac60e757fba9b571c603b578811bc350c829e02a65b3f9758653e56c98a23b7e7eb26999bda6989a15e445e9e
║  1c9420abcfe78d15cc381fcd3b811d5196971d3c86defdfc050e7999a6bdf481a77da7bf55f37c795abd75acfbd1f0cfe7f39862a1451dcd80399951aa2387ee
║  809476b87235d072ca31e4882acd2592363c03b27cfb0a4b0aa28fa08e4a68c245aff3bdb82d60b710bbeae7d4bfac9e44afe7362debee938af86e2d23c99ded
║  ee71681383c80c17f012fea31df1cfdf0b9818d4b6a1b6823b9b6d647f807921f9cbbba8c828ffa763e94d996213de9dd932f6cfcfbab29e601e90d5e168dbe4
║  abf397e814bd380b62d1b69a068b60f9c38fac6767fb819d74143c0860073b57242cb0b4f3dd92cd504fd9b0c2fb1af9f58715453750c502c9162d3ba864dcf7
║  2cb8fe082d07571848b99bfbf80a679ed3509a3d9178316677a8c692ce1ebb8ef4796660572f683d382a44b519b32faf251d9d7535c5fd3acae46d1f44ec9562
║  5814a4aaf847dd202550ec17ada84f385fa2c3898d0889569233258089e76f2b8707cf8add1eec0f8d1d6b8fd5ab13ae7252ed8d07b624a538580c4d4f3d449c
║  f155e1cbc943d20b6c7eaec69d5f630a3cbc51e9af94f97a6ff4378aad2115b3022099474d1b546f977f853eea6d916b1c2e96ef8f4b6e413a0177ae6be624e6
║  353422614fc130752b7b441c712c1a536ead7d4812ea73defc4ad1db512b248d266045f2e0c674e78b5477873d8b48a0a837a96088b3488186e8c448a7ccd7b1
║  ccc1e8e269bf3bdb465c21c84b2b66d758e53cb36f23fd2c44bc13aeaf935efc373d5e5d029db3ad32cb23389706db4e5806ee3400e9f1aef7268b804f79df64
║  da4576dbde6d3ac0b0a6a4821892716ff1192c8ab6e1af64921b5ac55a9762f457d3f11b4fc88209c4c3258679281eb42c45d9b94a7f0f14849ed308505eaa92
║  ff1f798c6657eec98a59edb6beb6a1ea24b30babcb067da66b018f8dbbdf387908ae5799935dc4406ec73f8b837a88fa603ccd82068f47d6bbd0f4ac7a9d24d4
║  38af5714936844a237ad483be9d39910bed28d87d6182d507e8a453cfb3d849d1af6fc580d51aaeb4c8b4c6f5c80dd194c3077c0703a9037fbddc308dd70270a
║  082c3d844ed8e8673df0d5538ac0944375dbc82479b3401dea137cf4e29c61b5eb78bb5134bb884e6651d4e5ad21f24c10c9e9df2d055d326009bf2c79a152e5
║  8a54f8dd50450340aa8d7af520324b0d05ff8a85c34d234abc66b7525310e207fde1b5fa55e670bb8ea569538485f7f7db3f78876e098631bb18b1da7918afdb
║  2fca538140e45aa12cee5098e6d82528ac72491152234326f7957d48d0d314c7b0312aa7259828dc3243531ac8e330716a33247bb07e8d61a5c6528f09cb2430
║  83b52deca262f0a04eb329120d231565afb2d4a6434eb5b8aa173a7bba17507b74911436c0614d05fe5e5659ef5d2733ba82e602741d4e0b6d67a49f9e52fe9b
║  80487e9f249fb0c5124a98ab7cc70946acddf6ee736da3677f165c647da5c58883356f27860f4cc3bc3d09dbcacc931dcef7d80a649735d17d8be8fc5a269973
║  524c1e293d9e116403aa51d246ca231ee65e0641f0ae4c73324c0c6aeaae2bbcff8c67d279a659cdc08b4020c92b2f814d4b40364ae46739db12134041c31ef0
║  b27172181e783669de688659179d6bb7a01924e1edaf5e07e1a7a99a1debd4c4818932e15a6d9b22af6509fffb8269fc2f26fb22f1ceae8a30e176800a19e879
║  d73350303a051054d234f582347b15479dde4dd712c866688d0cf4803b90eb5afaa09c7ed99ed24e12dc6630f7e8512a54a10d7cd16a7ae3605588c98035406e
║  10f10407103a3e5a7dc61387c50a191e69a6c3c9ce082d3e428182a9b8b9d4f0f30b4652bdeffe2a2e6ca5c3dfe1f920383c67cccde700000000000000000000
║  0000000000000000000000020a0d1521272f36
╚═══ 1 ═══╝
*)
