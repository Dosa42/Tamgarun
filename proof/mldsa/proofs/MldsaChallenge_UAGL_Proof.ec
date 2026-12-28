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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  90a32fc296adb0e469bf3fae40b0bbbf949db56c438c2f3d52659ed01ee32c3b17932a912c652abc4618b8f21ad1f15e231b9c14dfe974d1c32ae21e2f2e520c
║
║  ebffc547fa990ad9e990c8f53daa72d3bbc8746b68a4615bbe3e0010c915dd4402c5bbb8fc0e4f54c547f5767bc7b2e3d8fe588f21e4ba68ca9a36adea4ba0aa
║  f284eb194fe907dd9598a7196134931b78d67b49a7817848c8e1b31d56f681bfb7e81d24a21a97f399829dacdef424048209599043a667fdca61e2674a77aabf
║  6644308c419eb4147f981372c58d7ca49c08448e882c4de4cc9150b2d377d1cd317e7f1b857807c4ab41042bc6fa4ebd4b76c04c7b49b43d5fa7b0153280754c
║  1c094fc6fe13612d53cb43b0d8cea6d656e5042be5b51e1a205dfaecb66dd0d338512ab4c866d80dbea0a9516264ba1a1877d5252e826ac965f3f624c86594a7
║  b2f5e9a98c34d35a7bbada55694af3daddb6f0017913b466f198cfaadf598716ce854dd12044a157e4a5cc8015659baac4d97d332235518177f39eaad7c62dfa
║  5e59dce9311fc276bb94f6ccde42e1a1894a14c81fc28b98557ddf37ccd6229459c70e80e8228eda6163b24be4c885473ea0353252485f8903a59ba1d56be58f
║  4b8a9d66737d808774089a06239c89229e2ff3016d2826c807ff3f94771585efee09de6181fea1f5a2ffe14863f41321f68a8b019d2264dc8bea7e32d752f309
║  b1fc029c6c5bafc31a11571c4f29ac4da1931b9b37f1532eb642087640535304067fe7398ba7e098dc5be95a6db5544e20853a92f1c41ee3c691c84ab69b04e0
║  a8cdb5618a5fb37034776e6377d9a44af8face95a8306f05337137e0ff22f783ec0c21848e4e7aae5494a39f2b83d7949a1ef11c3bec67709627d4fba9c13ee9
║  52da150725f2ab835190a4567d11d8a3deff030f56b681cd5479d0fd48b77987c9e90eeceffe0ee296399ca06afe7cc3ec9c69f9838d437244bb30e6c1df627c
║  e53947f175036fe61b5bfb1b9147364d6bdf47e5a0c1e388f2fa19d782645448560d883d23186216490c88ab55fded2ea0fe510e57a1ddc9769a7dfa2662cce2
║  d5444c6e8d23109b6a4a4814f567793093469e9e7f3f931adcc09c4f33f9d1dcfa219ea31c1474282000a9b29eaf2c7186bac754e31fe8d2399d9ad183062a28
║  6bfab24b26b4f103810620e80fc78c776427f9f382641cef5f5261e62d22c06c6abffce9dd21af148bdd373082ce3b97fc3972b354613e1ea1b75a863a85e2ad
║  87a529f5ec1ced386b54f7b341ef631d0044234d2b37dd5e0f67ec1a512fc9efb7c73fdcbf54deede12c218bd38cf51170af3dccc3000117ed75d9d459e95ce2
║  c408f257b977694d2b6006eb122edc62bf961f6813a307a7839cd8a61d39f6173aec4708885ee5221038906651181da272e6fd9ffc14813ac8be4ce1829d0bbf
║  d41ee0ae03173bf1e96ffa59fe9e8cae699a6fcc8c62e3f4fcac6553f01a4964b5e363ceef02c88bc5e8472bd85a6d42fc0c6c41ba411b716dc1b3cf2eda8578
║  e29387fa09f57fbe042b9116052ffcbfce410bac95dd43dadcce1fe75afd694b1bfe758fb00fda1a2003830d7fcd2c91cb41daca022e3cfc795d117ee6d171f4
║  6d305dcdf278e701126e398e712213805d14dee45e45337d94cde8df50786a87c507349dc4c26550e6e596592387877f211bcbe22f4fec68e62bee4e368401b3
║  504ce869abbb3039cd7081ab64c3c672323fe6a84002d8a2b3099844a7e9cb5242d964a682d51a9777fc03422512eb4ff539e0081bbf95b38f2bd908563308ed
║  28600b461f50b9f3adfd6f6332064d5a7536912413ee21f36cf970e3b81e9781d5dbf55a7debb4e78c19ae32e7b86a6908038ac880f4682f1b011dfc382de0ba
║  d3f7641ad457e43516271376ab020212741a68b45c8d99555b8a0d54f36e2ef94a24eabb7b724a449acfc4e78fe791f177197e98f1b4c7242011774990c23697
║  7c85be9a876af05fc0107d82fc4169134994bf246dd1a44ad645a13df958909bd4dfa1e6ab9367f9755773479d1c79693834414d0b75b9ee2c4522eca0ce5240
║  a84f581aa84aea7af65020bf5362d337193ac80cbeb6ee8d61c0f2a4c03d7544bbd12731e51f641810828e7064496afe8d316b690518eaec1e6d4699ff15cb0a
║  b23429aa343a8aafc25d0db793ff545d9433655d8a7d78e05b26a55e88dd446d8b426c7ca76e632801f48c07abbd8b6927a107de0fc163f4d1a865bcf7a91a2e
║  a8fc3ad43bf26a25730fa2cf8fb3c9dc5141c4dfb8b6c5bddce315f40ab6a3f7384d6176742c7c83aaf3479608778a1678c8a5e0052df825fd7793e32011d142
║  c87639eb7ca05e90e10c1c6aef8bb4f4310d3c9ad78108180d6e98c505d8b6c291e8fa74288570c3524417081fa430e61dc2627eadf6a9728c19b6442d0c0aba
║  a03915d4be2cc75a7ea8c4c01099af24fe4b15ac91752ede9c9aa2affd785a8f773ee92ad659dd852fe48ff5b28864c72dbd71153b30233fa9eb4587bf111b64
║  fae30f13da2dccad46a6b21a7a5f17cb64909b509df023dbc27bb01968c14fbf584026280eaa773ed40b6e2588c2440254eebcc43f3c62a845e6eddc07861953
║  b8d96f7f104e62e13e56e98cd566e1ccfda9158d91c9c809a5f40de78c85547258af3f263ccc902a694a4557141467e58d0562c18f8f227ff046ce45852db97d
║  423d721c718d67e7ea9c12187795a08eb56bc780864e5c81573936150df41365d257245c1774759426b25be5c5d3562fe0fd0cc5ac01cc1826b6a6f146f9b673
║  7b542a29612809f8c5e3107e23117a8d0d22fea4035579bfde313ca480c94c8ed3ab86db320af3f49cae74bdce31509fd734625c1cd57d8215d5583aa6dac6f1
║  8ceda087591b11c9f14d04755480ac2339e4a98b0d5caace52160e7c8c0d84cccc3e092d97ef9225d876b062e2634532b3e214090cf5d2347443e7baef398aa5
║  30eaf57fd9a057f3e9135adc4e935e9b2ecd6d9c8a99a63442d77c172e92a2fc701fd3404a1edd0be75a55fd551d0a8dab7bfdb83f9da09e18b7863a7ca6b2ca
║  56afb951ac02aab3e1d7331fee3080f616b64cdb9371a158a0042ccf82846063e48bf90e41e159d1d8928a8877625313b3324e4872c8180f4b5e89874eaa286e
║  a3a076782e4588b9d0c84ffb55f1473f6b328b8553901ebfab1431bd8b0f549df61391620505255874c350a54dde76a9e0604ad1b06a166f749eb090daadd50c
║  e5a2e2ed699e8c116c53bb33edd557f8f11f05eb6e2e2ffe0b9ad722827e76f5886b41b9eaa9d5ebd7f77162a37b62ab35c0c138c7118ccd830f78aa69ed2011
║  60dffeb6aa947bb8fa8644307288ce935ab1c0164db1e981e9298abc0fc95fe3ceb00c4587e9e885bf4bae09af751be9f6a6029b83113894364be96af4cdd872
║  8885bd23e139aba8f5a1deb4234102a8787d5d1de1bc445bb5617e96fabbbde0d0dc084569a763ab0d1458b4dff61c94a57cd2574a4f4d8a712f28a050fccb5d
║  15bee734d4708905debe212f719a75437a3fe2049f9a7c76aaa7abae97d484d24d0759597d99aea8231c11c2f8c5b4df7ccf1440af3f639a37172e7976b40411
║  d887998361a36dbb475261e823ddd59662098680f2e8e112991f6731bd179249061954919d20c8b01de8d8de448ff53c381cc722b7b63010597cb0fbbbc593e6
║  4433fc56d5d2484970d47e11b1c93fc3452508ef2af1bf5550fbac7ec113d405fc536a904bb5003d909c81920cd7213c1c8f49b1ffb664ca2cbe9d23a30e8e62
║  78abb84825ff795c7a837c7a2e5b431cf282311b4e6b005a4d9b2e63c2ede3de490c661b92a0707388e04e6156b2c25bffa55abc7e56519ba73a443836aa255b
║  fc1f0778100601b7c040e9c154e7c61857c8c5a05ce2401c49a80f3892771d73576ae129263dada78baedf6d02a608a2c55a11d33318b53d7e1fc9b8ad1eeed2
║  8adf9f5dd966cfd1e0973545f729c6ed555b2a71b65d3f7248136ee2cdef1e6ef2654d1b75876d07794d68743e1d77e6c33cf37c4485b9965155d9d2fb84de7a
║  3eb211afc7b7b24f78a5d6e344c2a8e7a57d6094cd46372be7afdb204a3d4c187bd8cf65d0e700bc64453b245ca814ee0be9483f316cfa7cdbb4c4642cbe2377
║  89188181ba6a6d4c4f4cfd8635b16680518f34b33419b95944337d9be257ce53480263386d13a85ad7a6acee3baa8d67c143dffd313d5deceeb9f9e3ed410474
║  f0730c87fdd50ead46909313f09f60789fd36e751d040b09551663bac0188e1483930993953cfe176b27c74c4b4b139a6aebdfc2d9c6a796b96a59666493a838
║  c7f9c34b0c8b67effbd446ffdf3e26baea8e0658398419ae36bfe6afdee1acd7181447fd9e0c024f1a460c2f14dd836160d85e876e4676eb1f6f96536a186bb2
║  1eab020103b37311c2fe51a41f034c9e33861e318ba1c1f7853323cf39df197630880e6ca773a1ce91f1a7be2fcdb107cfd49aa6809cb020c1cc833f02376ea5
║  01487c16c688437d1cfd70e399dca3d422d308a7ff80604549f66ecd697f0756299a910f60760331e57ea7435e77fd4933d92ccf0567cb5cc363efb07b65ada8
║  70fa7b0bc9422074d4ebbdcec08eece81706dd147e598379de153591ce729bea23c9e5d726eab5176f65cf81cdeded9b82f55b9e85445ac4d6328efe19f9e89d
║  44107a08d81230755f3ad24957f436a7cc81354bf48359b0f5b58c4211d136700948fdeb13275e1680641a42b306bf4d3f86433befa4cc0e206784c66a0118ef
║  eb1b086beb40c800731587e2011676862677e74a29729782d9bd602ffa4a67e0a34a99327da640b4840715b50d0fa528bdb709266775dc51592d1e4c4a847fc1
║  cf7d6f60331c5df9ca0c6d2263b69eedaac29776db2b4f2beba8a5cd6239527e8f097aaec0b2669a335ae7f188d4bb7d2de9d0fd0ca2bfb30a138d21d93f867f
║  705d9733f4a6e17297f81bc007dc92443f6399b11d5b1955f34f894745c5fef2c143208e78d8186a6b8ca6895249ce0e348e9e3b23c5e24886fd4573d7b263fd
║  85ce32788773db21a4f34c5e0d4024c526d0d67f37015c3458ff86c69b2a593d71b9ddff78024f9ecc88b7a7902eb268d4285ee81cb87263d4198632b00e2637
║  744211cad603a7eab14fc061247ca48f0233055f38064abed3ab606eb23576a787ea6551c7c402855c6126fbd2980f64ea6294264920400e41e15d587c62dde5
║  463fed9a6dd51d2d6f2410f3e1912dbb338d8de30470fdb54ec9079c44b6d6c8fd5574ea2ee84e715b7cfe06a68e64b5fe455f36f2c7088afc3d090090cbca12
║  3f5642d36957577c89faecd687f2aa7a9127757660817840a5c58db744a024b0e02ee3de15a08ba339b53df82710ffb012c27eb7444307dff6caf37a86ffca51
║  144427b48b188753343c134baff790ef402586eeb99d5f054daf21dbe6cded1daf18992286afa4f84a533cce1e6e1dd8d35c70bb88feb245a0a57ca305e51a65
║  2d804c512e5c12d96fd5f535a16138a8848a072d35241159f95464ef5166ac1aa1c2d7b6918fc62292c10ecb1a8aa1f34bd3360cf84b6c6d7ae4d1f0efa33f25
║  88542e36d73020bc092e8fb55dfb30aa4c72365c28fc33cba6223facd043595d1d2238fe281fddc6a4e37bf5a7d1860b78147c55d0cf3ef4a0fa447d690a0b36
║  7dbc86beb61979e513402d070d95984df445a15426b429bddfb640a1bd5f40239475c310d2aec5ac717c61416b4a30a8d5ce803feaa0bc561921a74c5718c485
║  eeefccf202a33cbcf0858716f88f2e0297d9f8c5e4465e4ca51835a374b57811f60f29f025554b976b0f82c846b0f91e22d51afc90dd0754b4295a4ee72c1c3a
║  8f6b2841f26ee4a851eab10bc3d5e3b18aab76e9b9427532c57350446b7a3152ae55f8db2817b4dda4d5dc65bc6712790b3a663184c9a4b77fb55a97acb9ad1e
║  ca0cc1e949ca1aaf5e3e48dcf417ff5bf8ffd40997ffda5274a7747bbf6e9e3278979c697d4617dd5904c0cce91026d11ad151c3d189c52e3986689a86931853
║  530ba7f93a9191006f66db481ff3c5d345cb9c17da7f6120e9bd4e2dea6d53ebd0d77ca49373d8c43535916829cdb1816487d281287a14b2cfc10fc450312bcb
║  aa22d1b5a24ddaf5b248152c11271214b489ba01786a8cb479ce241f4834f2447f6eaefef701564205839a2fe2463063bdbdd265fad860be5da2d92c27a092f1
║  e29730472f24ecfd80c5aa61c4b336ae709b2facc8c744be880051fe7a36778f96bdfcd368d7f231988eefd2055a1f2ca93078a84c2e06a77d2165c090aac00b
║  f67e5d5e321292e4508f8f02aa17fd45a4dd089416f956b7c50c3e81e9ac1e4ffa552604e0ccc1dfcc99f92edba4da261413ab65fdcf6d250dedd884e67fcd7f
║  b3435f990ac6ca0ddf5097368ffd05e46cfc0f2444bb94109c75e518067ccb8b300e67d3c31c76147d82ea31482cba07f69ae7fed143be5b666cf66982cb1e02
║  0c3843909699bc113f41575d859195bbbee6090dacb2c0d8e4e7e9f6fb0f325d606976949efd0eb0bfc84562636e9899bae7eb282d304e69b6babeedf63795bc
║  000000000000000000000007121d262a333d40
╚═══ 1 ═══╝
*)
