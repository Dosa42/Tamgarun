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
