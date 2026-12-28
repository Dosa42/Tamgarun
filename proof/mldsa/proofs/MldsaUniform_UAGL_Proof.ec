(*
UAGL ─ MldsaUniform_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* poly_uniform and poly_uniform_eta of ML-DSA-87 and ML-DSA-65 against
   RejNTTPoly and RejBoundedPoly (FIPS 204, Algorithms 30 and 31).

   blk r d g      a block of r stream bytes holds d groups of g
   fuelT          the least number of blocks with 256 accepted values
   rk             the blocks still to be read, as a function of the Keccak state
                  and of the number of accepted values: the loop variant
   rgv            the first n = min(256, |L|) values of L are at a
   *_87, *_65     the array at a is the polynomial of the specification,
                  coefficients in range, memory frame, bounds, termination     *)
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
require import MldsaStream_UAGL_Proof MldsaRej_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Blocks and groups                                                          *)

op blk (r d : int) (g : (int -> W8.t) -> int -> int list) =
  forall (f f' : int -> W8.t) b n k, 0 <= b => 0 <= k < d * n =>
    (forall i, 0 <= i < r * n => f i = f' (r * b + i)) => g f k = g f' (d * b + k).

lemma blkU : blk 168 56 gU.
proof.
move=> f f' b n k hb hk e; rewrite /gU /cu !e 1..3:/#.
have ->: 168 * b = 3 * (56 * b) by ring.
by rewrite !mulzDr !addzA.
qed.

lemma blkE h : blk 136 136 (gE h).
proof. by move=> f f' b n k hb hk e; rewrite /gE e. qed.

lemma acc_blk r d g f f' b n : blk r d g => 0 <= d => 0 <= b => 0 <= n =>
  (forall i, 0 <= i < r * n => f i = f' (r * b + i)) =>
  acc (g f') (d * (b + n)) = acc (g f') (d * b) ++ acc (g f) (d * n).
proof.
move=> hg hd hb hn e; rewrite mulzDr acc_cat 1:/#; first by apply mulr_ge0.
by congr; apply acc_ext => k hk /=; rewrite (hg f f' b n k).
qed.

(* ------------------------------------------------------------------------- *)
(* The remaining stream                                                       *)

lemma st_i_add A a b : 0 <= a => 0 <= b => st_i (st_i A a) b = st_i A (a + b).
proof.
move=> ha; elim: b => [| b hb ih]; first by rewrite /st_i iter0.
by rewrite /st_i iterS // addzA iterS 1:/#; move: ih; rewrite /st_i => ->.
qed.

op ys (r : int) (L : state) (i : int) : W8.t = stb (st_i L (i %/ r)) (i %% r).

lemma ysE r A b i : 0 < r => 0 <= b => 0 <= i => ys r (st_i A (b + 1)) i = xb r A (r * b + i).
proof.
move=> hr hb hi; rewrite /ys /xb st_i_add 1,2:/# (mulzC r) divzMDl 1:/# modzMDl.
by congr; congr; ring.
qed.

op fuelT (r d : int) (g : (int -> W8.t) -> int -> int list) (A : state) (t : int) =
     0 <= t /\ 256 <= size (acc (g (xb r A)) (d * t))
  /\ forall b, 0 <= b < t => size (acc (g (xb r A)) (d * b)) < 256.

lemma fuel_ex r d g A : 0 < d => (exists t, 0 <= t /\ 256 <= size (acc (g (xb r A)) t)) =>
  exists t, fuelT r d g A t.
proof.
move=> hd [t [ht h]]; pose P := fun b => 256 <= size (acc (g (xb r A)) (d * b)).
have hP: P (idfun t) by rewrite /P /idfun /=; have := acc_mono (g (xb r A)) t (d * t) _; smt().
have [h1 [h2 h3]] := argminP_r idfun P t ht hP.
by exists (argmin idfun P); rewrite /fuelT h1 /=; split; [exact h2 | move=> b /h3; rewrite /P /idfun /#].
qed.

op rk (r d : int) (g : (int -> W8.t) -> int -> int list) (L : state) (c : int) : int =
  argmin idfun (fun n => 256 <= c + size (acc (g (ys r L)) (d * n))).

lemma rkE r d g A t b : blk r d g => 0 < r => 0 < d => fuelT r d g A t => 0 <= b <= t =>
  rk r d g (st_i A (b + 1)) (min 256 (size (acc (g (xb r A)) (d * b)))) = t - b.
proof.
move=> hg hr hd [ht [h1 h2]] hb.
have hs: forall n, 0 <= n => size (acc (g (xb r A)) (d * (b + n)))
    = size (acc (g (xb r A)) (d * b)) + size (acc (g (ys r (st_i A (b + 1)))) (d * n)).
+ move=> n hn; rewrite (acc_blk r d g (ys r (st_i A (b + 1)))) ?size_cat //; 1,2: smt().
  by move=> i hi; rewrite ysE // /#.
rewrite /rk (argmin_eq idfun _ (t - b)) //; first by smt().
+ by rewrite /idfun /=; have := hs (t - b) _; smt(size_ge0).
by move=> j hj; rewrite /idfun /=; have := hs j _; [smt() | have := h2 (b + j) _; smt(size_ge0)].
qed.

(* ------------------------------------------------------------------------- *)
(* The accepted values at a                                                   *)

op [opaque] rgv (m : global_mem_t) (a : int) (L : int list) (n : int) =
  n = min 256 (size L) /\ forall i, 0 <= i < n => loadW32 m (a + 4 * i) = W32.of_int (nth 0 L i).

lemma rgv_n m a L n : rgv m a L n => n = min 256 (size L) /\ 0 <= n <= 256.
proof. by rewrite /rgv; smt(size_ge0). qed.

lemma rgv0 m a : rgv m a [] 0.
proof. by rewrite /rgv /= /#. qed.

lemma rgv_ext m m' a L n : rgv m a L n => (forall x, a <= x < a + 1024 => m'.[x] = m.[x]) => rgv m' a L n.
proof.
rewrite /rgv => -[hn h] e; split => // i hi; rewrite -h //.
by apply loadW32_ext => x hx; apply e; smt(size_ge0).
qed.

lemma rgv_reg m m' a L L' n n' : rgv m a L n => n < 256 => reg m m' (a + 4 * n) L' (256 - n) n' =>
  rgv m' a (L ++ L') (n + n').
proof.
rewrite /rgv => -[hn h] hlt hr; have [h0 h1] := reg_n _ _ _ _ _ _ hr; have hf := reg_fr _ _ _ _ _ _ hr.
have hs: size L = n by smt().
split; first by rewrite size_cat /#.
move=> i hi; rewrite nth_cat hs; case: (i < n) => hin.
+ rewrite -h 1:/#; apply loadW32_ext => x hx; rewrite hf //; smt(size_ge0).
rewrite -(reg_get _ _ _ _ _ _ (i - n) hr) 1:/#; congr; ring.
qed.

(* two prefixes of the accepted values with 256 elements agree                *)
lemma acc_nth2 g a b i : 0 <= a => 0 <= b => 256 <= size (acc g a) => 256 <= size (acc g b) => 0 <= i < 256 =>
  nth 0 (acc g a) i = nth 0 (acc g b) i.
proof.
move=> ha hb h1 h2 hi; case: (a <= b) => hab.
+ by rewrite (acc_nth g a b) // /#.
by rewrite (acc_nth g b a) // /#.
qed.

lemma fuel_lt r d g A t b : fuelT r d g A t => 0 <= d => 0 <= b =>
  size (acc (g (xb r A)) (d * b)) < 256 => b < t.
proof.
move=> [ht [h1 _]] hd hb h; case: (b < t) => // hbt.
have := acc_mono (g (xb r A)) (d * t) (d * b) _; last by smt().
by split; [apply mulr_ge0 | move=> _; apply ler_wpmul2l => // /#].
qed.

(* the variant decreases by one per block                                     *)
lemma rk_step r d g A t b n n' : blk r d g => 0 < r => 0 < d => fuelT r d g A t => 0 <= b =>
  n = min 256 (size (acc (g (xb r A)) (d * b))) => n < 256 =>
  n' = min 256 (size (acc (g (xb r A)) (d * (b + 1)))) =>
  0 < rk r d g (st_i A (b + 1)) n /\ rk r d g (st_i A (b + 2)) n' < rk r d g (st_i A (b + 1)) n.
proof.
move=> hg hr hd ht hb -> hn ->; have hbt := fuel_lt r d g A t b ht _ hb _; 1,2: smt().
by rewrite (rkE r d g A t b) // 1:/# (rkE r d g A t (b + 1)) // /#.
qed.

(* ------------------------------------------------------------------------- *)
(* poly_uniform                                                               *)

lemma lea32v (p i : W64.t) : to_uint p + 1024 <= 18446744073709551616 => to_uint i < 256 =>
  to_uint (u_lea32 p i) = to_uint p + 4 * to_uint i.
proof.
move=> hp hi; have h0 := W64.to_uint_cmp i.
by have := addr32g p i _; [smt() | rewrite /u_addr32 /u_lea32].
qed.

(* the output stream copied into a buffer: the first n bytes                  *)
op filled (m : global_mem_t) (b r : int) (A : state) (n : int) =
  forall i, 0 <= i < n => bat m b i = xb r A i.

lemma filledS m m' s b r A k : filled m b r A (r * k) => 0 <= k =>
  disjN s 200 (b + r * k) r => disjN s 200 b (r * k) =>
  (forall i, 0 <= i < r => bat m' (b + r * k) i = xb r A (r * k + i)) =>
  fr2 m m' s 200 (b + r * k) r => filled m' b r A (r * (k + 1)).
proof.
move=> h hk hd1 hd2 hn hf i; have ->: r * (k + 1) = r * k + r by ring.
move=> hi; case: (i < r * k) => hik.
+ by rewrite -h 1:/# /bat /loadW8 hf //; move: hd2; rewrite /disjN /#.
have e1: b + r * k + (i - r * k) = b + i by ring.
have e2: r * k + (i - r * k) = i by ring.
by have := hn (i - r * k) _; [smt() | rewrite /bat e1 e2].
qed.

lemma mulr_at (i : W64.t) (c n : int) : 0 < c <= 1024 => to_uint i <= n => n <= 1024 =>
  to_uint (u_mul i (W64.of_int c)) = c * to_uint i.
proof.
move=> hc hi hn; have h0 := W64.to_uint_cmp i.
have ho: to_uint i * c <= 1024 * 1024 by apply ler_pmul => // /#.
by rewrite /u_mul W64.to_uintM_small small_of 1,3:/# // /#.
qed.

lemma lea8_add (p x : W64.t) : to_uint p + to_uint x < 18446744073709551616 =>
  to_uint (u_lea8 p x) = to_uint p + to_uint x.
proof. by move=> h; rewrite /u_lea8 W64.to_uintD_small. qed.

lemma fill_first m m' a buf r d g A k n : blk r d g => 0 <= d => 0 <= k => filled m buf r A (r * k) =>
  reg m m' a (acc (g (bat m buf)) (d * k)) 256 n => rgv m' a (acc (g (xb r A)) (d * k)) n.
proof.
move=> hg hd hk hf hr; have := acc_blk r d g (bat m buf) (xb r A) 0 k hg hd _ hk _ => //.
rewrite /= acc0 cat0s => ->.
by have := rgv_reg m m' a [] (acc (g (bat m buf)) (d * k)) 0 n (rgv0 m a); rewrite cat0s /=; apply.
qed.

lemma fill_next m m1 m2 a buf r d g A b n n' : blk r d g => 0 <= d => 0 <= b =>
  rgv m a (acc (g (xb r A)) (d * b)) n => n < 256 => (forall x, a <= x < a + 1024 => m1.[x] = m.[x]) =>
  (forall i, 0 <= i < r => bat m1 buf i = xb r A (r * b + i)) =>
  reg m1 m2 (a + 4 * n) (acc (g (bat m1 buf)) d) (256 - n) n' =>
  rgv m2 a (acc (g (xb r A)) (d * (b + 1))) (n + n').
proof.
move=> hg hd hb hr hn hf hx hr2; rewrite (acc_blk r d g (bat m1 buf) (xb r A) b 1) // mulz1.
by apply (rgv_reg m1) => //; apply (rgv_ext m).
qed.

lemma rk_end r d g A t b m a n : blk r d g => 0 < r => 0 < d => fuelT r d g A t => 0 <= b =>
  rgv m a (acc (g (xb r A)) (d * b)) n => rk r d g (st_i A (b + 1)) n <= 0 => n = 256.
proof.
move=> hg hr hd ht hb /rgv_n [hn hn2]; case: (n < 256) => [h | /#].
by have := rk_step r d g A t b n _ hg hr hd ht hb hn h (eq_refl _) => /#.
qed.

lemma lanes_reg m0 m a L len n s : reg m0 m a L len n => disjN a (4 * len) s 200 => lanes_at m s = lanes_at m0 s.
proof. by move=> /reg_fr hf hd; apply lanes_ext => x hx; apply hf; move: hd; rewrite /disjN /#. qed.

lemma mod3 (x : W64.t) : x = W64.of_int 840 \/ x = W64.of_int 168 => u_mod x (W64.of_int 3) = W64.zero.
proof.
have e: W64.of_int 3 <> W64.zero by apply (contraNneq false) => // h; have := congr1 W64.to_uint _ _ h.
by rewrite /u_mod e; case => ->.
qed.

lemma u_add0r (x : W64.t) : u_add x W64.zero = x.
proof. by rewrite /u_add. qed.

lemma rest256 (x : W64.t) : to_uint x < 256 =>
  u_sub (W64.of_int 256) x = W64.of_int (256 - to_uint x) /\ to_uint (W64.of_int (256 - to_uint x)) = 256 - to_uint x.
proof.
move=> hx; have h0 := W64.to_uint_cmp x; split; last by rewrite small_of /#.
by rewrite W64.of_intS W64.to_uintK.
qed.

(* ------------------------------------------------------------------------- *)
(* Values of the accepted lists                                               *)

lemma acc_in (P : int -> bool) g n i : (forall k x, x \in g k => P x) =>
  0 <= n => 0 <= i < size (acc g n) => P (nth 0 (acc g n) i).
proof.
move=> h hn; elim: n hn i => [| n hn ih] i; first by rewrite acc0 /= /#.
rewrite accS // size_cat nth_cat => hi; case: (i < size (acc g n)) => hin; first by apply ih => /#.
by apply (h n); apply mem_nth => /#.
qed.

lemma gU_in f k x : x \in gU f k => 0 <= x < 8380417.
proof. by rewrite /gU; have := cu_rg f k; smt(). qed.

lemma h87_in t x : 0 <= t < 16 => x \in h87 t => -2 <= x <= 2.
proof. by move=> ht; rewrite /h87; smt(). qed.

lemma h65_in t x : 0 <= t < 16 => x \in h65 t => -4 <= x <= 4.
proof. by move=> ht; rewrite /h65; smt(). qed.

lemma gE_in h lo hi f : (forall t x, 0 <= t < 16 => x \in h t => lo <= x <= hi) =>
  forall k x, x \in gE h f k => lo <= x <= hi.
proof.
move=> e k x; rewrite /gE mem_cat; have /= hf := W8.to_uint_cmp (f k).
by case; apply e; smt().
qed.

(* the array at a as a polynomial                                             *)
lemma rgv_reps m a L (p : poly) lo hi : rgv m a L 256 => -2147483648 <= lo => lo <= 0 => 0 <= hi < 2147483648 =>
  (forall i, 0 <= i < 256 => lo <= nth 0 L i <= hi /\ p.[i] = incoeff (nth 0 L i)) =>
  reps (coefs_at m a) p lo hi.
proof.
rewrite /rgv => -[_ hv] h1 h2 h3 hL.
apply (reps_of m a (fun i => if 0 <= i < 256 then nth 0 L i else 0)); last by move=> k /=; smt().
+ by move=> k hk; rewrite /= hk /= /vc /cf hv // sint32_of /smod32; smt().
by move=> k hk; rewrite /= hk /=; have [_ ->] := hL k hk.
qed.

op Auni (m : global_mem_t) (d n : int) : state = SHAKE128_ABSORB (mbytes m d 32 ++ nonce2 n).

lemma poly_uniform_87_ph (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) (A : state) (t : int)
  (Q : global_mem_t -> bool) : A = Auni _m (to_uint _d) _n => fuelT 168 56 gU A t =>
  (forall m b, 0 <= b => rgv m (to_uint _a) (acc (gU (xb 168 A)) (56 * b)) 256 => Q m) =>
  phoare [ UMldsa87Gen.f_poly_uniform :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ disjN (to_uint _d) 32 (to_uint _sp - 1360) 1360 /\
      0 <= _n < 65536
      ==>
      Q Glob.mem /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
move=> hA ht hQ; proc.
seq 10 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ v_buflen = W64.of_int 840 /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 1288) = st_i A 1 /\ frameN _m Glob.mem (to_uint _sp - 1360) 1360) => //.
+ wp; ecall (stream128_87_h (u_frame v_fp 24) v_seed v_fp _n Glob.mem); auto => /> &hr hs ha hd hsp h1 h2 hn0 hn1.
  have e := frame_o _sp 1312 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1312 408 _ _; 1,2: smt().
  have es: to_uint (u_sub _sp (W64.of_int 1312)) = to_uint _sp - 1312 by rewrite subc 1,2:/#.
  have h0 := W64.to_uint_cmp _sp; rewrite e e8 es /=; split; first by move: h0 h2; rewrite modulusE /disjN /#.
  move=> _ _ _ _ _ mem safe hL hf _.
  have hz: forall x, !(to_uint _sp - 1360 <= x < to_uint _sp) =>
    (u_zero (u_zero _m (to_uint _sp - 1288) 384) (to_uint _sp - 904) 848).[x] = _m.[x].
  + by move=> x hx; rewrite !zero_get // !ifF /#.
  split; last by move=> x hx; rewrite hf 1,2:/# hz /#.
  rewrite hL hA /Auni; congr; congr; congr; apply mbytes_ext => x hx; apply hz; move: h2; rewrite /disjN /#.
+ by wp; call stream128_87_ll; auto.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ v_buflen = W64.of_int 840 /\
      lanes_at Glob.mem (to_uint _sp - 1288) = st_i A 6 /\ filled Glob.mem (to_uint _sp - 904) 168 A 840 /\
      frameN _m Glob.mem (to_uint _sp - 1360) 1360) => //.
+ while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ v_buflen = W64.of_int 840 /\ to_uint v_i <= 5 /\
      lanes_at Glob.mem (to_uint _sp - 1288) = st_i A (to_uint v_i + 1) /\
      filled Glob.mem (to_uint _sp - 904) 168 A (168 * to_uint v_i) /\
      frameN _m Glob.mem (to_uint _sp - 1360) 1360); last first.
  + auto => /> &hr hs ha hsp hd hL hf; split; first by rewrite /filled /#.
    move=> mem safe i hc _ hi hL2 hfl hf2; have e: to_uint i = 5 by move: hc; rewrite ltc // /#.
    by move: hL2 hfl; rewrite e.
  wp; ecall (sqb128_h (u_frame v_fp 24) (u_lea8 (u_frame v_fp 408) (u_mul v_i (W64.of_int 168))) (to_uint v_i) A Glob.mem).
  auto => /> &hr hs ha hsp hd hi hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_i{hr}.
  have e := frame_o _sp 1312 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1312 408 _ _; 1,2: smt().
  have em := mulr_at v_i{hr} 168 5 _ _ _ => //.
  have el: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 1312)) 408) (u_mul v_i{hr} (W64.of_int 168)))
      = to_uint _sp - 904 + 168 * to_uint v_i{hr} by rewrite lea8_add e8 em; smt(modulusE).
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite e el em ei /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ hd2 mem safe hL2 hn hf2 _; split; first by smt().
  split => //; split.
  + by apply (filledS _ _ _ _ _ _ _ hfl _ hd2 _ hn hf2); [smt() | rewrite /disjN /#].
  by move=> x hx; rewrite hf2 1,2:/# hf.
+ while (to_uint v_i <= 5) (5 - to_uint v_i); last by auto => /> &hr h1 h2 h3 h4 h5 h6 i hi hi2; rewrite ltc /#.
  move=> z; wp; call shake128_squeezeblock_ll; auto => /> &hr hi; have h1 := W64.to_uint_cmp v_i{hr}.
  by rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ (v_buflen = W64.of_int 840 \/ v_buflen = W64.of_int 168) /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\
      exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 1288) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gU (xb 168 A)) (56 * b)) (to_uint v_ctr))
      (rk 168 56 gU (lanes_at Glob.mem (to_uint _sp - 1288)) (to_uint v_ctr)); last first.
+ wp; ecall (rej_uniform_87 (u_lea32 v_a W64.zero) (u_lea8 (u_frame v_fp 408) W64.zero) 256 840 Glob.mem).
  auto => /> &hr hs ha hsp hd hL hfl hf.
  have [_ e8] := frame_at _sp 1312 408 _ _; 1,2: smt().
  have e9: to_uint _sp - 1312 + 408 = to_uint _sp - 904 by ring.
  have h0 := W64.to_uint_cmp _sp; rewrite lea0 e8 e9.
  split; first by move: h0 hd; rewrite modulusE /disjN /#.
  move=> _ _ hd2 rr mem safe hr _; have hf2 := reg_fr _ _ _ _ _ _ hr; split.
  + split; first by move=> x hx1 hx2; rewrite hf2 // hf.
    exists 5; split => //; split; last by have /= := fill_first Glob.mem{hr} mem (to_uint _a) (to_uint _sp - 904) 168 56 gU A 5 (to_uint rr) blkU; apply.
    by rewrite (lanes_reg _ _ _ _ _ _ _ hr) // -/(disjN _ _ _ _); move: hd; rewrite /disjN /#.
  move=> mem0 s0 bl ctr; split.
  + move=> _ _ _ b hb -> hr0 hk; have e := rk_end _ _ _ _ _ _ _ _ _ blkU _ _ ht hb hr0 hk => //.
    by rewrite ltc // e.
  move=> hc _ _ _ b hb _ hr0; rewrite frame_back /=; apply (hQ mem0 b hb).
  have hn := rgv_n _ _ _ _ hr0; have <- // : to_uint ctr = 256.
  by move: hc; rewrite ltc /#.
move=> z; conseq (: exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 1288) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gU (xb 168 A)) (56 * b)) (to_uint v_ctr) /\
      v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ (v_buflen = W64.of_int 840 \/ v_buflen = W64.of_int 168) /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ to_uint v_ctr < 256 /\
      rk 168 56 gU (lanes_at Glob.mem (to_uint _sp - 1288)) (to_uint v_ctr) = z ==> _).
+ auto => /> &hr hs ha hsp hd hbl hf b hb hL hr hlt; exists b; do! split => //.
  by have := rgv_n _ _ _ _ hr; move: hlt; rewrite ltc // /#.
elim* => b.
rcondf 3; first by auto => /> &hr h1 h2 h3 h4 h5 h6 h7 hbl _ _; rewrite (mod3 _ hbl) ltc.
wp; ecall (rej_uniform_87 (u_lea32 v_a v_ctr) (u_lea8 (u_frame v_fp 408) W64.zero) (256 - to_uint v_ctr) 168 Glob.mem).
wp; ecall (sqb128_ph (u_frame v_fp 24) (u_lea8 (u_frame v_fp 408) v_off) b A Glob.mem).
auto => /> &hr hb hL hr hs ha hsp hd hbl hf hlt.
have [e _] := frame_at _sp 1312 24 _ _; 1,2: smt().
have [_ e8] := frame_at _sp 1312 408 _ _; 1,2: smt().
have e9: to_uint _sp - 1312 + 408 = to_uint _sp - 904 by ring.
have e10: to_uint _sp - 1312 + 24 = to_uint _sp - 1288 by ring.
have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_ctr{hr}.
have [ec1 ec2] := rest256 v_ctr{hr} hlt.
rewrite (mod3 _ hbl) e e8 e9 e10 (lea32v _ _ ha hlt) ec1 ec2 u_add0r /=.
split; first by move: h0; rewrite modulusE /disjN hL /#.
move=> _ _ _ hd1 mem safe hL2 hx hf1 _; split; first by move: h0 h1 hd; rewrite modulusE /disjN /#.
move=> _ _ _ _ _ _ hd2 rr mem2 safe2 hr2 _.
have hf2 := reg_fr _ _ _ _ _ _ hr2; have [hr3 hr4] := reg_n _ _ _ _ _ _ hr2.
have ec: to_uint (u_add v_ctr{hr} rr) = to_uint v_ctr{hr} + to_uint rr by rewrite uaddv // /#.
have hn: rgv mem2 (to_uint _a) (acc (gU (xb 168 A)) (56 * (b + 1))) (to_uint v_ctr{hr} + to_uint rr).
+ apply (fill_next Glob.mem{hr} mem mem2 (to_uint _a) (to_uint _sp - 904) 168 56 gU A b _ _ blkU _ hb hr hlt _ hx hr2) => //.
  by move=> x hx1; rewrite hf1 //; move: hd; rewrite /disjN /#.
have hL3: lanes_at mem2 (to_uint _sp - 1288) = st_i A (b + 2).
+ by rewrite -hL2; apply (lanes_reg _ _ _ _ _ _ _ hr2); move: hd; rewrite /disjN /#.
rewrite ec hL3 hL; split.
+ split; first by move=> x hx1 hx2; rewrite hf2 1:/# hf1 1,2:/# hf.
  by exists (b + 1); split; first by smt().
have [hn1 _] := rgv_n _ _ _ _ hr; have [hn2 _] := rgv_n _ _ _ _ hn.
by have := rk_step 168 56 gU A t b _ _ blkU _ _ ht hb hn1 hlt hn2.
by wp; call shake128_squeezeblock_ll; auto.
qed.

(* RejNTTPoly of ML-DSA-87 on the stream of SHAKE128                          *)
lemma ntt_acc_87 (rho : MLDSA87.Bytes34.t) t : 0 <= t =>
  MLDSA87.ntt_accepted rho t = acc (gU (xb 168 (SHAKE128_ABSORB (MLDSA87.Bytes34.to_list rho)))) t.
proof.
elim: t => [| t ht ih]; first by rewrite acc0 /MLDSA87.ntt_accepted iota0.
rewrite MLDSA87.ntt_acceptedS // ih accS //; congr.
rewrite /MLDSA87.ntt_cand /= MLDSA87.cftb_E /MLDSA87.rej_cand !nth_shake128 1..3:/# -/(cu _ t) /gU.
by case: (cu (xb 168 (SHAKE128_ABSORB (MLDSA87.Bytes34.to_list rho))) t < 8380417) => h; rewrite ?h.
qed.

lemma ntt_fuel_87 (rho : MLDSA87.Bytes34.t) :
  exists t, fuelT 168 56 gU (SHAKE128_ABSORB (MLDSA87.Bytes34.to_list rho)) t.
proof.
apply fuel_ex => //; have [t [ht h]] := MLDSA87.rejNTT_terminates rho.
by exists t; split => //; rewrite -ntt_acc_87.
qed.

lemma rejNTT_87 (rho : MLDSA87.Bytes34.t) n i : 0 <= n =>
  256 <= size (acc (gU (xb 168 (SHAKE128_ABSORB (MLDSA87.Bytes34.to_list rho)))) n) => 0 <= i < 256 =>
  (MLDSA87.rejNTTPoly rho).[i]
  = incoeff (nth 0 (acc (gU (xb 168 (SHAKE128_ABSORB (MLDSA87.Bytes34.to_list rho)))) n) i).
proof.
move=> hn h hi; have [t [ht h1]] := MLDSA87.rejNTT_terminates rho.
have [h2 [h3 _]] := argminP_r idfun (fun t => 256 <= size (MLDSA87.ntt_accepted rho t)) t ht h1.
rewrite /MLDSA87.rejNTTPoly Array256.initiE //= ntt_acc_87 //; congr.
by apply acc_nth2 => //; rewrite -ntt_acc_87.
qed.

op rho34_87 (m : global_mem_t) (d n : int) : MLDSA87.Bytes34.t =
  MLDSA87.Bytes34.of_list (mbytes m d 32 ++ nonce2 n).

phoare poly_uniform_87 (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ disjN (to_uint _d) 32 (to_uint _sp - 1360) 1360 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a)) (MLDSA87.rejNTTPoly (rho34_87 _m (to_uint _d) _n)) 0 8380416 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
have hl: MLDSA87.Bytes34.to_list (rho34_87 _m (to_uint _d) _n) = mbytes _m (to_uint _d) 32 ++ nonce2 _n.
+ by rewrite /rho34_87 MLDSA87.Bytes34.of_listK // size_cat /mbytes size_mkseq.
have [t ht] := ntt_fuel_87 (rho34_87 _m (to_uint _d) _n); rewrite hl in ht.
apply (poly_uniform_87_ph _a _d _sp _n _m _ t
  (fun m => reps (coefs_at m (to_uint _a)) (MLDSA87.rejNTTPoly (rho34_87 _m (to_uint _d) _n)) 0 8380416) _ ht) => //.
move=> m b hb hr /=.
have [hn _] := rgv_n _ _ _ _ hr.
have hs2: 256 <= size (acc (gU (xb 168 (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n)))) (56 * b)) by smt().
apply (rgv_reps _ _ _ _ _ _ hr) => // i hi; split.
+ have := acc_in (fun x => 0 <= x < 8380417) (gU (xb 168 (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n))))
    (56 * b) i (gU_in _) _ _; smt().
by rewrite (rejNTT_87 _ (56 * b)) ?hl // /#.
qed.

lemma poly_uniform_65_ph (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) (A : state) (t : int)
  (Q : global_mem_t -> bool) : A = Auni _m (to_uint _d) _n => fuelT 168 56 gU A t =>
  (forall m b, 0 <= b => rgv m (to_uint _a) (acc (gU (xb 168 A)) (56 * b)) 256 => Q m) =>
  phoare [ UMldsa65Gen.f_mldsa65_poly_uniform :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ disjN (to_uint _d) 32 (to_uint _sp - 1360) 1360 /\
      0 <= _n < 65536
      ==>
      Q Glob.mem /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
move=> hA ht hQ; proc.
seq 10 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ v_buflen = W64.of_int 840 /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 1288) = st_i A 1 /\ frameN _m Glob.mem (to_uint _sp - 1360) 1360) => //.
+ wp; ecall (stream128_65_h (u_frame v_fp 24) v_seed v_fp _n Glob.mem); auto => /> &hr hs ha hd hsp h1 h2 hn0 hn1.
  have e := frame_o _sp 1312 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1312 408 _ _; 1,2: smt().
  have es: to_uint (u_sub _sp (W64.of_int 1312)) = to_uint _sp - 1312 by rewrite subc 1,2:/#.
  have h0 := W64.to_uint_cmp _sp; rewrite e e8 es /=; split; first by move: h0 h2; rewrite modulusE /disjN /#.
  move=> _ _ _ _ _ mem safe hL hf _.
  have hz: forall x, !(to_uint _sp - 1360 <= x < to_uint _sp) =>
    (u_zero (u_zero _m (to_uint _sp - 1288) 384) (to_uint _sp - 904) 848).[x] = _m.[x].
  + by move=> x hx; rewrite !zero_get // !ifF /#.
  split; last by move=> x hx; rewrite hf 1,2:/# hz /#.
  rewrite hL hA /Auni; congr; congr; congr; apply mbytes_ext => x hx; apply hz; move: h2; rewrite /disjN /#.
+ by wp; call stream128_65_ll; auto.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ v_buflen = W64.of_int 840 /\
      lanes_at Glob.mem (to_uint _sp - 1288) = st_i A 6 /\ filled Glob.mem (to_uint _sp - 904) 168 A 840 /\
      frameN _m Glob.mem (to_uint _sp - 1360) 1360) => //.
+ while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ v_buflen = W64.of_int 840 /\ to_uint v_i <= 5 /\
      lanes_at Glob.mem (to_uint _sp - 1288) = st_i A (to_uint v_i + 1) /\
      filled Glob.mem (to_uint _sp - 904) 168 A (168 * to_uint v_i) /\
      frameN _m Glob.mem (to_uint _sp - 1360) 1360); last first.
  + auto => /> &hr hs ha hsp hd hL hf; split; first by rewrite /filled /#.
    move=> mem safe i hc _ hi hL2 hfl hf2; have e: to_uint i = 5 by move: hc; rewrite ltc // /#.
    by move: hL2 hfl; rewrite e.
  wp; ecall (sqb128_h (u_frame v_fp 24) (u_lea8 (u_frame v_fp 408) (u_mul v_i (W64.of_int 168))) (to_uint v_i) A Glob.mem).
  auto => /> &hr hs ha hsp hd hi hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_i{hr}.
  have e := frame_o _sp 1312 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1312 408 _ _; 1,2: smt().
  have em := mulr_at v_i{hr} 168 5 _ _ _ => //.
  have el: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 1312)) 408) (u_mul v_i{hr} (W64.of_int 168)))
      = to_uint _sp - 904 + 168 * to_uint v_i{hr} by rewrite lea8_add e8 em; smt(modulusE).
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite e el em ei /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ hd2 mem safe hL2 hn hf2 _; split; first by smt().
  split => //; split.
  + by apply (filledS _ _ _ _ _ _ _ hfl _ hd2 _ hn hf2); [smt() | rewrite /disjN /#].
  by move=> x hx; rewrite hf2 1,2:/# hf.
+ while (to_uint v_i <= 5) (5 - to_uint v_i); last by auto => /> &hr h1 h2 h3 h4 h5 h6 i hi hi2; rewrite ltc /#.
  move=> z; wp; call shake128_squeezeblock_ll; auto => /> &hr hi; have h1 := W64.to_uint_cmp v_i{hr}.
  by rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ (v_buflen = W64.of_int 840 \/ v_buflen = W64.of_int 168) /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\
      exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 1288) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gU (xb 168 A)) (56 * b)) (to_uint v_ctr))
      (rk 168 56 gU (lanes_at Glob.mem (to_uint _sp - 1288)) (to_uint v_ctr)); last first.
+ wp; ecall (rej_uniform_65 (u_lea32 v_a W64.zero) (u_lea8 (u_frame v_fp 408) W64.zero) 256 840 Glob.mem).
  auto => /> &hr hs ha hsp hd hL hfl hf.
  have [_ e8] := frame_at _sp 1312 408 _ _; 1,2: smt().
  have e9: to_uint _sp - 1312 + 408 = to_uint _sp - 904 by ring.
  have h0 := W64.to_uint_cmp _sp; rewrite lea0 e8 e9.
  split; first by move: h0 hd; rewrite modulusE /disjN /#.
  move=> _ _ hd2 rr mem safe hr _; have hf2 := reg_fr _ _ _ _ _ _ hr; split.
  + split; first by move=> x hx1 hx2; rewrite hf2 // hf.
    exists 5; split => //; split; last by have /= := fill_first Glob.mem{hr} mem (to_uint _a) (to_uint _sp - 904) 168 56 gU A 5 (to_uint rr) blkU; apply.
    by rewrite (lanes_reg _ _ _ _ _ _ _ hr) // -/(disjN _ _ _ _); move: hd; rewrite /disjN /#.
  move=> mem0 s0 bl ctr; split.
  + move=> _ _ _ b hb -> hr0 hk; have e := rk_end _ _ _ _ _ _ _ _ _ blkU _ _ ht hb hr0 hk => //.
    by rewrite ltc // e.
  move=> hc _ _ _ b hb _ hr0; rewrite frame_back /=; apply (hQ mem0 b hb).
  have hn := rgv_n _ _ _ _ hr0; have <- // : to_uint ctr = 256.
  by move: hc; rewrite ltc /#.
move=> z; conseq (: exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 1288) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gU (xb 168 A)) (56 * b)) (to_uint v_ctr) /\
      v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1312) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ (v_buflen = W64.of_int 840 \/ v_buflen = W64.of_int 168) /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ to_uint v_ctr < 256 /\
      rk 168 56 gU (lanes_at Glob.mem (to_uint _sp - 1288)) (to_uint v_ctr) = z ==> _).
+ auto => /> &hr hs ha hsp hd hbl hf b hb hL hr hlt; exists b; do! split => //.
  by have := rgv_n _ _ _ _ hr; move: hlt; rewrite ltc // /#.
elim* => b.
rcondf 3; first by auto => /> &hr h1 h2 h3 h4 h5 h6 h7 hbl _ _; rewrite (mod3 _ hbl) ltc.
wp; ecall (rej_uniform_65 (u_lea32 v_a v_ctr) (u_lea8 (u_frame v_fp 408) W64.zero) (256 - to_uint v_ctr) 168 Glob.mem).
wp; ecall (sqb128_ph (u_frame v_fp 24) (u_lea8 (u_frame v_fp 408) v_off) b A Glob.mem).
auto => /> &hr hb hL hr hs ha hsp hd hbl hf hlt.
have [e _] := frame_at _sp 1312 24 _ _; 1,2: smt().
have [_ e8] := frame_at _sp 1312 408 _ _; 1,2: smt().
have e9: to_uint _sp - 1312 + 408 = to_uint _sp - 904 by ring.
have e10: to_uint _sp - 1312 + 24 = to_uint _sp - 1288 by ring.
have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_ctr{hr}.
have [ec1 ec2] := rest256 v_ctr{hr} hlt.
rewrite (mod3 _ hbl) e e8 e9 e10 (lea32v _ _ ha hlt) ec1 ec2 u_add0r /=.
split; first by move: h0; rewrite modulusE /disjN hL /#.
move=> _ _ _ hd1 mem safe hL2 hx hf1 _; split; first by move: h0 h1 hd; rewrite modulusE /disjN /#.
move=> _ _ _ _ _ _ hd2 rr mem2 safe2 hr2 _.
have hf2 := reg_fr _ _ _ _ _ _ hr2; have [hr3 hr4] := reg_n _ _ _ _ _ _ hr2.
have ec: to_uint (u_add v_ctr{hr} rr) = to_uint v_ctr{hr} + to_uint rr by rewrite uaddv // /#.
have hn: rgv mem2 (to_uint _a) (acc (gU (xb 168 A)) (56 * (b + 1))) (to_uint v_ctr{hr} + to_uint rr).
+ apply (fill_next Glob.mem{hr} mem mem2 (to_uint _a) (to_uint _sp - 904) 168 56 gU A b _ _ blkU _ hb hr hlt _ hx hr2) => //.
  by move=> x hx1; rewrite hf1 //; move: hd; rewrite /disjN /#.
have hL3: lanes_at mem2 (to_uint _sp - 1288) = st_i A (b + 2).
+ by rewrite -hL2; apply (lanes_reg _ _ _ _ _ _ _ hr2); move: hd; rewrite /disjN /#.
rewrite ec hL3 hL; split.
+ split; first by move=> x hx1 hx2; rewrite hf2 1:/# hf1 1,2:/# hf.
  by exists (b + 1); split; first by smt().
have [hn1 _] := rgv_n _ _ _ _ hr; have [hn2 _] := rgv_n _ _ _ _ hn.
by have := rk_step 168 56 gU A t b _ _ blkU _ _ ht hb hn1 hlt hn2.
by wp; call shake128_squeezeblock_ll; auto.
qed.

(* RejNTTPoly of ML-DSA-65 on the stream of SHAKE128                          *)
lemma ntt_acc_65 (rho : MLDSA65.Bytes34.t) t : 0 <= t =>
  MLDSA65.ntt_accepted rho t = acc (gU (xb 168 (SHAKE128_ABSORB (MLDSA65.Bytes34.to_list rho)))) t.
proof.
elim: t => [| t ht ih]; first by rewrite acc0 /MLDSA65.ntt_accepted iota0.
rewrite MLDSA65.ntt_acceptedS // ih accS //; congr.
rewrite /MLDSA65.ntt_cand /= MLDSA65.cftb_E /MLDSA65.rej_cand !nth_shake128 1..3:/# -/(cu _ t) /gU.
by case: (cu (xb 168 (SHAKE128_ABSORB (MLDSA65.Bytes34.to_list rho))) t < 8380417) => h; rewrite ?h.
qed.

lemma ntt_fuel_65 (rho : MLDSA65.Bytes34.t) :
  exists t, fuelT 168 56 gU (SHAKE128_ABSORB (MLDSA65.Bytes34.to_list rho)) t.
proof.
apply fuel_ex => //; have [t [ht h]] := MLDSA65.rejNTT_terminates rho.
by exists t; split => //; rewrite -ntt_acc_65.
qed.

lemma rejNTT_65 (rho : MLDSA65.Bytes34.t) n i : 0 <= n =>
  256 <= size (acc (gU (xb 168 (SHAKE128_ABSORB (MLDSA65.Bytes34.to_list rho)))) n) => 0 <= i < 256 =>
  (MLDSA65.rejNTTPoly rho).[i]
  = incoeff (nth 0 (acc (gU (xb 168 (SHAKE128_ABSORB (MLDSA65.Bytes34.to_list rho)))) n) i).
proof.
move=> hn h hi; have [t [ht h1]] := MLDSA65.rejNTT_terminates rho.
have [h2 [h3 _]] := argminP_r idfun (fun t => 256 <= size (MLDSA65.ntt_accepted rho t)) t ht h1.
rewrite /MLDSA65.rejNTTPoly Array256.initiE //= ntt_acc_65 //; congr.
by apply acc_nth2 => //; rewrite -ntt_acc_65.
qed.

op rho34_65 (m : global_mem_t) (d n : int) : MLDSA65.Bytes34.t =
  MLDSA65.Bytes34.of_list (mbytes m d 32 ++ nonce2 n).

phoare poly_uniform_65 (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 1360 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ disjN (to_uint _d) 32 (to_uint _sp - 1360) 1360 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a)) (MLDSA65.rejNTTPoly (rho34_65 _m (to_uint _d) _n)) 0 8380416 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
have hl: MLDSA65.Bytes34.to_list (rho34_65 _m (to_uint _d) _n) = mbytes _m (to_uint _d) 32 ++ nonce2 _n.
+ by rewrite /rho34_65 MLDSA65.Bytes34.of_listK // size_cat /mbytes size_mkseq.
have [t ht] := ntt_fuel_65 (rho34_65 _m (to_uint _d) _n); rewrite hl in ht.
apply (poly_uniform_65_ph _a _d _sp _n _m _ t
  (fun m => reps (coefs_at m (to_uint _a)) (MLDSA65.rejNTTPoly (rho34_65 _m (to_uint _d) _n)) 0 8380416) _ ht) => //.
move=> m b hb hr /=.
have [hn _] := rgv_n _ _ _ _ hr.
have hs2: 256 <= size (acc (gU (xb 168 (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n)))) (56 * b)) by smt().
apply (rgv_reps _ _ _ _ _ _ hr) => // i hi; split.
+ have := acc_in (fun x => 0 <= x < 8380417) (gU (xb 168 (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n))))
    (56 * b) i (gU_in _) _ _; smt().
by rewrite (rejNTT_65 _ (56 * b)) ?hl // /#.
qed.

(* ------------------------------------------------------------------------- *)
(* poly_uniform_eta                                                           *)

op Aeta (m : global_mem_t) (d n : int) : state = SHAKE256_ABSORB (mbytes m d 64 ++ nonce2 n).

lemma poly_uniform_eta_87_ph (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) (A : state) (t : int)
  (Q : global_mem_t -> bool) : A = Aeta _m (to_uint _d) _n => fuelT 136 136 (gE h87) A t =>
  (forall m b, 0 <= b => rgv m (to_uint _a) (acc (gE h87 (xb 136 A)) (136 * b)) 256 => Q m) =>
  phoare [ UMldsa87Gen.f_poly_uniform_eta :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ disjN (to_uint _d) 64 (to_uint _sp - 624) 624 /\
      0 <= _n < 65536
      ==>
      Q Glob.mem /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
move=> hA ht hQ; proc.
seq 10 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ v_buflen = W64.of_int 136 /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 536) = st_i A 1 /\ frameN _m Glob.mem (to_uint _sp - 624) 624) => //.
+ wp; ecall (stream256_87_h (u_frame v_fp 24) v_seed v_fp 64 _n Glob.mem); auto => /> &hr hs ha hd hsp h1 h2 hn0 hn1.
  have e := frame_o _sp 560 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 560 376 _ _; 1,2: smt().
  have es: to_uint (u_sub _sp (W64.of_int 560)) = to_uint _sp - 560 by rewrite subc 1,2:/#.
  have h0 := W64.to_uint_cmp _sp; rewrite e e8 es /=; split; first by move: h0 h2; rewrite modulusE /disjN /#.
  move=> _ _ _ _ _ mem safe hL hf _.
  have hz: forall x, !(to_uint _sp - 624 <= x < to_uint _sp) =>
    (u_zero (u_zero _m (to_uint _sp - 536) 352) (to_uint _sp - 184) 136).[x] = _m.[x].
  + by move=> x hx; rewrite !zero_get // !ifF /#.
  split; last by move=> x hx; rewrite hf 1,2:/# hz /#.
  rewrite hL hA /Aeta; congr; congr; congr; apply mbytes_ext => x hx; apply hz; move: h2; rewrite /disjN /#.
+ by wp; call (stream256_87_ll 64); auto.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ v_buflen = W64.of_int 136 /\
      lanes_at Glob.mem (to_uint _sp - 536) = st_i A 2 /\ filled Glob.mem (to_uint _sp - 184) 136 A 136 /\
      frameN _m Glob.mem (to_uint _sp - 624) 624) => //.
+ while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ v_buflen = W64.of_int 136 /\ to_uint v_i <= 1 /\
      lanes_at Glob.mem (to_uint _sp - 536) = st_i A (to_uint v_i + 1) /\
      filled Glob.mem (to_uint _sp - 184) 136 A (136 * to_uint v_i) /\
      frameN _m Glob.mem (to_uint _sp - 624) 624); last first.
  + auto => /> &hr hs ha hsp hd hL hf; split; first by rewrite /filled /#.
    move=> mem safe i hc _ hi hL2 hfl hf2; have e: to_uint i = 1 by move: hc; rewrite ltc // /#.
    by move: hL2 hfl; rewrite e.
  wp; ecall (sqb_h (u_frame v_fp 24) (u_lea8 (u_frame v_fp 376) (u_mul v_i (W64.of_int 136))) 136 (to_uint v_i) A Glob.mem).
  auto => /> &hr hs ha hsp hd hi hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 1 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_i{hr}.
  have e := frame_o _sp 560 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 560 376 _ _; 1,2: smt().
  have em := mulr_at v_i{hr} 136 1 _ _ _ => //.
  have el: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 560)) 376) (u_mul v_i{hr} (W64.of_int 136)))
      = to_uint _sp - 184 + 136 * to_uint v_i{hr} by rewrite lea8_add e8 em; smt(modulusE).
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite e el em ei /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ _ hd2 mem safe hL2 hn hf2 _; split; first by smt().
  split => //; split.
  + by apply (filledS _ _ _ _ _ _ _ hfl _ hd2 _ hn hf2); [smt() | rewrite /disjN /#].
  by move=> x hx; rewrite hf2 1,2:/# hf.
+ while (to_uint v_i <= 1) (1 - to_uint v_i); last by auto => /> &hr h1 h2 h3 h4 h5 h6 i hi hi2; rewrite ltc /#.
  move=> z; wp; call squeeze_block_ll; auto => /> &hr hi; have h1 := W64.to_uint_cmp v_i{hr}.
  by rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\
      exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 536) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gE h87 (xb 136 A)) (136 * b)) (to_uint v_ctr))
      (rk 136 136 (gE h87) (lanes_at Glob.mem (to_uint _sp - 536)) (to_uint v_ctr)); last first.
+ wp; ecall (rej_eta_87 (u_lea32 v_a W64.zero) (u_lea8 (u_frame v_fp 376) W64.zero) 256 136 Glob.mem).
  auto => /> &hr hs ha hsp hd hL hfl hf.
  have [_ e8] := frame_at _sp 560 376 _ _; 1,2: smt().
  have e9: to_uint _sp - 560 + 376 = to_uint _sp - 184 by ring.
  have h0 := W64.to_uint_cmp _sp; rewrite lea0 e8 e9.
  split; first by move: h0 hd; rewrite modulusE /disjN /#.
  move=> _ _ hd2 rr mem safe hr _; have hf2 := reg_fr _ _ _ _ _ _ hr; split.
  + split; first by move=> x hx1 hx2; rewrite hf2 // hf.
    exists 1; split => //; split; last by have /= := fill_first Glob.mem{hr} mem (to_uint _a) (to_uint _sp - 184) 136 136 (gE h87) A 1 (to_uint rr) (blkE h87); apply.
    by rewrite (lanes_reg _ _ _ _ _ _ _ hr) // -/(disjN _ _ _ _); move: hd; rewrite /disjN /#.
  move=> mem0 s0 ctr; split.
  + move=> _ _ b hb -> hr0 hk; have e := rk_end _ _ _ _ _ _ _ _ _ (blkE h87) _ _ ht hb hr0 hk => //.
    by rewrite ltc // e.
  move=> hc _ _ b hb _ hr0; rewrite frame_back /=; apply (hQ mem0 b hb).
  have hn := rgv_n _ _ _ _ hr0; have <- // : to_uint ctr = 256.
  by move: hc; rewrite ltc /#.
move=> z; conseq (: exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 536) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gE h87 (xb 136 A)) (136 * b)) (to_uint v_ctr) /\
      v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ to_uint v_ctr < 256 /\
      rk 136 136 (gE h87) (lanes_at Glob.mem (to_uint _sp - 536)) (to_uint v_ctr) = z ==> _).
+ auto => /> &hr hs ha hsp hd hf b hb hL hr hlt; exists b; do! split => //.
  by have := rgv_n _ _ _ _ hr; move: hlt; rewrite ltc // /#.
elim* => b.
wp; ecall (rej_eta_87 (u_lea32 v_a v_ctr) (u_lea8 (u_frame v_fp 376) W64.zero) (256 - to_uint v_ctr) 136 Glob.mem).
wp; ecall (sqb_ph (u_frame v_fp 24) (u_lea8 (u_frame v_fp 376) W64.zero) 136 b A Glob.mem).
auto => /> &hr hb hL hr hs ha hsp hd hf hlt.
have [e _] := frame_at _sp 560 24 _ _; 1,2: smt().
have [_ e8] := frame_at _sp 560 376 _ _; 1,2: smt().
have e9: to_uint _sp - 560 + 376 = to_uint _sp - 184 by ring.
have e10: to_uint _sp - 560 + 24 = to_uint _sp - 536 by ring.
have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_ctr{hr}.
have [ec1 ec2] := rest256 v_ctr{hr} hlt.
rewrite e e8 e9 e10 (lea32v _ _ ha hlt) ec1 ec2 /=.
split; first by move: h0; rewrite modulusE /disjN hL /#.
move=> _ _ _ _ hd1 mem safe hL2 hx hf1 _; split; first by move: h0 h1 hd; rewrite modulusE /disjN /#.
move=> _ _ _ _ _ hd2 rr mem2 safe2 hr2 _.
have hf2 := reg_fr _ _ _ _ _ _ hr2; have [hr3 hr4] := reg_n _ _ _ _ _ _ hr2.
have ec: to_uint (u_add v_ctr{hr} rr) = to_uint v_ctr{hr} + to_uint rr by rewrite uaddv // /#.
have hn: rgv mem2 (to_uint _a) (acc (gE h87 (xb 136 A)) (136 * (b + 1))) (to_uint v_ctr{hr} + to_uint rr).
+ apply (fill_next Glob.mem{hr} mem mem2 (to_uint _a) (to_uint _sp - 184) 136 136 (gE h87) A b _ _ (blkE h87) _ hb hr hlt _ hx hr2) => //.
  by move=> x hx1; rewrite hf1 //; move: hd; rewrite /disjN /#.
have hL3: lanes_at mem2 (to_uint _sp - 536) = st_i A (b + 2).
+ by rewrite -hL2; apply (lanes_reg _ _ _ _ _ _ _ hr2); move: hd; rewrite /disjN /#.
rewrite ec hL3 hL; split.
+ split; first by move=> x hx1 hx2; rewrite hf2 1:/# hf1 1,2:/# hf.
  by exists (b + 1); split; first by smt().
have [hn1 _] := rgv_n _ _ _ _ hr; have [hn2 _] := rgv_n _ _ _ _ hn.
by have := rk_step 136 136 (gE h87) A t b _ _ (blkE h87) _ _ ht hb hn1 hlt hn2.
by wp; call squeeze_block_ll; auto.
qed.

lemma half_87 t : 0 <= t < 16 =>
  (if MLDSA87.CoeffFromHalfByte t = None then [] else [oget (MLDSA87.CoeffFromHalfByte t)]) = h87 t.
proof. by move=> ht; rewrite /MLDSA87.CoeffFromHalfByte /= /h87; smt(). qed.

(* RejBoundedPoly of ML-DSA-87 on the stream of SHAKE256                      *)
lemma bnd_acc_87 (rho : MLDSA87.Bytes66.t) t : 0 <= t =>
  MLDSA87.bounded_accepted rho t = acc (gE h87 (xb 136 (SHAKE256_ABSORB (MLDSA87.Bytes66.to_list rho)))) t.
proof.
elim: t => [| t ht ih]; first by rewrite acc0 /MLDSA87.bounded_accepted iota0.
rewrite MLDSA87.bounded_acceptedS // ih accS //; congr.
rewrite /MLDSA87.bounded_cands /= nth_shake256 1:/# /gE.
have /= hx := W8.to_uint_cmp (xb 136 (SHAKE256_ABSORB (MLDSA87.Bytes66.to_list rho)) t).
by rewrite -!half_87 1,2:/#; case: (MLDSA87.CoeffFromHalfByte _) => [| x]; case: (MLDSA87.CoeffFromHalfByte _).
qed.

lemma bnd_fuel_87 (rho : MLDSA87.Bytes66.t) :
  exists t, fuelT 136 136 (gE h87) (SHAKE256_ABSORB (MLDSA87.Bytes66.to_list rho)) t.
proof.
apply fuel_ex => //; have [t [ht h]] := MLDSA87.rejBounded_terminates rho.
by exists t; split => //; rewrite -bnd_acc_87.
qed.

lemma rejBnd_87 (rho : MLDSA87.Bytes66.t) n i : 0 <= n =>
  256 <= size (acc (gE h87 (xb 136 (SHAKE256_ABSORB (MLDSA87.Bytes66.to_list rho)))) n) => 0 <= i < 256 =>
  (MLDSA87.rejBoundedPoly rho).[i]
  = incoeff (nth 0 (acc (gE h87 (xb 136 (SHAKE256_ABSORB (MLDSA87.Bytes66.to_list rho)))) n) i).
proof.
move=> hn h hi; have [t [ht h1]] := MLDSA87.rejBounded_terminates rho.
have [h2 [h3 _]] := argminP_r idfun (fun t => 256 <= size (MLDSA87.bounded_accepted rho t)) t ht h1.
rewrite /MLDSA87.rejBoundedPoly Array256.initiE //= bnd_acc_87 //; congr.
by apply acc_nth2 => //; rewrite -bnd_acc_87.
qed.

op rho66_87 (m : global_mem_t) (d n : int) : MLDSA87.Bytes66.t =
  MLDSA87.Bytes66.of_list (mbytes m d 64 ++ nonce2 n).

phoare poly_uniform_eta_87 (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform_eta :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ disjN (to_uint _d) 64 (to_uint _sp - 624) 624 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a)) (MLDSA87.rejBoundedPoly (rho66_87 _m (to_uint _d) _n)) (-2) 2 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
have hl: MLDSA87.Bytes66.to_list (rho66_87 _m (to_uint _d) _n) = mbytes _m (to_uint _d) 64 ++ nonce2 _n.
+ by rewrite /rho66_87 MLDSA87.Bytes66.of_listK // size_cat /mbytes size_mkseq.
have [t ht] := bnd_fuel_87 (rho66_87 _m (to_uint _d) _n); rewrite hl in ht.
apply (poly_uniform_eta_87_ph _a _d _sp _n _m _ t
  (fun m => reps (coefs_at m (to_uint _a)) (MLDSA87.rejBoundedPoly (rho66_87 _m (to_uint _d) _n)) (-2) 2) _ ht) => //.
move=> m b hb hr /=.
have [hn _] := rgv_n _ _ _ _ hr.
have hs2: 256 <= size (acc (gE h87 (xb 136 (SHAKE256_ABSORB (mbytes _m (to_uint _d) 64 ++ nonce2 _n)))) (136 * b)) by smt().
apply (rgv_reps _ _ _ _ _ _ hr) => // i hi; split.
+ have := acc_in (fun x => -2 <= x <= 2) (gE h87 (xb 136 (SHAKE256_ABSORB (mbytes _m (to_uint _d) 64 ++ nonce2 _n))))
    (136 * b) i (gE_in h87 (-2) 2 _ h87_in) _ _; smt().
by rewrite (rejBnd_87 _ (136 * b)) ?hl // /#.
qed.

lemma poly_uniform_eta_65_ph (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) (A : state) (t : int)
  (Q : global_mem_t -> bool) : A = Aeta _m (to_uint _d) _n => fuelT 136 136 (gE h65) A t =>
  (forall m b, 0 <= b => rgv m (to_uint _a) (acc (gE h65 (xb 136 A)) (136 * b)) 256 => Q m) =>
  phoare [ UMldsa65Gen.f_mldsa65_poly_uniform_eta :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ disjN (to_uint _d) 64 (to_uint _sp - 624) 624 /\
      0 <= _n < 65536
      ==>
      Q Glob.mem /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
move=> hA ht hQ; proc.
seq 10 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ v_buflen = W64.of_int 136 /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 536) = st_i A 1 /\ frameN _m Glob.mem (to_uint _sp - 624) 624) => //.
+ wp; ecall (stream256_65_h (u_frame v_fp 24) v_seed v_fp 64 _n Glob.mem); auto => /> &hr hs ha hd hsp h1 h2 hn0 hn1.
  have e := frame_o _sp 560 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 560 376 _ _; 1,2: smt().
  have es: to_uint (u_sub _sp (W64.of_int 560)) = to_uint _sp - 560 by rewrite subc 1,2:/#.
  have h0 := W64.to_uint_cmp _sp; rewrite e e8 es /=; split; first by move: h0 h2; rewrite modulusE /disjN /#.
  move=> _ _ _ _ _ mem safe hL hf _.
  have hz: forall x, !(to_uint _sp - 624 <= x < to_uint _sp) =>
    (u_zero (u_zero _m (to_uint _sp - 536) 352) (to_uint _sp - 184) 136).[x] = _m.[x].
  + by move=> x hx; rewrite !zero_get // !ifF /#.
  split; last by move=> x hx; rewrite hf 1,2:/# hz /#.
  rewrite hL hA /Aeta; congr; congr; congr; apply mbytes_ext => x hx; apply hz; move: h2; rewrite /disjN /#.
+ by wp; call (stream256_65_ll 64); auto.
seq 1 : true 1%r 1%r 0%r 1%r
     (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ v_buflen = W64.of_int 136 /\
      lanes_at Glob.mem (to_uint _sp - 536) = st_i A 2 /\ filled Glob.mem (to_uint _sp - 184) 136 A 136 /\
      frameN _m Glob.mem (to_uint _sp - 624) 624) => //.
+ while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ v_buflen = W64.of_int 136 /\ to_uint v_i <= 1 /\
      lanes_at Glob.mem (to_uint _sp - 536) = st_i A (to_uint v_i + 1) /\
      filled Glob.mem (to_uint _sp - 184) 136 A (136 * to_uint v_i) /\
      frameN _m Glob.mem (to_uint _sp - 624) 624); last first.
  + auto => /> &hr hs ha hsp hd hL hf; split; first by rewrite /filled /#.
    move=> mem safe i hc _ hi hL2 hfl hf2; have e: to_uint i = 1 by move: hc; rewrite ltc // /#.
    by move: hL2 hfl; rewrite e.
  wp; ecall (sqb_h (u_frame v_fp 24) (u_lea8 (u_frame v_fp 376) (u_mul v_i (W64.of_int 136))) 136 (to_uint v_i) A Glob.mem).
  auto => /> &hr hs ha hsp hd hi hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 1 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_i{hr}.
  have e := frame_o _sp 560 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 560 376 _ _; 1,2: smt().
  have em := mulr_at v_i{hr} 136 1 _ _ _ => //.
  have el: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 560)) 376) (u_mul v_i{hr} (W64.of_int 136)))
      = to_uint _sp - 184 + 136 * to_uint v_i{hr} by rewrite lea8_add e8 em; smt(modulusE).
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite e el em ei /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ _ hd2 mem safe hL2 hn hf2 _; split; first by smt().
  split => //; split.
  + by apply (filledS _ _ _ _ _ _ _ hfl _ hd2 _ hn hf2); [smt() | rewrite /disjN /#].
  by move=> x hx; rewrite hf2 1,2:/# hf.
+ while (to_uint v_i <= 1) (1 - to_uint v_i); last by auto => /> &hr h1 h2 h3 h4 h5 h6 i hi hi2; rewrite ltc /#.
  move=> z; wp; call squeeze_block_ll; auto => /> &hr hi; have h1 := W64.to_uint_cmp v_i{hr}.
  by rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\
      exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 536) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gE h65 (xb 136 A)) (136 * b)) (to_uint v_ctr))
      (rk 136 136 (gE h65) (lanes_at Glob.mem (to_uint _sp - 536)) (to_uint v_ctr)); last first.
+ wp; ecall (rej_eta_65 (u_lea32 v_a W64.zero) (u_lea8 (u_frame v_fp 376) W64.zero) 256 136 Glob.mem).
  auto => /> &hr hs ha hsp hd hL hfl hf.
  have [_ e8] := frame_at _sp 560 376 _ _; 1,2: smt().
  have e9: to_uint _sp - 560 + 376 = to_uint _sp - 184 by ring.
  have h0 := W64.to_uint_cmp _sp; rewrite lea0 e8 e9.
  split; first by move: h0 hd; rewrite modulusE /disjN /#.
  move=> _ _ hd2 rr mem safe hr _; have hf2 := reg_fr _ _ _ _ _ _ hr; split.
  + split; first by move=> x hx1 hx2; rewrite hf2 // hf.
    exists 1; split => //; split; last by have /= := fill_first Glob.mem{hr} mem (to_uint _a) (to_uint _sp - 184) 136 136 (gE h65) A 1 (to_uint rr) (blkE h65); apply.
    by rewrite (lanes_reg _ _ _ _ _ _ _ hr) // -/(disjN _ _ _ _); move: hd; rewrite /disjN /#.
  move=> mem0 s0 ctr; split.
  + move=> _ _ b hb -> hr0 hk; have e := rk_end _ _ _ _ _ _ _ _ _ (blkE h65) _ _ ht hb hr0 hk => //.
    by rewrite ltc // e.
  move=> hc _ _ b hb _ hr0; rewrite frame_back /=; apply (hQ mem0 b hb).
  have hn := rgv_n _ _ _ _ hr0; have <- // : to_uint ctr = 256.
  by move: hc; rewrite ltc /#.
move=> z; conseq (: exists b, 0 <= b /\ lanes_at Glob.mem (to_uint _sp - 536) = st_i A (b + 1) /\
        rgv Glob.mem (to_uint _a) (acc (gE h65 (xb 136 A)) (136 * b)) (to_uint v_ctr) /\
      v_a = _a /\ v_fp = u_sub _sp (W64.of_int 560) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ to_uint v_ctr < 256 /\
      rk 136 136 (gE h65) (lanes_at Glob.mem (to_uint _sp - 536)) (to_uint v_ctr) = z ==> _).
+ auto => /> &hr hs ha hsp hd hf b hb hL hr hlt; exists b; do! split => //.
  by have := rgv_n _ _ _ _ hr; move: hlt; rewrite ltc // /#.
elim* => b.
wp; ecall (rej_eta_65 (u_lea32 v_a v_ctr) (u_lea8 (u_frame v_fp 376) W64.zero) (256 - to_uint v_ctr) 136 Glob.mem).
wp; ecall (sqb_ph (u_frame v_fp 24) (u_lea8 (u_frame v_fp 376) W64.zero) 136 b A Glob.mem).
auto => /> &hr hb hL hr hs ha hsp hd hf hlt.
have [e _] := frame_at _sp 560 24 _ _; 1,2: smt().
have [_ e8] := frame_at _sp 560 376 _ _; 1,2: smt().
have e9: to_uint _sp - 560 + 376 = to_uint _sp - 184 by ring.
have e10: to_uint _sp - 560 + 24 = to_uint _sp - 536 by ring.
have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_ctr{hr}.
have [ec1 ec2] := rest256 v_ctr{hr} hlt.
rewrite e e8 e9 e10 (lea32v _ _ ha hlt) ec1 ec2 /=.
split; first by move: h0; rewrite modulusE /disjN hL /#.
move=> _ _ _ _ hd1 mem safe hL2 hx hf1 _; split; first by move: h0 h1 hd; rewrite modulusE /disjN /#.
move=> _ _ _ _ _ hd2 rr mem2 safe2 hr2 _.
have hf2 := reg_fr _ _ _ _ _ _ hr2; have [hr3 hr4] := reg_n _ _ _ _ _ _ hr2.
have ec: to_uint (u_add v_ctr{hr} rr) = to_uint v_ctr{hr} + to_uint rr by rewrite uaddv // /#.
have hn: rgv mem2 (to_uint _a) (acc (gE h65 (xb 136 A)) (136 * (b + 1))) (to_uint v_ctr{hr} + to_uint rr).
+ apply (fill_next Glob.mem{hr} mem mem2 (to_uint _a) (to_uint _sp - 184) 136 136 (gE h65) A b _ _ (blkE h65) _ hb hr hlt _ hx hr2) => //.
  by move=> x hx1; rewrite hf1 //; move: hd; rewrite /disjN /#.
have hL3: lanes_at mem2 (to_uint _sp - 536) = st_i A (b + 2).
+ by rewrite -hL2; apply (lanes_reg _ _ _ _ _ _ _ hr2); move: hd; rewrite /disjN /#.
rewrite ec hL3 hL; split.
+ split; first by move=> x hx1 hx2; rewrite hf2 1:/# hf1 1,2:/# hf.
  by exists (b + 1); split; first by smt().
have [hn1 _] := rgv_n _ _ _ _ hr; have [hn2 _] := rgv_n _ _ _ _ hn.
by have := rk_step 136 136 (gE h65) A t b _ _ (blkE h65) _ _ ht hb hn1 hlt hn2.
by wp; call squeeze_block_ll; auto.
qed.

lemma half_65 t : 0 <= t < 16 =>
  (if MLDSA65.CoeffFromHalfByte t = None then [] else [oget (MLDSA65.CoeffFromHalfByte t)]) = h65 t.
proof. by move=> ht; rewrite /MLDSA65.CoeffFromHalfByte /= /h65; smt(). qed.

(* RejBoundedPoly of ML-DSA-65 on the stream of SHAKE256                      *)
lemma bnd_acc_65 (rho : MLDSA65.Bytes66.t) t : 0 <= t =>
  MLDSA65.bounded_accepted rho t = acc (gE h65 (xb 136 (SHAKE256_ABSORB (MLDSA65.Bytes66.to_list rho)))) t.
proof.
elim: t => [| t ht ih]; first by rewrite acc0 /MLDSA65.bounded_accepted iota0.
rewrite MLDSA65.bounded_acceptedS // ih accS //; congr.
rewrite /MLDSA65.bounded_cands /= nth_shake256 1:/# /gE.
have /= hx := W8.to_uint_cmp (xb 136 (SHAKE256_ABSORB (MLDSA65.Bytes66.to_list rho)) t).
by rewrite -!half_65 1,2:/#; case: (MLDSA65.CoeffFromHalfByte _) => [| x]; case: (MLDSA65.CoeffFromHalfByte _).
qed.

lemma bnd_fuel_65 (rho : MLDSA65.Bytes66.t) :
  exists t, fuelT 136 136 (gE h65) (SHAKE256_ABSORB (MLDSA65.Bytes66.to_list rho)) t.
proof.
apply fuel_ex => //; have [t [ht h]] := MLDSA65.rejBounded_terminates rho.
by exists t; split => //; rewrite -bnd_acc_65.
qed.

lemma rejBnd_65 (rho : MLDSA65.Bytes66.t) n i : 0 <= n =>
  256 <= size (acc (gE h65 (xb 136 (SHAKE256_ABSORB (MLDSA65.Bytes66.to_list rho)))) n) => 0 <= i < 256 =>
  (MLDSA65.rejBoundedPoly rho).[i]
  = incoeff (nth 0 (acc (gE h65 (xb 136 (SHAKE256_ABSORB (MLDSA65.Bytes66.to_list rho)))) n) i).
proof.
move=> hn h hi; have [t [ht h1]] := MLDSA65.rejBounded_terminates rho.
have [h2 [h3 _]] := argminP_r idfun (fun t => 256 <= size (MLDSA65.bounded_accepted rho t)) t ht h1.
rewrite /MLDSA65.rejBoundedPoly Array256.initiE //= bnd_acc_65 //; congr.
by apply acc_nth2 => //; rewrite -bnd_acc_65.
qed.

op rho66_65 (m : global_mem_t) (d n : int) : MLDSA65.Bytes66.t =
  MLDSA65.Bytes66.of_list (mbytes m d 64 ++ nonce2 n).

phoare poly_uniform_eta_65 (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform_eta :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 624 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ disjN (to_uint _d) 64 (to_uint _sp - 624) 624 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a)) (MLDSA65.rejBoundedPoly (rho66_65 _m (to_uint _d) _n)) (-4) 4 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 624) 624 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
have hl: MLDSA65.Bytes66.to_list (rho66_65 _m (to_uint _d) _n) = mbytes _m (to_uint _d) 64 ++ nonce2 _n.
+ by rewrite /rho66_65 MLDSA65.Bytes66.of_listK // size_cat /mbytes size_mkseq.
have [t ht] := bnd_fuel_65 (rho66_65 _m (to_uint _d) _n); rewrite hl in ht.
apply (poly_uniform_eta_65_ph _a _d _sp _n _m _ t
  (fun m => reps (coefs_at m (to_uint _a)) (MLDSA65.rejBoundedPoly (rho66_65 _m (to_uint _d) _n)) (-4) 4) _ ht) => //.
move=> m b hb hr /=.
have [hn _] := rgv_n _ _ _ _ hr.
have hs2: 256 <= size (acc (gE h65 (xb 136 (SHAKE256_ABSORB (mbytes _m (to_uint _d) 64 ++ nonce2 _n)))) (136 * b)) by smt().
apply (rgv_reps _ _ _ _ _ _ hr) => // i hi; split.
+ have := acc_in (fun x => -4 <= x <= 4) (gE h65 (xb 136 (SHAKE256_ABSORB (mbytes _m (to_uint _d) 64 ++ nonce2 _n))))
    (136 * b) i (gE_in h65 (-4) 4 _ h65_in) _ _; smt().
by rewrite (rejBnd_65 _ (136 * b)) ?hl // /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaUniform_UAGL_Proof.ec ◇
║  kapsam ─ 61847 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  648ce5f748166c060161d967eb91dcd46773eea3627e3c031fffc9ff3ca2e960b0a13296f5836f4b9dcaf843ed7032021489f58ecd2ad977ba233a1c21179802
║
║  7e4d6f559c9044969e6784dd4580137d9b26cf967c334b09b1b36baaff62a64835e188095a3b27d5433b4180d691a45906044060d5706b18793384893e7063d5
║  6354b8ffedd2dc437b02f5480f94bdb1e9e0faf25bd4d00b74a1d7ef71ea963febaba1b670420063375bc0272c0a80c162b4d08b9014557bb273fa00c168bcac
║  4d65e06c403a746627020b7542477812546cae16902fff5586e88a704bc53b8167ff5a94cc07ef98497251332cdcf44ee7d6bc82bf3c2bc3e5867837e969e703
║  56495a7396b1009e8dc519595f66becca00694a1cc1f2580e24680c3c95f0c1f5d9261b5bfbee792ab6201aafeb780afd5aae6b194d7b20c639ea5aa75a320aa
║  96d7d0f5cd065eb5ca5d36cbf0cbc3c54c0b114b63ced0fec7eba76fce0b6c4b59e24fd8ea12af52af7d3ff7b27aa7a0d2331c02ff3ab811ffc279dc67aa920a
║  c586d8c93ca853ce94aeeff492930874349ed5547c3777b6af16dae309027011f763d1a1c68d9bbd65de54313a741a79a94331d51b0936acc5ccebbfb2d1882a
║  50ba946e911542ff013f67483476d2e0be9cf8cf2ba52ac8b40b64e505f35492f799c2437706be0b4594a00c6992865c3714cd47b7362d2e6205cdaef760efb9
║  471b2ec30ea7a771c0d975ce7848b8bd31f29d92c2e391eb60ac0f4cee2871eca94a84c17b5f3eea360cf9e0a521ba41e2ca70b6cbddfbda2de115a118637cdf
║  76e85764509f75d55e95ea4288790630f4e2d5529fa4c35609428cc61f97b4d39615dc15028ae43e27eefda7c31e20998b2aab0a62fef71785e6d6e874e22151
║  1a4c03c063ea43cde535c4b540b3da0fc4de892503b0e041fe9832348fead7bf2ec4b33ab3aa41a8911e02a9925fda451d3ce93527741ce47f9a70fdf8a95712
║  0499c9c820524a566247f724948cc34fb062bef9469c2b20c9f82fbbf26474dc7ee732413a68364fb0beab4d23c57715388b28ffc42de4bcd4935876f1fe826a
║  457e3af446c406271f56e91d91b4eb3ba1bda39ce559a029cdf412d1ec87c081e9925690c265965d160b36e82536649d48a836a6a2bdeb173397c27511433cda
║  00eb8249ce900e409037a6ee8e5b0e2e0fd11b6e5b5868600fa4a9d0590452196e2a802abbf1439f4d067016afaab3088d161ffe09bcfbb55fac2f5f9004ec3e
║  49cc6d298c33eacfcc87ac31a6ad50906ba725fe39111beca6694870139833c8fc9f92edc82762414d2e91b0088260bdbcfd2031ab4e3a4868a0d64f799b89e7
║  9344972ed4dd2f6e2d11643d4f709d81521793a625307afebf174fa3dd3cfd3f4a54633be0a86f67908ff613a1de034f1d5408777cebbdf303464e78de4d88e5
║  e8906c209667e38d13d5954a7168f02a195749d9a2f21aa6745dd38a5e5423478704f7fd806339eece8a5a0b205bee0788378b655903f962e29d2697e18ee903
║  8770c758b64b3bc9aa5c77ceb84181ed0b5b01088e22193cb18ee208d9b7e2b6cede2b612e6ac64ff23a866491c6663aa6c889e3f1d8143e038798bb239858b4
║  f24da79da1af1a6beb14a0e033f091fbe184faeb5cb8ca5f03dda31e0c99074b85a6007c093dbb1c7cde0133fb4561090ec99c54d392c4c405be426f4cb6d087
║  57f632cf87ad82cf8ea20c8021896001fadc74a8b6efbeea0de1d58eff88c7e51af71a0c8ce65fbd705c123682f47ba7f9b456cdc5cbe0315b1a90260350ac89
║  a71c50c74ae56d86afa7427dc37bb53199caed95c56a01dd548874151d8da4c47da6a4680e49612364b07c15348db7ec59acd385f7132ddc5a5391512a58108e
║  d89e88c53d5d024685023ff41eea92fc211b2e0e4bf44e5d37f02ec6cec8708361764405e19118fdfa669c6b2b886184f16f217f95196779eaa2203a842f4aa6
║  5840683a7cee21af720203eed1bccfc442f32b1429a1cc3fabd3761323d2bd2b3dfa0ef8009606b33375431008854b9d9170b16b8dc1572c5492cbeada7c22ef
║  3e02e632521c587dc1014672ade39cd2468ad7e38918ab4e3a3a219c21a8e4256edab02dc8d876ef36a847c88502ef136032331dc8c59b4c04e23307a2958de0
║  9b1402cd8289f87ae8b0f010c9966a84c9bf30b2eb7ba3106ca87f89675622d8b9174445abe0b8c682d50e8ec3614ddb79451b1c3c67c35eb96217d8d7c64398
║  2f89fee352e48890a88adf209427feadb332480fdb0cba4b7baf8ab1ba753e9fc99e60515a88cb39b96476cfd29e283e396efcee36e3b3e6d505de97d4e4c1c3
║  de74439bc37970ad0c11c6cc00cd9ab687f9676a84199822bd4f8758f9b3c19b2fb0c172261520788baf41d57fd964f80f30628deb1bd539869a4b2eb3f74ce1
║  7c85a2bda721a3ae4f7d0754c2e434a7eaab8efb5db50bd4c3f8dc1dda99e1eace96f523832f32cbc8e0553fda4d90f1fbfc88af799e01fdae240958ccb4d9df
║  349a949c76409ea2bcf0b5ff9d199db646ac552b51d664e7a238a6b7fbc9903e3ca54cf9d69c0320d5b1bd0162de466ced11216143cc1b296f8a7a5fb27341ee
║  07cd2ebd8c518471da92864b2ff585b2f2b4c540861b796ed2653cf8780734204f7c90ceaa1aed5c5a650c1625959e4ed9a16198812977430af6c0413b903883
║  8548d9f3496ecb7813cd847d0bacdbc554b3ed09293370b87167ab3c5db54159f80cb7345bd514bb1ff3159d306d4285f80f965c16540b3e05812178499b4deb
║  2fd8b7ec5fab6568b4a11b169a9a19d2c38c5e35f1b495f44ac42db50620ea5946e67b4407e18c4d2b9fe4239b6aca46018ebc2a4b6c4094c72fa7f595384059
║  5696ba681617e0defd9495cdde5c8169c03f002c4c25877614c7643d4cfbba1031856ce31269cc1fb216197cb4338d697d225329a35e240701ab644c3ac1a2c8
║  a56f26f0482d08bb1d93e861aec0d2c1a763dccb05ad93bc6d11aa84870bc2b4ea62126fd8efc1450dc57d85b4fda828abb8505ccaaab5ec58020f209a92e7d9
║  9ebd071cb63cc29b4b4f57c4f6b469e8f5169c1f0eec8ec52933cf7ae8efae48751de3ef91d997e6f36a02d2d61d47da7f3f2ec5fc04e2dc67b09602520da874
║  28958043e3c7aa3b08a1f54b1a8f66300032ceafedb822044613fac6bced4ca2fd900dc92692857c402fb3632c088378ffac524937e28cef93eaa54d3e5f6f01
║  3da3be2da2e8dab6e53e51fc8d7f1067c60be13bbd333b72a36233740925c80fcc4f99f4ee340086c47c12043b0fa8d7a1a0a6b6d98f236d243957e766675c36
║  c79b021107565cbe1e9b68b7816a1b9c0c016a73166525c344ad05aea3ec718da50ea0bd7a4a5bfc7a3b0c12b7d1f5546e129be806aaa774f6b26df153b65480
║  aeeb1e532b930d260bb93e9e5585d7b68fe023aa147c45c50730edc52933e7a61c98b5a646cb4f9823cba73c4ae1e1c616074b4a2907b311625738234f70cb4e
║  0e0ad6fe3353dca846070c84afae161ed4649e92a5a7b0e4409e78e83d15a780f2a31e52ad117e271d67584198558a50704b8db2423474772212e25ec4bc5e4c
║  53a100897e25f13f2b57d9773b21af7e7032528505cfc90433fb9f90af0e329b8d04f87f0ed29ed9ce5071d263a6df506307110c1b70c6421c2bd73e4f075e11
║  d437c8a194680709bfa731ad68b4a4957576f6e1edda3525d78a25a3b217cd60446e58c0382a6def23ba55d8f68be0fbb14b42788cfede5583aa93eabdab9ea9
║  ebe761f352a373eac2764b092dfac119de89c05143ae1c200ac3b41841d9c6eec870001e953e80bc2d424f9659379215b33cc4e7034eb3a728631bdb1cf97754
║  432368c3c2c12d0d17d7095b3e01a2f375efc54e6336f61aafaccef6083f10084e10208368d9a8ee389256d2709b1f2b1af56ae38fcc1b8e8bf1410861b68657
║  1e876bd2d23316d59989e517ea3e2eef40827302ead4bddda0caa00f06d3842d12c16ec733b4465bee4e46b0e7c4c80dcd6aae6d5c31f145652e584a6db86a6e
║  f7791fc98bdf82d7b1dc48448c2d470947d5ba5b85385b0e6ed6541bedb8261652b086586e178c96f4d40307a6d25276bbaa6084dcd1f1c1b25a6ae92ef11298
║  7e743ea4a71bb6fb55b73cb2f4f5b87b31865fc34f296224fe383f960524301e0ac85943010958f3865a6e93706e26967f81421d94f1b079c02db3d6e01fdf33
║  38fb5b89da74d4a36c8bf7348f73ee9a0efcfd7349dd04dbf5b51f48f4a4e35835f9d8b951f34b32543b4caaf04366ea4c434f676667dbf50c21839706e394ff
║  422d4c53c33ab7d7a5641db6120f1c2f44d4b446eb914e44bf9c50124c9dab9330c6fdcf1999b4b9dd868a4e2f99d60bf22b91d325148c79bee66faa8628885c
║  8165822b8e71fd91b9ec37305fd0131592a4c759dcdfc37360b201c9ed3d2655afbdd95b0fef29e6b4c00611a91f84160b3eee1da8f9df569703eb975ade16ca
║  9252ed11bcd08c14314b95555cad3a92c296bb0714098e5daccd1f5c4248a62fb5b6029beb51ad16793c06ddd4a2b21c3d6993b4b611fee747a67ff010b5c167
║  3f3cab2d82b15c513fad1f9450c69c178f04cda6e4bbec7b2ce2aa0292638e382493cecf205819c0aa2b1abc1b59759e7329a37ff08c0560f0113542060f90da
║  8c08b7690cb307474d3f899c1c09fe18cb8fda9cf02d60ce5a1b55faa3e07f8d9c79f61058427349808379f768a197d8dba5e7a5201001df297fc8a03c636ef9
║  58e6276c0481e0ccb185a0833fa9431ca43c606ede0b88fcba3ce706f93fca0f7d8587bd63fb6b1f73c88a27bb4ea6cc7659cbcf076ef1b9e36e22c1dcf51617
║  6355e1cffe44528ed787b1b622645a6350e58ef44af5d21a680775f5ae93ad3c1d131298231f55c02c09f52b209c4ea48b10644fdecefcc524916b117630d930
║  711d9c09b2bd7cfb12a0cb9fe9f13361724f0c3137519f34737acf74983f89c6e2607169ab549cee8dd1d19a1078dd1db99c74e8fca4e70c16c7510cb4ae0ab5
║  8ee0094918d0e810d3e67f55540f83559a76c7fb716211d1faf99216fe12ea0b52c92f92569ff5f5a99ef8cb06b7d789695246f9bdf76f8ea33b735698bc2ae7
║  43711f8e521cacf49660962dceddd35a6ea0e721184a8f8a570848e5e565eb646690dd0cfeaaddf74531f6c156e8264c8f9e94ea9ea7735ba70f8d2a68320588
║  2a272f77884b65ac5f5671926273c016b38ffc82d2912a5ef1101926c05e10665a2be195e63b9d05c10b796500968c4d599c488c728316206055f0c3a9514b6b
║  590692d98146a420e33284479d61b9b7e640d09ba54e6fe6d51b2cfd38a54407527adb1bd254a59ed1e732331aa6bcb728ba1ce9e10e4c78bc4610012b615a0b
║  3bbcc293a25ed778721eb29f6b21db4594689f1352d9a1d577c878b88b27f3714603c93594e8b6c5360364c4383d039f5ed6800be7c1e36aa22c7ce8503f05df
║  54e2806199b8c62a299402e95f653935944cdb9184889e28d8047848e3da33fd16dd2a538ad20d7c858677166d58beb3de312fd1f4722a8339ddc26a0265a4cc
║  4840fd09046775ff329bc30dd11127d408fe6d303f19a486ddae5b7bdec7a6d211e74ba80e19f5f2f017ffd2beae3418ab4c6f87701e74b590548d1a5959673c
║  1d075ac87674d31641ffea7188c306905b83572047c7eb6f5a1e71e79a614d4aca152f97f470332aa8d2ac641492b5eef823b83919e1581e21d780a570855789
║  e37d3a7b451261d3ba8ef27747aec55d548793e8edb3f17fd969a0bc026c3a1eff1c793d188ad39d59054728a369b98307b76c960be0ad22845427fe3deccf73
║  656a5e4a93dae95654f6f73fd9e64e9aab91a5dad60888fce81d851532abac81493820e246d48a89ddc650f0572054f3f62062d398d0440d5f596caf4a55ac5d
║  74bf6a49ec02a5250b86d04f8b1f79a9b847b980f25a7c88d2a119749d9f77d26687726a792b7ffb19da62ee00251f437c3d23899f6de22afa4d256c9bbf0b20
║  9dcc263a429d94794331d92eca13a6f5a8c10ef155a83f176374acbb93e68b4139b1c2676f10ad6b46d3636afa889c031d5e1778483f0e488f36cc7bc49f1e82
║  0c60c317d10d1e4b1827468b3983d332940d8dd05d5642d4ddbd31f6532f88215b0d5eddd474ee4e2b5aa47f9ca65c85d016b42c19a3ab2cbb0238a5db291e8d
║  e2bbcacf8604017a00521390d66d477a55aa5de2a88f7094f28008e8c953eafb5304b0fe55f5453019ae9a66a2ae52184cfea7fdbc8cc519b172ecf0fff53948
║  9f5784668a01057aee76530c44fcbda977e2d28dc2feb9c1a61c007d4c3f343ac526e143ba8bf4321c3b1a60f2b45b8eb12d0fa170e142c503d9ed1e1f15b0d4
║  debc064559a7338223cb49a60960a389b73d2970cb2a20ef817698a0a87f93ac50df731b9cf09f8bbdcbe1eacbaaf24875b73f16280e2ca296b13e07c8e46a5e
║  0f3a6d848de22d396e77797f989ac8fb1e8990c3d3f8204e506971757fa7e0013f488a91d9e40a404778ace1f6f81e2341797ec7f839636670ade80000000000
║  00000000000000000000000610161f262e353b
╚═══ 1 ═══╝
*)
