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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fe0f44edd2ca57eaf49e752b8ed6c4dd74e488753cd49d0f61e656a1ce43852fbbd8ae893ddda4427dab6ffdc8923aeb517724b6f709ebee93ea04f35571300b
║
║  57fda32fb864f0302f882d9718577e01fe79fc34cbef5914a7a6747a5ec92a2a2f07ba511cd24b33ca127588fbfc263f6460d0aa1e37510193c3919eff1c4651
║  963ee2af008e0cd1546a4d9054b6dcc29db82df5f08e9a9976ee7470e91f2c6e5e04ffb9ac72f9c5e1a5177a810ccfd8cc6cc77eb60425e640b1263b52387e3b
║  4ada558844b36a26db6073a4c28d9e015ef44f2d0b0807bc1433ac4a882dacd77caf070e075f307c40451e0f1f3d317d074d42a9a94d9e33ef1a68b126e9c821
║  f1a32699356a65ae3525a1379b784e990758570c4f191a8e7490d9070296b217e4b82444faf33a5a90bf0dc4bfd0432f1bad6080b4253cc08a4924666e712d9d
║  5d8d4f9f8af01170d542e67e977e4fdbeecb0f902b2f808eca4fbff1b5acfce93fd260d592aabe73de819e09ecc401cd671235a6afd9fbbc0b0d11ac029080df
║  4451605ef9c87a6c73209878f650cc7910c5ef741a247006baaec8d2421caea9dc9ab9945215ec79e96ef1e4b7fb94a34da625bf1e34d82c96bf22184099eec0
║  fbe6717771f170324a0709eb5d6fe64c9b680958c5daba0d3418818ee6c582a2d269b72e583bb01ed9dea53e31e3d585ae0a17602d6ef0d15962b1828b800f25
║  dc101dd34c3e37cbe9220105e50be4ce3dc70491c5003f6ca77bf3baf968ac59d8bf8f78746d2a7787e4fe06445da4879a1c05ad25f444a840f2238a78924035
║  b20b7e000b94757c082b22e1fc3ca24e8cb3803c95ea776ee805a6312940c0c6162c8962109bf0198a4796baf68f08fc400454381eadbb26a4a9f1247fe8adf6
║  416f7fbecebb7a13be082aad136d6d30610c9a917f74b9de43dd9b30d3c12ceb6ed83b5d7a67f3b165721df3e2265ca3ad1dfcf70a4ee57069bcfc5379001941
║  565e41ac8460191ae81d6350dd317627c8f76fdfa0f47a351a31e11a3501b0e9991aa929103257c77307bba484b9ea9d5ae50475c7f97008af5300b092bb0148
║  cf1012c45f2edb5ef2ea731d81332f5020173be7255994c8dec67fa79dba304c9158eb6c39799a8e5897e3e831f2d1fe8e4df212cc220cfe457fd1923579a463
║  e8d33a76af72eab997df05a3f6190c83630d0999b73da7346cfe40a474f556f3c0f35ff45f4ead789941fc66a608ef384369fd85c26f9e32e3ab8da3df57a67f
║  4e49098ee0161875bf95105e556351c0e101544648a73df7bcf752e1364d88fc1e8009ca14a395788bce91a179f90e5b24a579ef2db85678cfa117f88544d391
║  f130e75bc6d7d401157cec91d3d12c61b49be6bc5acbce40500f581e4d1d1e2716689703f4a02295cbd5b38d9125e5ae7d16fb51b57e17dadbaed6fb2f02ea88
║  013addd3b7c859852592604f4588e2c0a66fd412d5708c5ddccf69f4ffd2457b6d0a25109417b9fb957c64de4260ae6a0b2a430ecebfd0c58393ab93705b4e2d
║  1e7f54250b96af56144078687641bc68cdda2a42759d0360c17e440df796a881466c8c1c6ada7bd7cd19935ed210ead2b0807b12abfc6b1489ee066147fb4486
║  0ee4520562c92329bcbac4b44c1eb38639a36be7c0b99a2bf4478d1886d0fc1e0700602788addc0f71095ad86a358d23f50870f6749f7dc9c581f58ccfab2d9d
║  acd6f96288f69a64af14be8966ebb68314225cbc986b20850a14fe8615f54fa75e10d7b9fbb6a057ba1bb7fc5a8c014cd5d8522270363285a7d950417bfac04c
║  d0f4c0edd929a474cbee75ae4b81ff21f37b10b312ab0f2d619dfeca13732a9e0a0043359b878dbf47945739229207527878be4310ccb459409915e4ea0c8f95
║  7a45f61f7a2032dac0027df65eb274e9065a0b553a7065f13169623eeee5fe404d0e48362e392532878b51102c8b65db2854c8dbfdd00ec5f691ee8f3be0cbc0
║  93e3413d0c6ddf9bd68c099bf8272e320f18b9fe11c885617461c56223ed6b5b1a8da558bb62ad630753caa7d12334a969db223f2d701d3d1fca3d8243266545
║  b6e7473af26cfdd31747fc6b9edb01edb04a3e6b32924752c132abca82e7c8bc3bc0ccfc6786b822a9785656085958cc09345202e23cd2ade6a7e0a8a0820bfd
║  937812da79fb94018df9e20f3939498b068d931fa6f70220c3d45bf04d159808fdd017cb923e4c9802c34c129cd65098b0cac082b7948c647a4e8c78af92e7bd
║  9ac4f15536a0f2b7641e9643343cdc4f70a93e6410b093ea1cc7b847dc1b071c2c65abaf5fe1ad810c7c7c199543e374fe88642ff8a64f96b489ba9dda0a6c4f
║  ce37c45507d195e3015de579c444b11434c56b965eccd9372c67d75c37ff2ff39f53eed7cdfc74812c7ca448116ef8705d93781343665688a04714ce1c8aac15
║  fa7eed8c66a08861a6aec8b0662c3c8e70cf3efa4e28807366d0207e80f6ec707e7cfe52598c79e8a84e2be2c5234f6caedbb49a79fac8edee9886794cf675af
║  aebea7c659803628e1128ee6d0d8aa4d3fe14044830383c210f8ab701e8126a35dc3899dcd18c35f317c180a9ac66efde2109139078da467ee9fba12b418a559
║  7d2f8f4ae17fbe1fde8ec5f0a9a8ffd1687736f4b17915ec902b3ea62385e39a1f9f06126de5d9c1f8e5c09010f9bb8e8a65349f69a0bc6e7dc13c8d461bebb0
║  ba36e70211670720623c9e7850cf58603a398ea4624f98128482194eaaf5a5a68bb166903c9848104a781b9303dc7a5eea5476595539891a086fb24173ba63ae
║  9b59ae63c5abd7c78330d333a7a3e640956ed737214e156eb1eff1cc0c35f217142482fac7d174b363f436f2328550f4897ae6109b5161d088406ef70051385e
║  9cf966ff8900f9feafb8f9ea2956c60f7558befde3bf799bdf10da1162b8281636e93cb19c66c1002246218f1154af43a62ca13a2a2c806d695485714f552d1e
║  516106eb5f7c99741a2d5065f677df8803ae837c7dfdde01958cea8951cdfdd25679f29406e154df00960d5a0c3d83fdd95abb576e9e7255919f441551610737
║  20bebcd1ce5508d1aeea12578e3ac659e162848dee06ebd580e359d03f35e6597c90f097f3b7afc19e59eda22259708c676921a29f4fb8db6e59880595917098
║  098111e19324ca3648fdbcb1a68fea8bcc8ce0dfb2ab7e6ad9ba97ef8f6b66534c7db6aef4e7d79a3d457f53f6542041349cfd1cdfe334267ea3f13a0dceea11
║  40302bc742f3aef00855bf1b31c7874a3cb52b162f0ac9e392e2bf3ec54f05292d0b89ff3cdf0192a0529335109c5cab9f11b9c30a001f84abeed4a9c04c47e0
║  55a5b938312cdcf90cce9e644b3e45f61dce25ea40d1fa3540e968630e646d9ac19f63fe4b7ad6869ff6a2852f80d2fdf59882fe6bfc51dfbeb50ddaa4edd6fc
║  7ce66cfe328cada3857e9859921fde872f5741e0ca90950fca6330f8943af6d55cc3f926bc9d36ebeb11d44c36eee5b27f909135838b65f2c7c53a9c27a997dd
║  1e4bdc46a20417d4531cbb1194e135a292c21093c7214eb27c6054ed0ab7282d7f3f2aa4f8c489f0c1ef22c26c7ce0b8d7439e09c4905263a39622ee353af418
║  a61337d7b5b5c4517f831bc8443b14d370ed4209d2df069a94ded51d10e7bc51b75971f4be3b5c9063c829b9266c98750e73bfa2270e6228bb6244d1d14a25c6
║  c2f93e6061a48a583e831e422d5343c8c30ddb9c1d5b7b1e020cbbf1f386a83ffff81a27eb0b4d124c77e731999e2e905e647c01f465188d67c45dd73602f8cf
║  12db67462c4abd7bc6c2a9110a2342d23e27d65f75bafaa34ed0c650acb52170e4335085ee28eb9eb91cc4f31354c45468e665d0d69498b28d6f71e7d5dbc1c9
║  ecddbff5cdc6895ce4370bdf3030aec55b161d6ac5f968f747f9c16e01d01ee57c39d84b5faec80aeaf90cefc272c14c3aeec6446c457b14ffb93e85abda16e6
║  d8f86a23131fe4b83e4dae82e26b1657acf654776042c44396cf524d8421b14bb6c99b98af5fad4b0243c8392de5e6b19b9ea4456f92bad04ce6cf38597f9893
║  b3fa639b6ab6c78ad1ef4d35e5937ff99819aa96fdaaadca01e78871f92118334e15f3cc68749e47494fa54e6530baef28460a19624277426b45b39252b547c1
║  12677c91a891d7a6e9c1d1cd34b4804cbdad264bd502a2938bbcf36bc05c4c6e8dbe38a3c1b91ece2e9e011d4b876c71f238a1d01c016e355214aeb60472f77c
║  22cba709bb44094ae2942653b6a13b265f672d90b2c67ee19a1526f74c06bbedf68a8d8a0b942a13a98e32bd45a00b95580b9ccc632aafc36bb194a98da5d26a
║  c6b9cf4fdbe956c67a4ae83b0174a3602156a2507c2780878d0ac11b5299e1787e1ac33f746c0ed5c39f633e147accb27e70bbf8d991a5f52da41e5f312c36da
║  9c100d060f35c32bdcd9a08cb79cca89e0452262d0e8b97b8bcde0c4b0e259f64a795b1c66464eb8fbe9f1b23d14e6c8d4f74fd5bd05b3068965cc581fa4bf78
║  ae4a954fc7bb1f27c767e5d8578b4e4d5a44166856e98cc8353514e092858c6cc21c62c6f87bdebefdfaf499204d77109fcec2aa8c643ee66cdebf18232fbe2c
║  aa09888d01ab75fd085269467dcdcd67e5a378e822c340ade88fa57c97e20653a48b8ed5bf8b53b3d479b405f4532f1e765d33fad4dd9b18a2b21f69ad2d5f88
║  ac67d6fc84a5234f623ef7b3e003b41365854404a049b143fcb6817ed859187f90ed5591e68c54bed806d9d193162399ce0db4f4885f0992184aaa9c0cf1c730
║  87108f293009cb287946fdfceca71566d338061c59c0e3766f23d5e957f0e3863c9dc4f0b6f8a13ffc4ce20f85a41e0d9260fd6a2986285a93e6e6f1c3159dd5
║  39779dba6986b6e4c9e0cfa7b245fc304aade6b426decd44bc06f21ac6aa8054b4e68808f6168e4bbb0b7caa9523160e6e718d237e393fccfdd0ae26d43280b9
║  1ac36d8febba0fa946acf8e518bc33bfb2faf99dd22b6fb587b8f00881cf23ded0015d4f46574c79b44f98897e6dfd43289da3f86fa3822aee1ce2dafd583a0f
║  577f694e1293eaa6836c85ba81bc0b8c62ad203b85011954e525eb3c8dc0e6de512ddb655f019a3f803316e8e60a327f74cb2c01f1956e3990674a23104bbddd
║  76b83c8b35550db4ff1d3ff2210e4e6ee01394a04640212ff26396781ad58c4674d9316536f93c0f1c7a60e2e9b2f6339ec7d590217e6a461dd69baa2677080f
║  032fbab0e80312fd8aab83f8466d2e4d232222efdbfc1a78d87ff055944d793dea11beb704cac2fb50a9dc45d03d6ed44e94222065e91846fb5fc0154aa1ae6b
║  04599fedd371cba71fe5892beb9d877faebb66fd4d11a437bac75747e7b473e5d7dba693b2995476535bbf8b403e31e8bad2a703fbc6468545854d7a4dc08aee
║  4e2a38311422b8d6c63b69a0c91639a8c24e5926f2952ae4e26a3b6b0e11a87ca6dc1fefce19ab78b5e250620491e238042a718162fd7bbf96bad553268774ed
║  632880c491174b763bf1a6a6d25146277076d78556f5fa6ce0e55133a9406831a4a5731f03301c23bb5ea20362b07585ec258fb50e28794a06563dd161ee6e87
║  56e7b4eafdb2a40cd0a25f998e8ae15d1f0b0e16bc39b1c9b7b4ad8324ac7f9ae5e221577cfb48b9af029677b564f2a8a19dd18319fbdef9cfe812aa2e772d0e
║  b19b9969c70ee7056a3a6264520b9e23ccc7d38e2185bcae706ddfa508b58d29e544666030f02f6e14ef7d1a573417e5c677e7a67bc0a71256399dc07633b357
║  b982c43a2eb75222e998445b56dbfebee2e65d5387d026f2d87d5c7464999c0bbcc171fda17a9ed83d88253c452d5accf39494ef549892426672edc67ccc44df
║  96122f7e8b52629d2a4e7f9b419a81d4080c1de9034f22d27edc7ff4ee94cfa27db9a81835a3d753f053c631bf2b5a0cefbfc031ae888873f7204643e89e3e10
║  7900db7d03b65a2258e51231e286570983f59549b18e6db8573af5294a80bc3d98cf573ef5a11b3a786e61f30afacb482811e4587deae0ba14c64a2c9901d1cb
║  6ad356fe10a1c3dd2bf373b3bb2ece4bc1f5f539c00f8c724aa13b23a234c51fb7573603d4ecb1c5dd081a1edd514ed1251f2164328e37762b47450a39cd127f
║  443cc615abf22b2ea44ab3c3d8ecce68813c7fdb765db04af58c80ff71867b32f5e865ada4479cd1376a48a3a56ebd47ec52e73d13a89ae5162c54095564d69f
║  21020b5b039086da5f0b4722f6f168ce41f62138fb6393aa3c86d3399f719e1429d108253263d003323541c4221c3bc8cf06d5153a8f8c91aa982f1566a53a60
║  4b4c5363c3a7f4c58b67dd7d5999b0ed519af90d0dc3c1d707aefebcb5531a2edf22be98843820ae3ad7841e743b308cde119180696a5c2a0bda32e32139a096
║  0a7ab4afd62bb06a47671df25d635e94ac46c92bf00b679ad606a4249378e0d30bf70afe80f802e29152b6da1fd2b9777a596c88ed72d90b9983c78f022c018e
║  0d9c020f5a707898acc3ff196ad6e1fd38429a9ea1b0b2cdfa28616f909a9fe1f81f2f91d60e436c9eb4ce010e393e5aa1a8bad9ff0000000000000000000000
║  0000000000000000000000020b101921252b35
╚═══ 1 ═══╝
*)
