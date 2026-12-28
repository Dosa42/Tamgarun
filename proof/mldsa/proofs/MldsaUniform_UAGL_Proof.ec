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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a2f5500ad83b694cce385741cf19efad84b8c0e7d59ea791e095802e98c1cd157845a170b7e37b02986fbd608240c24396e969bdad075e29a5fc2bd31b146807
║
║  e6fdcca63bf2ff1818afe03a837ee53704a188414543dae744b52db76edee2696fa25ca438e8053cce8bc23d4c7a0e355dda1a7ecb126fb87dd69061bffb1975
║  ca56f8d752d75d9e01700175d6d3b4e101d264dbea02c9e3926ead216cfdefe33141a1bc1dabdfc203c6b03bc189829557d5cb0cfbc0967ef1f9193833b83dc5
║  13b27c27251038af84569e8bbc4050f910f656758a14b56aa153adf4f2193babeacf1e91c46020129ac6377acafc79480ca8fc789f5d8b35efa86c767cfeef00
║  3956db65efc9f58419b56d23cacf160fe14bb9e67856f4de89c88d4864ac7ab1d5d1149b3dbd5cf9b5f4e1d626dd72af87470e749f84803e127127389b0cbff0
║  4c9e1ed1dfb0cf24e38f73534a3e4a29aefea0939374dc7746c50d39a014ffcf8d6021f516b41eea2ef7d00a02edf327eb68e58503e1a9c24b7a96e0f6692fd1
║  8b8cfd9f3663c5bf9548bee6c87fbb2f46f1c58423bb56226bfd892827143dacdf3c1ede23cf7b0a7947288cdf5e2cb2c0251a4a3731a0a5d33a8d7e09b1c87b
║  62a84ff496dc9f0c20c15960c8d841ec69d58fc8caa41657d506dc6daf135aaa9185bf82906781463ec278dff0e0433414f4edbcf070d49fb181d88bb2fb6286
║  421c06ca263db0402d4a9ba6482c16f06e9e9f412d5abe1d6fb7318755f02ee7897a710aa1155fa69a11c486b8abec3b01dc83cb80773cf45a283147f8dbd12b
║  7ec856fb05b23bc4f5dde305068ea65e719704b8fee23b8a8212c3837f3f9b387ff3ceb072e63a0063361a398c6198c1a40f26bb4f95858c2e4cb55cca910c09
║  1b5561ccecf31646212293ee29391965eeb5779a5bf80263edc51be531fd77460e2ff992cd354b0541603ca8bd9df3a17bfa2e1857ac03ca6c95783354c19cfd
║  0a8650667269540be295caabc1400e408dd26981731dec70912b95cfd08efbd6db368aede9396e98b6b12d863401038fc763e290bb1651f501162ad3b7922b6f
║  0c57279f06f065486ec75ec622d21cce7a37d0a8906382a476ba7c44bcef19bf28bb961767ffd9549380fc5c92d610a80dcebdd36155071b0e1f7b8bd28ebedf
║  46c69e09df24bde60e2916aca547173623e61629a8f066b3a4fe1ebbcf775e2484d3f817e9e0011d4455842929f5148e8e4d30fa8c4da6b5d91dd607685865e2
║  4cde7e205d8e09adcf9665aa70ebd4548c8b2eda8ec72a2995c7f9cb34a5527ddcbf9c282c3209f9a84d94d19342116fff1171f830a571fe57f3d081b74bfa45
║  f01807a3b4928f1b041125337004a47e0040a2fc15ccdd30cd8419577b05c8d377a0f2205f93e7d3c66bacfa25d7433a50bbd6ae3e188049b7a26e8b5edb8c96
║  9fccc84b72dd32aa552209bb7deb795568620b1145e779c528eb9cb6e70fb364e73650ce6d0ca0accb1cb5adee6cff5edae1ed691819abd5a5640dab98011723
║  8e0a81a5945b1b29a599a9e6549dcc73670fd43d0845fc4fc7cf71903051ba1a5670a6df09bf748daa91771971693de95c3ca60c1000f8184435699b775dcdaf
║  130d9af015f99e7814ec84954ab5113f1ac74ab56f6020021fad0628688a3204b3456efbdca5056f4627f65656640fedb97b2bdb13cf461ff4c30a89f4834177
║  82eff77b6c7b0d0c5db00db272d76f60d2c04234d0105864dfd451e8666091654317d6ad84ba2c59a92d03e4bcce6cb122d954147470d12f66cc5bb71826d54d
║  1c45485016b2f0fd717cc122e0d60ce871e45914eb98920f1c770b759709db863fc816b07015c0fd140f0675f90f9de06899dd1dc77473cef5eae6911bd65709
║  54f15ee04c7bc805f8e9511e5a863b5a59a681cf0752a8e3d625093829841608c279fbbc91ae4464a43223e68f8b28c895c56d78abf18cc6c53296f780213df6
║  c7076733f9da4742b518b6ca82668869a72e059e8b10633a7a82db21383b74d832727576b2543ae1e4a443bc550d07d36b917bdae98a2560e396338716248002
║  5cdd80ffa908309dbc55b0fafa857bc1c3dd9e95fab4b9db7de2e7da9f4e3543ed63432ba4f7fc0044afc82ed3e29ea69336ccdeed2840b7141021fc18de661e
║  e4edbd916cb1ff798c33b674ce02c6e0b1bd6121241fa57c7715953ef994bf6ae7c91b1e3dea913ff0ab06e81b48983cf1bece47608e627b5df0351c42b50922
║  c4434970524702c18136907c135ec8e52d30108621404309816b520d89fab478d0c85448cf683133bba3191d702620773f000379d2684f4cca323aa5dff41457
║  f72005cc3fca931734cb10cc74d6f780d44bf50cf2184c835f77c908182a49cb2fde7118a4ce1d41dda89944be5e6e91d17b19f40af7331917fa7b2c26f010be
║  ef502c43982f2f01c3f2a88f7ceced927f5476a2bc229e6df759d73779dfc554deb9faba695c2f3f45c98e9f7b4ea9b0eea495363c4278b9daded8005cc9ca9d
║  76e64068800d473ad78339624cfed5618f7a679bed33a16efd53cb9b886cd6625e92cd105bd2b90b6048923fce8241389f12e8ca95d6aa3c535a8eca941cda6c
║  88555919f3138ef76ef426fc03f6e1390b80e2881d4960da93c4727319c15ff92199909126217d0aadbd0231ab766b07a1e3f9a5ec435374a5f01e586382765f
║  4ec555655ba5c68f2883d6ed1225d844d90d821cd9d1d5e1ec215e0dc5838688e9a87150760448d0e7b978618940eafe4eb619298b722fae4cdf1aa73ce58c90
║  96da939f1cd0f076cb4e7ee492fa310fe926ecdaee7c81cbc8c8de3cf850546d59c4d800c27b27a7d42d177c9be9f9a31bcd5fafaadb8f3808a7cf6b03cf1956
║  d5de0fde1f1ac8c6231eaebf60a2345dbb8efb398fa523a02629eb527c0ff5d6bcdced9aee1c68753bc2c58ecba0a3070867f7bc1fb8cf94ed944c665751cee7
║  2ad8375e314678ffc6d72e5ff1a9554f8612da7beb70d6c478cbfb18f47203a30600016ab818f419df42ddac5770a005fed44a9cf7dc300c7af88e2910f9ddbc
║  c75553a934113dfa6b0911dffe9f184fd7cc196fb086ee6ab8aa7fc21018a1c9f68c5dcda8a51f8b9c03306a1cf6463305093817cd550a9608f8c648ba5d0bde
║  1dae5e8a275fe1a1aeefe20e0870d6b345bc4386c998895e88cd2f82672390b2ad9ccf08d775de8dbd985970ab7c11dab1e86daed4d18f40717ca717cb6dcd0d
║  8af4069ae3dfc295aa63c047f234ab712d1255b4ff82eda22133143e5a72c03f576ab8b2295a2e66b53bbedb2e41389ed3e9ce7c63ca115404bb0ab4db1bda25
║  c86c04a3bf3898ec084c63a14ff6cd549a2a2ccde183c7087900f6e5f3dd03a6361e70f952cf2dbb911a276dc73f2837fd3b2f700fdffe5b20bd22bf18d94eb9
║  111c06e6a7317676a196e07945858e5d7bc346dbf6de24db3b84e8bafc7f5a13ba3f6330e9394b3c5fd0ff1d100404417ad83a6ca33387bdee740384277d1803
║  0bf9285407b2a5172ff48b862dd551724335399c519d2dda52b77de7fc30cc4804b981e81a68186eb4e4b6d80bc2b124b9934d793405eea8b5de1cd322769ed7
║  f6d8ecd81a2dd11a85c780884f03f4a630ee21c6bd617ea609cc6f9a9e019fd4e13cad8b25d19a92fe7d5237c391178a530448bdbc8c00d321fae8c5f1226050
║  6b0eb2446fe666c8d6a881bf45c5a34691697633b1b097d0dfbd3de74608b8cbdc3db9f4a30ae329deb8a9637f1149c3e825f6894a670f5b2445104e3a7fdec8
║  20580bd17539d0a3e503ba1b7bf14b32c0615a418f35bee6751a9246af8c6e3ce1a7aed4d4d89fab0208f6c40449e44300855c49f343838382d4dd678826fa5c
║  19b3f3114c9ba171ba91cc124a172751b0dc4213aadc127e463629a8830d6f5fd3e42ce757b08c3dda1c595877e95f6ed7b8d52c2b6d63068fde9209af6b45ae
║  10041af29e12158fb0284c6e21802402c5e8c1ae5747a03429e6f7bf083058e8084480f8854659cba968d0b45ce57413d34e270037d196e6ae22d73bf9fc42a1
║  d31114180c382c5b5b45724e9d68430af547187d68d0efd166013624149ef5f37d47f24fac27bdcfc998344e941cb1782cabd3bf6d063902f600f194a0b57b53
║  d359a7d6e8ede4a4dd870731f601a1a91e30d48cb70dd908fb2991ff7a56f6838b30a41be0eba52cb28314bfd1dda8eada935757d3de27fb6762540472908250
║  5a2203709a73a8ac3ee62062e16cd978ff8c60fe31bea7938812c67dd084ef6d98b61bb8b10cafc0656d95ba4e7f6b17f3a1b1f25f7746d6b45f930d5e95513d
║  0b3fb44c1ab96c7b1926b1cccc1ec3adfa054b176f8eb778f92b8ab4c393530e9b8c2eb1f6b211872042af2021fe15e8fed7a9d23dcc7a971b558e1ce671ee67
║  c4492d1986d73f75e98de00d8ab992f0b09bf603e79614a8ab3c49d2fc2e7d5ae878d9ac7041dfc810020a36cf81566e5edb6e055a4c0818c557028533b126d4
║  87a8a69ade3fe8010286d5a18e4abc7f4a5dd11c771305265b0f452421df7e16a1ffc56b0f987bcb1f9c05552c2cc5e01b00bd5e5b14291927d050fe120f0d9c
║  9c81e2bfa8ba1f8709a3b9f31dfd8e6c0c48d555d9702aa9c1da6c980e08250dc0297f8b4a9587b1498338cac0005086433766ab5159afd2978c7b7d49e21975
║  e733d2be8cc065a806875b586f402dc8afa926169cece79acb2504b870f15c00a2d1a0511321b985962518dd16ba48c718a9a9a201f150cc1f34a1a8aeb8ed2b
║  86d211c307b1cbdebd5c89d5083aa2bfb88e37ca7670619bd453c2ea6a87d14d73145083fe502cbf8aef55021faddf0a37caae0dd3f374c9bb90679b39148c5c
║  2210c21e6c91450f361b10891895e0607336698d105e83aee03f03fcb2a6ede3cb1705abecd6422f9428577960eee28a8e120db2ad2e70aa2f16e1e70e313dcc
║  52ef74098a816367a61219234438559833c9accdd77d4f841190279ec88797a73bc2fc36b3f1105f4049f617307c4f2e697a22fea0f71a7b4eba49a976562571
║  f916e349f4a3ab500a8ff8756dcb03ec0bd1e60c594774e2bf68aae60e1145fac3b3c71ea1b9b83d030013e7ec01aae14d6d45ca0fbc5cd15ecc19b5390dba87
║  207da54c723906e9f355a81c306535a4f7913b862494ce950d42dd426391e168ada714c6ec5f692259d244a75e07925cccc746a206caa7c8cb5014f5fa70ceda
║  7aa9327b95dc0fa023b529e864f018c8abd882258da2692f09791e6bb5fd56bcbc55eba5ce7dfd930f8d9485867823379c84e766dded6cf1d0bc1e9bade23e89
║  b37fe9f514ef0533ab61a7b6445b32da0f3bc278bbaf374262303ef7a27f363cf479226e613540548f81fea5f1465a749e69c1300fec9982c43367b01fe12ca5
║  346ddd8877189eb9314a014f34bf2c96c0f5fab1e082af761864375de602c054a14dcc9f1962c2ac978cf2ee41469734b51a2e84a5ddcc8f9655205115c1ad37
║  32bf5dd4a5a514d5f7fc8b59dc18ad95a1024dc6197ade5950a5793a65ef14ee487def0cecc2e9b24850f5aefab31811e73eea2fe75576d0fabb22d7345d793c
║  e89a13a2573f03bd4c760412d8efcdee796ca4824d951184f253ce33a1ad544e92479ff0cdf3f005ad7907b3cd15d43816000a622d4e6b124451e1286694490b
║  2de703476000396046d763a09d5d449c76258b4246e9d6471770167347db1447730d9d6c514d3ff0a5fa84c176055bdad02d712071b2fda4738f12e4a0dda567
║  148bd9b413354c2e73241e97766850c20cf33cca03da044538b4f63363a5a81c6be334ecf1b857225760f8b0c3697e3b314d524d324354f0ca1d521dc90a3ace
║  c7dc381734260dfa43906de2d2436cc0c7cee800b0e4479946c529592bd8cd55fbac64fcd33d5c2312a923273d48ceba745084d05122f9a708aa1b9c543bba2a
║  19fdbf2335de6ae6065656b4ad01b0d7b69f5e5532d0dca0fd7ec4d495dbeab2f02f7cc3c2c856d5fa8dae2ba50a8bb8eb5f97a67ca6dc696c56d8aae288f27b
║  11a8ba19df95bcc7565c93f7523621a147de410fb1ac5761f043735b9c016dad50fae942a5dd2df460f344473cb2e972201c87b0d978acee5d5bba5bbf990c92
║  e89fb2dcf0c936d1a98d99b3698927a9ce8809cbdb2043ce0a77f62be7b9a0f0565608b83a324a1b1c6efbfbc96361622f1a6bc2f5ac10c884e89f4da92f466e
║  91e968e66c1c3de37a671c967a184eeaf392b19966ea161b75eec204705adf44a9f76c986029116b46afc3939e69720ff49ed6287bc154b7f67c7579501f9a7a
║  46378d4e74104878d1241ff384bc8328e64d241089c922e41008db6e263c472762b48fd4658aa91f44cffdacb557f4672c852100569b19e055f648bf5fda896f
║  78d8c8cb7449d5d7a0cd57855a889dfaea8059b48105703052f04c0c1ef2816f9b7faae0437e5ea2834f0949edb8b0b928dca2520194aa9130710c9c0cc2212b
║  103f497ab9d3df2b357e8a8cb2bac1fe011797a0d7ee1d47506a909298affc526f83cbdff30f181b229bae17212c30515e6c768d9faeb0d9ebf84e5ac3dcddea
║  ff000000000000000000000710161f252b3a41
╚═══ 1 ═══╝
*)
