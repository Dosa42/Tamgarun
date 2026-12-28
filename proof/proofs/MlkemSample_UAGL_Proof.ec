(*
UAGL ─ MlkemSample_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_gen_matrix against SampleNTT (Spec/Sampling.ec) with the SHAKE128 XOF
   of Spec/Symmetric.ec, mlkem_getnoise against SamplePolyCBD_eta of PRF_eta.

   gen_matrix_spec   UMlkemGen.mlkem_gen_matrix ~ MatrixA(XOF).gen:
                     polynomial i k + j of a is SampleNTT(rho || j || i), or
                     SampleNTT(rho || i || j) if transposed <> 0; coefficients in
                     [0, q); frame; index and stack-frame bounds
   getnoise_ph       liftw r = SamplePolyCBD_eta(PRF_eta(seed, nonce)),
                     -eta <= r[k] <= eta, probability 1 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array25 Array32 Array168 Array256.
from CryptoSpecs require import Keccak1600_Spec.
from Spec require import GFq Rq Symmetric Sampling SamplingCBD.
(*---*) import Zq.
require import UAGL_Sem Mlkem_UAGL MlkemGen_UAGL Sponge_UAGL Keccakf1600_UAGL_Proof MlkemReduce_UAGL_Proof
  MlkemNtt_UAGL_Proof.
require import MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof MlkemCbd_UAGL_Proof Sponge_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* The matrix loops of K-PKE.KeyGen (tr = false) and K-PKE.Encrypt (tr = true),
   Spec/KPKE.ec                                                               *)
module MatrixA (X : XOF_t) = {
  proc gen (rho : W8.t Array32.t, k : int, tr : bool) : int * int -> poly = {
    var i, j, c;
    var a : int * int -> poly;
    a <- witness;
    i <- 0;
    while (i < k) {
      j <- 0;
      while (j < k) {
        if (tr) { X.init(rho, i, j); } else { X.init(rho, j, i); }
        c <@ SampleNTT(X).sample();
        a <- (fun ij => if ij = (i, j) then c else a ij);
        j <- j + 1;
      }
      i <- i + 1;
    }
    return a;
  }
}.

(* ------------------------------------------------------------------------- *)
(* Memory                                                                     *)

(* ------------------------------------------------------------------------- *)
(* The two 12-bit candidates of three bytes                                   *)

lemma cand1 (x y : W8.t) :
  u_or (u_zext8 x) (u_shl (u_and (u_zext8 y) (W64.of_int 15)) (W64.of_int 8))
  = W64.of_int (to_uint x + 256 * (to_uint y %% 16)).
proof.
have [-> hx] := zext8_of x; have [-> hy] := zext8_of y.
have := and_of (to_uint y) 4 _ _ => //=; first by smt().
move=> ->; rewrite shl_of //; have := or_of (to_uint x) (to_uint y %% 16) 8 _ _ => //= ->.
by congr; ring.
qed.

lemma cand2 (y z : W8.t) :
  u_or (u_shr (u_zext8 y) (W64.of_int 4)) (u_shl (u_zext8 z) (W64.of_int 4))
  = W64.of_int (to_uint y %/ 16 + 16 * to_uint z).
proof.
have [-> hy] := zext8_of y; have [-> hz] := zext8_of z.
rewrite shr_of 1:/# // shl_of //.
have := or_of (to_uint y %/ 16) (to_uint z) 4 _ _ => //=; first by smt().
by move=> ->; congr; ring.
qed.

(* ------------------------------------------------------------------------- *)
(* n accepted coefficients at p, equal to the first n of aa                   *)

op rel (m : global_mem_t) (p : int) (aa : poly) (n : int) =
  forall x, 0 <= x < n =>
       0 <= W32.to_sint (loadW32 m (p + 4 * x)) < 3329
    /\ aa.[x] = incoeff (W32.to_sint (loadW32 m (p + 4 * x))).

lemma rel_push m p aa n d :
  rel m p aa n => 0 <= n < 256 => 0 <= d < 3329 =>
  rel (storeW32 m (p + 4 * n) (W32.of_int d)) p aa.[n <- incoeff d] (n + 1).
proof.
move=> h hn hd x hx; rewrite Array256.get_setE 1:/#.
case: (x = n) => [-> | hne].
+ by rewrite store_load32_eq W32.of_sintK /W32.smod /= pmod_small 1:/# ifF 1:/#.
by rewrite store_load32_neq 1:/#; apply h => /#.
qed.

lemma rel_frame m m' p aa n :
  rel m p aa n => n <= 256 => (forall x, p <= x < p + 1024 => m'.[x] = m.[x]) => rel m' p aa n.
proof.
move=> h hn hf x hx; have ->: loadW32 m' (p + 4 * x) = loadW32 m (p + 4 * x).
+ by rewrite /loadW32; congr; apply W4u8.Pack.init_ext => i hi /=; rewrite hf /#.
by apply h.
qed.

lemma rel_end m p aa :
  rel m p aa 256 =>
     liftw (coefs_at m p) = aa
  /\ (forall x, 0 <= x < 256 => 0 <= W32.to_sint (coefs_at m p).[x] < 3329).
proof.
move=> h; split => [| x hx]; last by rewrite -coefs_load //; have := h x _.
by apply Array256.tP => x hx; rewrite liftwE // -coefs_load //; have [_ ->] := h x _.
qed.

(* polynomials 0 .. n-1 of the k x k matrix at a                              *)
op rows (a k : int) (m : global_mem_t) (A : int * int -> poly) (n : int) =
  forall i j, 0 <= i < k => 0 <= j < k => i * k + j < n =>
    rel m (a + 1024 * (i * k + j)) (A (i, j)) 256.

lemma cell_uniq (k i j i' j' : int) :
  0 <= j < k => 0 <= j' < k => i * k + j = i' * k + j' => i = i' /\ j = j'.
proof.
move=> hj hj' e; have ei: i = i'.
+ have <-: (i * k + j) %/ k = i by rewrite divzMDl 1:/# divz_small /#.
  by rewrite e divzMDl 1:/# divz_small /#.
by move: e; rewrite ei /#.
qed.

lemma cell_bnd (k i j : int) : 0 <= i < k => 0 <= j < k => 0 <= i * k + j < k * k.
proof.
move=> hi hj; have h1 := ler_wpmul2r k _ (i + 1) k _; 1,2: smt().
by have := mulr_ge0 i k _ _; smt().
qed.

(* frame f = [f, f+736); ext = f+120, blk = f+160, st = f+336                 *)
op [opaque] gi (a r f k : int) (m0 m : global_mem_t) (A : int * int -> poly) (n : int) =
     fr2 m0 m a (1024 * (k * k)) f 736 /\ disjN a (1024 * (k * k)) f 736
  /\ (forall l, 0 <= l < 32 => m.[f + 120 + l] = m0.[r + l])
  /\ rows a k m A n.

lemma gi0 a r f k m0 m A :
  fr2 m0 m a (1024 * (k * k)) f 736 => disjN a (1024 * (k * k)) f 736 =>
  (forall l, 0 <= l < 32 => m.[f + 120 + l] = m0.[r + l]) => gi a r f k m0 m A 0.
proof.
move=> h1 h2 h3; rewrite /gi; do! split => //.
by move=> i j hi hj; have := cell_bnd k i j hi hj; smt().
qed.

(* stores to ext[32..], blk, st                                               *)
lemma gi_loc a r f k m0 m m' A n :
  gi a r f k m0 m A n => 0 <= n <= k * k =>
  (forall x, !(f + 152 <= x < f + 736) => m'.[x] = m.[x]) => gi a r f k m0 m' A n.
proof.
rewrite /gi => [#] h1 h2 h3 h4 hn hf; do! split => //.
+ by move=> x hx hx'; rewrite hf 1:/# h1.
+ by move=> l hl; rewrite hf 1:/# h3.
move=> i j hi hj hij; have hc := cell_bnd k i j hi hj.
apply (rel_frame m) => //; first by apply h4.
by move=> x hx; rewrite hf //; move: h2; rewrite /disjN /#.
qed.

(* stores to polynomial n                                                     *)
lemma gi_sto a r f k m0 m A n c w :
  gi a r f k m0 m A n => 0 <= n < k * k => 0 <= c < 256 =>
  gi a r f k m0 (storeW32 m (a + 1024 * n + 4 * c) w) A n.
proof.
rewrite /gi => [#] h1 h2 h3 h4 hn hc; do! split => //.
+ by move=> x hx hx'; rewrite get_storeW32E ifF 1:/# h1.
+ by move=> l hl; rewrite get_storeW32E ifF; [move: h2; rewrite /disjN /# | rewrite h3].
move=> i j hi hj hij; apply (rel_frame m) => //; first by apply h4.
by move=> x hx; rewrite get_storeW32E ifF /#.
qed.

lemma gi_next a r f k m0 m A i j c :
  gi a r f k m0 m A (i * k + j) => 0 <= i < k => 0 <= j < k =>
  rel m (a + 1024 * (i * k + j)) c 256 =>
  gi a r f k m0 m (fun ij => if ij = (i, j) then c else A ij) (i * k + j + 1).
proof.
rewrite /gi => [#] h1 h2 h3 h4 hi hj hc; do! split => //.
move=> i' j' hi' hj' hij; case: (i' * k + j' = i * k + j) => e.
+ by have [-> ->] := cell_uniq k i' j' i j hj' hj e.
have ->: (if (i', j') = (i, j) then c else A (i', j')) = A (i', j') by smt().
by apply h4 => //; smt().
qed.

lemma gi_end a r f k m0 m A :
  gi a r f k m0 m A (k * k) =>
     fr2 m0 m a (1024 * (k * k)) f 736
  /\ (forall i j, 0 <= i < k => 0 <= j < k =>
           liftw (coefs_at m (a + 1024 * (i * k + j))) = A (i, j)
        /\ (forall x, 0 <= x < 256 =>
              0 <= W32.to_sint (coefs_at m (a + 1024 * (i * k + j))).[x] < 3329)).
proof.
rewrite /gi => [#] h1 _ _ h4; split => // i j hi hj; have hc := cell_bnd k i j hi hj.
by apply rel_end; apply h4 => // /#.
qed.

(* the 34 bytes at ext                                                        *)
lemma ext_msg a r f k m0 m A n (x y : W8.t) :
  gi a r f k m0 m A n => m.[f + 152] = x => m.[f + 153] = y =>
  mkseq (bat m (f + 120)) 34 = to_list (bytes32 m0 r) ++ [x; y].
proof.
rewrite /gi => [#] _ _ h _ hx hy; rewrite (mkseq_add _ 32 2) //; congr.
+ rewrite /to_list; apply eq_in_mkseq => l hl /=.
  by rewrite /bytes32 Array32.initiE //= /bat /loadW8 h.
by rewrite /mkseq -JUtils.iotaredE /= /bat /loadW8 /= hx hy.
qed.

lemma kk_bnd (k p : int) : 0 <= p => 0 <= k => p + 1024 * (k * k) <= 18446744073709551616 => k <= 134217728.
proof.
move=> hp hk h; case: (k <= 134217728) => // hn.
have h1 := ler_wpmul2r k hk 134217729 k _; first by smt().
by have := ler_wpmul2l 134217729 _ 134217729 k _; smt().
qed.

(* index of polynomial (i, j)                                                 *)
lemma base_idx (i j : W64.t) (k p : int) :
  0 <= p => p + 1024 * (k * k) <= 18446744073709551616 => to_uint i < k => to_uint j < k =>
  to_uint (u_mul (u_add (u_mul i (W64.of_int k)) j) (W64.of_int 256))
  = 256 * (to_uint i * k + to_uint j).
proof.
move=> hp h hi hj; have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp j.
have hk := kk_bnd k p hp _ h; 1: smt().
have hc := cell_bnd k (to_uint i) (to_uint j) _ _; 1,2: smt().
have hm: to_uint (u_mul i (W64.of_int k)) = to_uint i * k.
+ by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
have ha: to_uint (u_add (u_mul i (W64.of_int k)) j) = to_uint i * k + to_uint j.
+ by rewrite uaddv hm //; smt().
by rewrite {1}/u_mul W64.to_uintM_small ha to_uint_small //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Steps of the sampling loop, polynomial n                                   *)

op blk_eq (m : global_mem_t) (f : int) (b : W8.t Array168.t) =
  forall l, 0 <= l < 168 => loadW8 m (f + 160 + l) = b.[l].

lemma rel_loc a r f k m0 m m' A n aa c :
  gi a r f k m0 m A n => 0 <= n < k * k => c <= 256 =>
  (forall x, !(f + 152 <= x < f + 736) => m'.[x] = m.[x]) =>
  rel m (a + 1024 * n) aa c => rel m' (a + 1024 * n) aa c.
proof.
rewrite /gi => [#] _ h2 _ _ hn hc hf h; apply (rel_frame m) => // x hx.
by rewrite hf //; move: h2; rewrite /disjN /#.
qed.

(* shake128_squeezeblock writes blk and st                                    *)
lemma squeeze_step a r f k m0 m m' A n aa c l :
  gi a r f k m0 m A n => 0 <= n < k * k => c <= 256 => rel m (a + 1024 * n) aa c =>
  fr2 m m' (f + 336) 200 (f + 160) 168 =>
  (forall i, 0 <= i < 168 => m'.[f + 160 + i] = nth W8.zero l i) =>
     gi a r f k m0 m' A n
  /\ rel m' (a + 1024 * n) aa c
  /\ blk_eq m' f (Array168.of_list W8.zero l).
proof.
move=> hg hn hc hr hf0 hl.
have hf: forall x, !(f + 152 <= x < f + 736) => m'.[x] = m.[x] by move=> x hx; apply hf0 => /#.
split; first by apply (gi_loc _ _ _ _ _ m) => // /#.
split; first by apply (rel_loc _ _ _ _ _ _ _ _ _ _ _ hg).
by move=> j hj; rewrite /loadW8 hl // Array168.get_of_list.
qed.

(* one accepted candidate                                                     *)
lemma accept_step a r f k m0 m A n aa c b d :
  gi a r f k m0 m A n => 0 <= n < k * k => 0 <= c < 256 => 0 <= d < 3329 =>
  rel m (a + 1024 * n) aa c => blk_eq m f b =>
  let m' = storeW32 m (a + 1024 * n + 4 * c) (W32.of_int d) in
     gi a r f k m0 m' A n /\ rel m' (a + 1024 * n) aa.[c <- incoeff d] (c + 1) /\ blk_eq m' f b
  /\ lanes_at m' (f + 336) = lanes_at m (f + 336).
proof.
move=> hg hn hc hd hr hb /=; split; first by apply gi_sto.
split; first by apply rel_push.
split; last first.
+ apply lanes_ext => x hx; rewrite get_storeW32E ifF //.
  by move: hg; rewrite /gi /disjN /#.
move=> l hl; rewrite /loadW8 get_storeW32E ifF; last by apply hb.
by move: hg; rewrite /gi /disjN /#.
qed.

lemma index_step (a base ctr : W64.t) (k n c : int) :
  to_uint a + 1024 * (k * k) <= 18446744073709551616 => 0 <= n < k * k =>
  to_uint base = 256 * n => to_uint ctr = c => 0 <= c < 256 =>
     to_uint (u_add base ctr) = 256 * n + c
  /\ u_addr32 a (u_add base ctr) = to_uint a + 1024 * n + 4 * c
  /\ 256 * n + c < 256 * k * k.
proof.
move=> ha hn hb hc hc'; have h0 := W64.to_uint_cmp a.
have e: to_uint (u_add base ctr) = 256 * n + c by rewrite uaddv hb hc //; smt().
by rewrite addr32g e; smt().
qed.

lemma ltq (d : int) : 0 <= d < 4096 => u_lt (W64.of_int d) (W64.of_int 3329) <=> d < 3329.
proof. by move=> hd; rewrite ltc // to_uint_small /#. qed.

(* ext[32] = x, ext[33] = y, absorb of 34 bytes                               *)
lemma absorb_step (a s0 i j x y : W64.t) (r k : int) m0 m A :
  736 <= to_uint s0 => to_uint a + 1024 * (k * k) <= 18446744073709551616 =>
  to_uint i < k => to_uint j < k =>
  gi (to_uint a) r (to_uint s0 - 736) k m0 m A (to_uint i * k + to_uint j) =>
  let e = u_frame (u_sub s0 (W64.of_int 736)) 120 in
  let m' = storeW8 (storeW8 m (u_addr8 e (W64.of_int 32)) (u_trunc8 x))
                   (u_addr8 e (W64.of_int 33)) (u_trunc8 y) in
     gi (to_uint a) r (to_uint s0 - 736) k m0 m' A (to_uint i * k + to_uint j)
  /\ to_uint (u_mul (u_add (u_mul i (W64.of_int k)) j) (W64.of_int 256))
     = 256 * (to_uint i * k + to_uint j)
  /\ SHAKE128_ABSORB (mbytes m' (to_uint (u_lea8 e W64.zero)) 34)
     = SHAKE128_ABSORB_34 (bytes32 m0 r) (W8.of_int (to_uint x)) (W8.of_int (to_uint y))
  /\ rel m' (to_uint a + 1024 * (to_uint i * k + to_uint j)) witness 0.
proof.
move=> hs ha hi hj hg e m'.
have h0 := W64.to_uint_cmp s0; have h1 := W64.to_uint_cmp i; have h2 := W64.to_uint_cmp j.
have [e1 e2] := frame_at s0 736 120 hs _ => //.
have a1: u_addr8 e (W64.of_int 32) = to_uint s0 - 736 + 152.
+ by rewrite addr8 ?to_uint_small // /e e1 /=; smt(modulusE).
have a2: u_addr8 e (W64.of_int 33) = to_uint s0 - 736 + 153.
+ by rewrite addr8 ?to_uint_small // /e e1 /=; smt(modulusE).
have hc := cell_bnd k (to_uint i) (to_uint j) _ _; 1,2: smt().
have hg': gi (to_uint a) r (to_uint s0 - 736) k m0 m' A (to_uint i * k + to_uint j).
+ apply (gi_loc _ _ _ _ _ m) => //; first by smt().
  by move=> z hz; rewrite /m' a1 a2 !storeW8E !get_setE /#.
split => //; split; first by apply (base_idx _ _ _ (to_uint a)) => //; smt(W64.to_uint_cmp).
split; last by move=> z hz; smt().
rewrite e2 /SHAKE128_ABSORB_34 (ext_msg _ _ _ _ _ _ _ _ (W8.of_int (to_uint x)) (W8.of_int (to_uint y)) hg')
  //.
+ by rewrite /m' a1 a2 !storeW8E !get_setE ifF 1:/# ifT // /u_trunc8.
by rewrite /m' a1 a2 !storeW8E !get_setE ifT // /u_trunc8.
qed.

(* the store of an accepted candidate in the words of the code                *)
lemma store_step (a base ctr : W64.t) (r f k n d : int) m0 m A aa b :
  0 <= k => to_uint a + 1024 * (k * k) <= 18446744073709551616 => 0 <= n < k * k =>
  to_uint base = 256 * n => to_uint ctr < 256 => 0 <= d < 3329 =>
  gi (to_uint a) r f k m0 m A n => rel m (to_uint a + 1024 * n) aa (to_uint ctr) => blk_eq m f b =>
  let m' = storeW32 m (u_addr32 a (u_add base ctr)) (u_trunc32 (W64.of_int d)) in
     0 <= to_uint (u_add base ctr) < 256 * to_uint (W64.of_int k) * to_uint (W64.of_int k)
  /\ gi (to_uint a) r f k m0 m' A n
  /\ rel m' (to_uint a + 1024 * n) aa.[to_uint ctr <- incoeff d] (to_uint ctr + 1)
  /\ blk_eq m' f b
  /\ to_uint (u_add ctr W64.one) = to_uint ctr + 1
  /\ lanes_at m' (f + 336) = lanes_at m (f + 336).
proof.
move=> hk ha hn hb hc hd hg hr hq m'; have h0 := W64.to_uint_cmp ctr; have h1 := W64.to_uint_cmp a.
have hk2 := kk_bnd k (to_uint a) _ hk ha; 1: smt().
have [e1 [e2 e3]] := index_step a base ctr k n (to_uint ctr) ha hn hb _ _ => //; first by smt().
have := accept_step _ _ _ _ _ _ _ _ _ (to_uint ctr) b d hg hn _ hd hr hq; first by smt().
rewrite /m' e2 trunc_of /= => [#] -> -> -> ->; rewrite e1 to_uint_small 1:/# e3 /=.
by split; [smt() | rewrite uaddc //; smt()].
qed.

(* the three bytes at blk[q ..] and the bounds of their indices               *)
lemma triple (m : global_mem_t) (s0 q : W64.t) (b : W8.t Array168.t) :
  736 <= to_uint s0 => to_uint q < 168 => to_uint q %% 3 = 0 => blk_eq m (to_uint s0 - 736) b =>
  let e = u_frame (u_sub s0 (W64.of_int 736)) 160 in
     loadW8 m (u_addr8 e q) = b.[to_uint q]
  /\ loadW8 m (u_addr8 e (u_add q W64.one)) = b.[to_uint q + 1]
  /\ loadW8 m (u_addr8 e (u_add q (W64.of_int 2))) = b.[to_uint q + 2]
  /\ to_uint (u_add q W64.one) = to_uint q + 1 /\ to_uint q + 1 < 168
  /\ to_uint (u_add q (W64.of_int 2)) = to_uint q + 2 /\ to_uint q + 2 < 168.
proof.
move=> hs hq h3 hb e; have h0 := W64.to_uint_cmp s0; have h1 := W64.to_uint_cmp q.
have [e1 _] := frame_at s0 736 160 hs _ => //.
have q1: to_uint (u_add q W64.one) = to_uint q + 1 by rewrite uaddc //; smt().
have q2: to_uint (u_add q (W64.of_int 2)) = to_uint q + 2 by rewrite uaddc //; smt().
rewrite !addr8 ?q1 ?q2 /e e1; 1..3: smt(modulusE).
by rewrite !hb 1..3:/# /=; smt().
qed.

lemma lt256 (x : W64.t) : to_uint x <= 256 => u_lt x (W64.of_int 256) <=> to_uint x < 256.
proof. by move=> h; rewrite ltc // /#. qed.

lemma lt168 (x : W64.t) : to_uint x <= 168 => u_lt x (W64.of_int 168) <=> to_uint x < 168.
proof. by move=> h; rewrite ltc // /#. qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_gen_matrix                                                           *)

equiv gen_matrix_spec (_a _rho _t _sp : W64.t) (_k : int) (_m : global_mem_t) :
  UMlkemGen.f_mlkem_gen_matrix ~ MatrixA(XOF).gen :
    v_a{1} = _a /\ v_rho{1} = _rho /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    arg{2} = (bytes32 _m (to_uint _rho), _k, _t <> W64.zero) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    736 <= to_uint _sp /\
    to_uint _a + 1024 * (_k * _k) <= W64.modulus /\ to_uint _rho + 32 <= W64.modulus /\
    disjN (to_uint _a) (1024 * (_k * _k)) (to_uint _sp - 736) 736 /\
    disjN (to_uint _rho) 32 (to_uint _sp - 736) 736
    ==>
    (forall i j, 0 <= i < _k => 0 <= j < _k =>
         liftw (coefs_at Glob.mem{1} (to_uint _a + 1024 * (i * _k + j))) = res{2} (i, j)
      /\ (forall x, 0 <= x < 256 =>
            0 <= W32.to_sint (coefs_at Glob.mem{1} (to_uint _a + 1024 * (i * _k + j))).[x] < 3329)) /\
    fr2 _m Glob.mem{1} (to_uint _a) (1024 * (_k * _k)) (to_uint _sp - 736) 736 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc.
seq 20 2 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\ i{2} = 0 /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k)).
+ auto => /> &2 hk hs hsp ha hr hd hd'.
  have [-> e1] := frame_at _sp 736 120 hsp _ => //; have [-> _] := frame_at _sp 736 160 hsp _ => //.
  have [-> _] := frame_at _sp 736 336 hsp _ => //; rewrite e1.
  have hd2: disjN (to_uint _sp - 736 + 120) 32 (to_uint _rho) 32 by move: hd'; rewrite /disjN /#.
  apply gi0 => // [x hx hx' | l hl]; rewrite memcpy_get // ?zero_get //; smt().
seq 1 1 : (UGhost.safe{1} /\ 736 <= to_uint _sp /\ v_fp{1} = u_sub _sp (W64.of_int 736) /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (_k * _k)); last first.
+ wp; exists* Glob.mem{1}; elim* => m1.
  call{1} (init128_fr (u_frame (u_sub _sp (W64.of_int 736)) 336) (to_uint _sp - 736 + 336) 384 m1).
  auto => /> &1 &2 hs hsp hg; have /= h0 := W64.to_uint_cmp _sp.
  have [-> _] := frame_at _sp 736 336 hsp _ => //.
  split; first by rewrite /inside /#.
  move=> _ hin _ mem safe _ hf _.
  have hg': gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m mem a{2} (_k * _k).
  + by apply (gi_loc _ _ _ _ _ m1) => //; [smt(mulr_ge0) | move=> x hx; apply hf => /#].
  rewrite frame_back /=; have [h1 h2] := gi_end _ _ _ _ _ _ _ hg'; split => // i j hi0 hi1 hj0 hj1.
  by have [-> h3] := h2 i j _ _ => //; split => // x hx0 hx1; have := h3 x _; smt().
while (v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\ i{2} <= _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k)); last first.
+ auto => /> &1 &2 hk hs hsp ha hi hg.
  have hk2 := kk_bnd _k (to_uint _a) _ hk ha; 1: smt(W64.to_uint_cmp).
  have h0 := W64.to_uint_cmp v_i{1}; have el := ltc v_i{1} _k _ _; 1,2: smt().
  split; first by smt().
  move=> mem safe i A _ hn _ hi'; have ->: to_uint i = _k by smt().
  by [].
wp; while (v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\ to_uint v_j{1} = j{2} /\ i{2} < _k /\
    j{2} <= _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2})); last first.
+ auto => /> &1 &2 hk hs hsp ha hi hg h1 h2.
  have hk2 := kk_bnd _k (to_uint _a) _ hk ha; 1: smt(W64.to_uint_cmp).
  have h0 := W64.to_uint_cmp v_i{1}; have el := ltc W64.zero _k _ _; 1,2: smt(W64.to_uint0).
  have ei: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc //; smt().
  have el2 := ltc (u_add v_i{1} W64.one) _k _ _; 1,2: smt().
  split; first by smt(W64.to_uint0).
  move=> mem safe j A _ hn _ hj'; have ->: to_uint j = _k by smt().
  move=> hg'; rewrite el2 ei /=; split; first by smt().
  by have ->: (to_uint v_i{1} + 1) * _k = to_uint v_i{1} * _k + _k by ring.
inline{2} SampleNTT(XOF).sample XOF.init.
seq 8 3 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256).
+ seq 2 3 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    XOF.state{2} = SHAKE128_ABSORB (mbytes Glob.mem{1} (to_uint _sp - 736 + 120) 34) /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} 0 /\ j2{2} = 0).
  + case (_t = W64.zero).
    + rcondt{1} 1; first by auto => />.
      rcondf{1} 5; first by auto => />.
      rcondf{2} 1; first by auto => />.
      auto => /> &1 &2 hk hs hsp ha hi _ hg _ hj.
      have [_ e2] := frame_at _sp 736 120 hsp _ => //;
        have := absorb_step _a _sp v_i{1} v_j{1} v_j{1} v_i{1} _ _ _ _ _ hsp ha hi hj hg.
      by rewrite /= e2 /= => [#] -> _ -> ->.
    rcondf{1} 1; first by auto => />.
    rcondt{1} 1; first by auto => />.
    rcondt{2} 1; first by auto => />.
    auto => /> &1 &2 hk hs hsp ha hi _ hg _ hj _.
    have [_ e2] := frame_at _sp 736 120 hsp _ => //;
      have := absorb_step _a _sp v_i{1} v_j{1} v_i{1} v_j{1} _ _ _ _ _ hsp ha hi hj hg.
      by rewrite /= e2 /= => [#] -> _ -> ->.
  exists* Glob.mem{1}; elim* => m1.
  pose S := u_frame (u_sub _sp (W64.of_int 736)) 336; pose E := u_frame (u_sub _sp (W64.of_int 736)) 120.
  wp; call{1} (finalize128_fr S (to_uint _sp - 736 + 336) 384 (mbytes m1 (to_uint E) 34) m1).
  call{1} (absorb128_fr S E 34 (to_uint _sp - 736 + 336) 384 [] m1).
  wp; call{1} (init128_fr S (to_uint _sp - 736 + 336) 384 m1).
  auto => /> &1 &2 hk hs hsp ha hi hj hg hr; have /= h0 := W64.to_uint_cmp _sp.
  have [eS _] := frame_at _sp 736 336 hsp _ => //; have [eE _] := frame_at _sp 736 120 hsp _ => //.
  rewrite -/S -/E eS eE;
    have hin: inside (to_uint _sp - 736 + 336) 380 (to_uint _sp - 736 + 336) 384 by rewrite /inside /#.
  rewrite hin /=; split; first by smt().
  move=> _ _ mem safe _ _ _; split; first by rewrite /disjN /#.
  move=> _ _ mem2 safe2 _ _ _ mem3 safe3 -> hf _ /=.
  have hf': forall x, !(to_uint _sp - 736 + 152 <= x < to_uint _sp - 736 + 736) => mem3.[x] = m1.[x].
  + by move=> x hx; apply hf => /#.
  have hn := cell_bnd _k (to_uint v_i{1}) (to_uint v_j{1}) _ _; 1,2: smt(W64.to_uint_cmp).
  split; first by apply (gi_loc _ _ _ _ _ m1) => // /#.
  split; first by apply (base_idx _ _ _ (to_uint _a)) => //; smt(W64.to_uint_cmp).
  by apply (rel_loc _ _ _ _ _ _ _ _ _ _ _ hg).
seq 1 1 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\ j2{2} = 256); last first.
+ auto => /> &1 &2 hk hs hsp ha hi hj hg _ _ hr _ hc.
  have h1 := W64.to_uint_cmp v_i{1}; have h2 := W64.to_uint_cmp v_j{1}.
  have hk2 := kk_bnd _k (to_uint _a) _ hk ha; 1: smt(W64.to_uint_cmp).
  have ej: to_uint (u_add v_j{1} W64.one) = to_uint v_j{1} + 1 by rewrite uaddc //; smt().
  have el: u_lt (u_add v_j{1} W64.one) (W64.of_int _k) <=> to_uint v_j{1} + 1 < _k.
  + by have := ltc (u_add v_j{1} W64.one) _k _ _; smt().
  rewrite ej el /=; split; first by smt().
  by move: hr; rewrite hc addzA => hr; apply gi_next => //; smt(W64.to_uint_cmp).
while (v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256); last by auto => /> *; smt(lt256).
inline{2} XOF.next_bytes.
seq 3 3 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\
      blk_eq Glob.mem{1} (to_uint _sp - 736) b168{2} /\
      to_uint v_q{1} = 0 /\ k0{2} = 0 /\ j2{2} < 256).
+ exists* Glob.mem{1}, XOF.state{2}; elim* => m1 st.
  pose S := u_frame (u_sub _sp (W64.of_int 736)) 336; pose B := u_frame (u_sub _sp (W64.of_int 736)) 160.
  wp; call{1} (squeezeblock128_ph S B st m1).
  auto => /> &1 &2 hk hs hsp ha hi hj hg hb hL hr hc _ _; have /= h0 := W64.to_uint_cmp _sp.
  have [eS _] := frame_at _sp 736 336 hsp _ => //; have [eB _] := frame_at _sp 736 160 hsp _ => //.
  rewrite -/S -/B eS eB; split; first by rewrite hL /disjN /#.
  move=> _ _ _ _ _ _ mem safe hL' ho hf _.
  have hn := cell_bnd _k (to_uint v_i{1}) (to_uint v_j{1}) _ _; 1,2: smt(W64.to_uint_cmp).
  have [h1 [h2 h3]] := squeeze_step _ _ _ _ _ _ mem _ _ _ _ _ hg hn hc hr _ ho; first by move=> x hx hx';
    apply hf => /#.
  by rewrite /SHAKE128_SQUEEZE_168 /= h1 h2.
splitwhile{1} 1 : (u_lt v_ctr (W64.of_int 256)).
seq 1 1 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\
      blk_eq Glob.mem{1} (to_uint _sp - 736) b168{2} /\ to_uint v_q{1} = k0{2} /\ 0 <= k0{2} <= 168 /\
      k0{2} %% 3 = 0 /\ (j2{2} = 256 \/ k0{2} = 168)).
+ while (v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\
      blk_eq Glob.mem{1} (to_uint _sp - 736) b168{2} /\ to_uint v_q{1} = k0{2} /\ 0 <= k0{2} <= 168 /\
      k0{2} %% 3 = 0); last by auto => /> *; smt(lt256 lt168).
  seq 10 6 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\
      blk_eq Glob.mem{1} (to_uint _sp - 736) b168{2} /\
      to_uint v_q{1} + 3 = k0{2} /\ 0 <= k0{2} <= 168 /\ k0{2} %% 3 = 0 /\ j2{2} < 256 /\
      v_d1{1} = W64.of_int d1{2} /\ 0 <= d1{2} < 4096 /\ v_d2{1} = W64.of_int d2{2} /\ 0 <= d2{2} < 4096).
  + auto => /> &1 &2 hk hs hsp ha hi hj hg hb hL hr hc hq hq0 hq1 hq3 _ _ hc' hq'.
    have [-> [-> [-> [-> [h1 [-> h2]]]]]] := triple _ _ _ _ hsp hq' hq3 hq.
    rewrite cand1 cand2 /=; have h3 := W8.to_uint_cmp b168{2}.[to_uint v_q{1}].
    have h4 := W8.to_uint_cmp b168{2}.[to_uint v_q{1} + 1].
    have h5 := W8.to_uint_cmp b168{2}.[to_uint v_q{1} + 2].
    by move: h3 h4 h5 => /=; smt().
  seq 1 1 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\
      blk_eq Glob.mem{1} (to_uint _sp - 736) b168{2} /\
      to_uint v_q{1} + 3 = k0{2} /\ 0 <= k0{2} <= 168 /\ k0{2} %% 3 = 0 /\
      v_d2{1} = W64.of_int d2{2} /\ 0 <= d2{2} < 4096).
  + if => //.
    + by auto => /> &1 &2 *; rewrite ltq // qE.
    rcondt{1} 1; first by auto => /> &hr *; rewrite ltc //; smt().
    auto => /> &1 &2 hk hs hsp ha hi hj hg hb hL hr hc hq hq0 hq1 hq3 hc' hd0 hd1 he0 he1;
      rewrite ltq 1:/# => hlt.
    have hn := cell_bnd _k (to_uint v_i{1}) (to_uint v_j{1}) _ _; 1,2: smt(W64.to_uint_cmp).
    have := store_step _ _ _ _ _ _ _ d1{2} _ _ _ _ _ hk ha hn hb hc' _ hg hr hq => //.
    by move=> /= [#] h1 h2 -> -> -> -> ->; rewrite h1 h2 hL /= /#.
  if{2}.
  + rcondt{1} 1; first by auto => /> &hr *; rewrite ltq //; smt(qE).
    rcondt{1} 1; first by auto => /> &hr *; rewrite ltc //; smt().
    auto => /> &1 &2 hk hs hsp ha hi hj hg hb hL hr hc hq hq0 hq1 hq3 he0 he1 hlt hc'.
    have hn := cell_bnd _k (to_uint v_i{1}) (to_uint v_j{1}) _ _; 1,2: smt(W64.to_uint_cmp).
    have := store_step _ _ _ _ _ _ _ d2{2} _ _ _ _ _ hk ha hn hb hc' _ hg hr hq; first by smt(qE).
    move=> /= [#] h1 h2 -> -> -> hc1 ->; rewrite h1 h2 hL hc1 /=.
    have eq: to_uint (u_add v_q{1} (W64.of_int 3)) = to_uint v_q{1} + 3 by rewrite uaddc //; smt().
    by rewrite eq !ltc // ?eq ?hc1; smt().
  seq 1 0 : (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\
      blk_eq Glob.mem{1} (to_uint _sp - 736) b168{2} /\
      to_uint v_q{1} + 3 = k0{2} /\ 0 <= k0{2} <= 168 /\ k0{2} %% 3 = 0).
  + if{1}; last by auto.
    rcondf{1} 1; last by auto.
    move=> &m; auto => /> &hr *; have e := ltq d2{m} _; first by smt().
    by rewrite ltc //; smt(qE).
  auto => /> &1 &2 hk hs hsp ha hi hj hg hb hL hr hc hq hq0 hq1 hq3.
  have eq: to_uint (u_add v_q{1} (W64.of_int 3)) = to_uint v_q{1} + 3 by rewrite uaddc //; smt().
  by rewrite eq !ltc // ?eq; smt().
while{1} (
    v_a{1} = _a /\ v_transposed{1} = _t /\ v_k{1} = W64.of_int _k /\ 0 <= _k /\
    rho{2} = bytes32 _m (to_uint _rho) /\ k{2} = _k /\ tr{2} = (_t <> W64.zero) /\
    UGhost.safe{1} /\ 736 <= to_uint _sp /\ to_uint _a + 1024 * (_k * _k) <= 18446744073709551616 /\
    v_fp{1} = u_sub _sp (W64.of_int 736) /\ to_uint v_i{1} = i{2} /\
    to_uint v_j{1} = j{2} /\ i{2} < _k /\ j{2} < _k /\
    gi (to_uint _a) (to_uint _rho) (to_uint _sp - 736) _k _m Glob.mem{1} a{2} (i{2} * _k + j{2}) /\
    to_uint v_base{1} = 256 * (i{2} * _k + j{2}) /\
    lanes_at Glob.mem{1} (to_uint _sp - 736 + 336) = keccak_f1600_op XOF.state{2} /\
    rel Glob.mem{1} (to_uint _a + 1024 * (i{2} * _k + j{2})) aa{2} j2{2} /\
    to_uint v_ctr{1} = j2{2} /\ j2{2} <= 256 /\
      0 <= to_uint v_q{1} <= 168 /\ to_uint v_q{1} %% 3 = 0 /\
      (j2{2} = 256 \/ to_uint v_q{1} = 168)) (168 - to_uint v_q{1}); last by auto => /> *; smt(lt168 lt256).
move=> &m z; auto => /> &hr hk hs hsp ha hi hj hg hb hL hr hc hq0 hq1 hq3 he hlt.
have hq: to_uint v_q{hr} < 168 by rewrite -lt168.
have ec: ! u_lt v_ctr{hr} (W64.of_int 256) by rewrite lt256 // /#.
have q1: to_uint (u_add v_q{hr} W64.one) = to_uint v_q{hr} + 1 by rewrite uaddc //; smt().
have q2: to_uint (u_add v_q{hr} (W64.of_int 2)) = to_uint v_q{hr} + 2 by rewrite uaddc //; smt().
have eq: to_uint (u_add v_q{hr} (W64.of_int 3)) = to_uint v_q{hr} + 3 by rewrite uaddc //; smt().
by rewrite ec q1 q2 eq /=; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_getnoise                                                             *)

lemma coefs_ext m m' p :
  (forall x, p <= x < p + 1024 => m'.[x] = m.[x]) => coefs_at m' p = coefs_at m p.
proof.
move=> h; apply Array256.tP => i hi; rewrite /coefs_at !Array256.initiE //=.
by apply loadW32_ext => x hx; apply h => /#.
qed.

lemma prf_msg m p (b : W8.t) q :
  loadW8 m q = b => mbytes m p 32 ++ mbytes m q 1 = to_list (bytes32 m p) ++ [b].
proof.
move=> h; congr; last by rewrite /mkseq -JUtils.iotaredE /= /bat /= h.
by rewrite /to_list; apply eq_in_mkseq => i hi /=; rewrite /bytes32 Array32.initiE.
qed.

hoare getnoise_h (_r _s _b _sp : W64.t) (_e : int) (_m : global_mem_t) :
  UMlkemGen.f_mlkem_getnoise :
    v_r = _r /\ v_seed = _s /\ v_nonce = _b /\ v_eta = W64.of_int _e /\ (_e = 2 \/ _e = 3) /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 688 <= to_uint _sp /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _s + 32 <= W64.modulus /\
    disjN (to_uint _sp - 688) 688 (to_uint _r) 1024 /\ disjN (to_uint _sp - 688) 688 (to_uint _s) 32
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = cbd_poly _e (PRF _e (bytes32 _m (to_uint _s)) (W8.of_int (to_uint _b))) /\
    (forall k, 0 <= k < 256 => - _e <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[k] <= _e) /\
    fr2 _m Glob.mem (to_uint _r) 1024 (to_uint _sp - 688) 688 /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
pose F := u_sub _sp (W64.of_int 256); pose N := u_frame F 40; pose B := u_frame F 48.
seq 8 : (v_r = _r /\ v_seed = _s /\ v_eta = W64.of_int _e /\ (_e = 2 \/ _e = 3) /\ v_fp = F /\
         v_olen = W64.of_int (64 * _e) /\ UGhost.safe /\ UStack.v_sp = F /\ 688 <= to_uint _sp /\
         to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _s + 32 <= 18446744073709551616 /\
         disjN (to_uint _sp - 688) 688 (to_uint _r) 1024 /\ disjN (to_uint _sp - 688) 688 (to_uint _s) 32 /\
         loadW8 Glob.mem (to_uint N) = W8.of_int (to_uint _b) /\
         frameN _m Glob.mem (to_uint _sp - 256) 256).
+ auto => /> &hr he hs hsp hr hsd hd1 hd2; have /= h0 := W64.to_uint_cmp _sp.
  have [eN _] := frame_at _sp 256 40 _ _ => //; 1: smt().
  have [eB _] := frame_at _sp 256 48 _ _ => //; 1: smt().
  rewrite -/F -/N in eN; rewrite -/F -/B in eB.
  have ea: u_addr8 N W64.zero = to_uint N by rewrite /u_addr8.
  rewrite -/N -/B ea; split.
  + by rewrite /loadW8 storeW8E get_setE /= /u_trunc8.
  move=> x hx; rewrite storeW8E get_setE ifF 1:/# !zero_get //.
  by rewrite eN eB !ifF /#.
exists* Glob.mem; elim* => m1.
seq 4 : (v_r = _r /\ v_eta = W64.of_int _e /\ (_e = 2 \/ _e = 3) /\ v_fp = F /\ UGhost.safe /\
UStack.v_sp = F /\
         688 <= to_uint _sp /\ to_uint _r + 1024 <= 18446744073709551616 /\
         disjN (to_uint _sp - 688) 688 (to_uint _r) 1024 /\
         mbytes Glob.mem (to_uint B) (64 * _e)
           = PRF _e (bytes32 _m (to_uint _s)) (W8.of_int (to_uint _b)) /\
         frameN _m Glob.mem (to_uint _sp - 688) 688).
+ call (shake256_2_h B _s N F (64 * _e) 32 1 m1).
  auto => /> &hr he hs hsp hr hsd hd1 hd2 hb hf; have /= h0 := W64.to_uint_cmp _sp.
  have [eN eN'] := frame_at _sp 256 40 _ _ => //; 1: smt().
  have [eB eB'] := frame_at _sp 256 48 _ _ => //; 1: smt().
  rewrite -/F -/N in eN; rewrite -/F -/B in eB.
  have eF: to_uint F = to_uint _sp - 256 by rewrite /F subc /#.
  rewrite eF eB eN to_uint_small 1:/#; split.
  + split; first by smt().
    split; first by smt().
    split; first by smt().
    split; first by smt().
    split; first by smt().
    split; first by rewrite /disjN /#.
    by split; [move: hd2 | ]; rewrite /disjN /#.
  move=> _ _ _ _ _ _ _ _ _ _ _ mem safe h hf2 _; split.
  + have hb': loadW8 m1 (to_uint _sp - 256 + 40) = W8.of_int (to_uint _b) by rewrite -eN.
    rewrite h /PRF (prf_msg _ _ _ _ hb'); have ->: bytes32 m1 (to_uint _s) = bytes32 _m (to_uint _s);
      last by [].
    by apply Array32.tP => i hi; rewrite /bytes32 !Array32.initiE //= /bat /loadW8 hf //; move: hd2;
      rewrite /disjN /#.
  by move=> x hx; rewrite hf2 1,2:/# hf /#.
exists* Glob.mem; elim* => m2; wp.
call (cbd_h _r B _e m2).
auto => /> &hr he hs hsp hr hd1 hb hf; have /= h0 := W64.to_uint_cmp _sp.
have [eB eB'] := frame_at _sp 256 48 _ _ => //; 1: smt().
rewrite -/F -/B in eB.
rewrite eB to_uint_small 1:/#; split.
+ split; first by smt().
  split; first by smt().
  by move: hd1; rewrite /disjN /#.
move=> _ _ _ _ mem safe h hf2 _.
have hm: forall x, to_uint _r <= x < to_uint _r + 1024 =>
  (u_memset mem (to_uint (u_lea8 (u_frame F 48) W64.zero)) (u_trunc8 W64.zero) 192).[x] = mem.[x].
+ by move=> x hx; rewrite memset_get // eB' ifF //; move: hd1; rewrite /disjN /#.
have ho: cbd_at _e (u_memset mem (to_uint (u_lea8 (u_frame F 48) W64.zero)) (u_trunc8 W64.zero) 192)
           (to_uint _r) (bat m2 (to_uint B)).
+ by rewrite eB => k hk; rewrite (coefs_ext mem) //; apply h.
have [h1 h2] := cbd_at_coefs _e _ _ _ _ ho; first by smt().
rewrite h2 hb /F frame_back /=; split; first by move=> k hk0 hk1; have [h3 h4] := h1 k _.
by move=> x hx1 hx2; rewrite memset_get // eB' ifF 1:/# hf2 // hf.
qed.

phoare getnoise_ll (_e : int) :
  [ UMlkemGen.f_mlkem_getnoise : v_eta = W64.of_int _e /\ (_e = 2 \/ _e = 3) ==> true ] = 1%r.
proof.
proc; wp; call cbd_ll; wp.
call (: v_outlen = W64.of_int (64 * _e) /\ (_e = 2 \/ _e = 3) /\ v_len1 = W64.of_int 32 /\
v_len2 = W64.of_int 1 ==> true).
+ proc; wp; call shake256_init_ll; call (shake256_squeeze_ll (64 * _e)); call shake256_finalize_ll.
  call (shake256_absorb_ll 1); call (shake256_absorb_ll 32); call shake256_init_ll.
  by auto => /> /#.
by auto.
qed.

phoare getnoise_ph (_r _s _b _sp : W64.t) (_e : int) (_m : global_mem_t) :
  [ UMlkemGen.f_mlkem_getnoise :
    v_r = _r /\ v_seed = _s /\ v_nonce = _b /\ v_eta = W64.of_int _e /\ (_e = 2 \/ _e = 3) /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 688 <= to_uint _sp /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _s + 32 <= W64.modulus /\
    disjN (to_uint _sp - 688) 688 (to_uint _r) 1024 /\ disjN (to_uint _sp - 688) 688 (to_uint _s) 32
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = cbd_poly _e (PRF _e (bytes32 _m (to_uint _s)) (W8.of_int (to_uint _b))) /\
    (forall k, 0 <= k < 256 => - _e <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[k] <= _e) /\
    fr2 _m Glob.mem (to_uint _r) 1024 (to_uint _sp - 688) 688 /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (getnoise_ll _e) (getnoise_h _r _s _b _sp _e _m) => //.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemSample_UAGL_Proof.ec ◇
║  kapsam ─ 43699 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  01d7e960885cac1942ef15ae5db44e7ba4d87f2171b1b0d1cb00a93cb81ae8a967fab0f6885dd5cf5899bd5ecbfdd15522b01f414d7aef8d644fec4dc2e08e07
║
║  0b5cf01f6a5a900a544454d657574a69e3f0071b66b1be4b5bfb744e185dc3e7b7f1f09d033e2bda2490dc9b3a505d39909f149c735a394e9cc80e1ad78456ea
║  72205b8604da1c9ba7104ab1de52f89ddeb08ad1bce3b4a0ba5965b9c9790545fef60c380561c910d15c63d16d69d92d1bb8bde7a8adae19069eb16c537d63e8
║  d1d1a2c6abace51d9a4c937106426c00719af0a28cde0d302dc91d629d36db3fcc43ec0e781004c1e839e31a59056a9a19178090b55bd45f0308590f88faa91a
║  c2839846fd40c2297f0d76e4cfe98a6faa65f38cebbff7c022487d0e19dcaa982aefccd09352585fda400f22e92b0511a90033ff282d9aa5602975d6838daa6a
║  5ec954a8527cc225f0f40954bd731be16d3ff5d4523d52f8153eb3a94cfcfac72dab8c3a4399b67d0e1f57efc0c62cb6f79a7216629a21fd085121d2f47761de
║  13bab1cf440ce1548e5f3d70ece17b6b18f11449f87af35b8ada5ad3921bbd539a60eb05e9c581a4a98ca92a44af115aa34bfacbe78eb0ffbc6783afeefa52a8
║  0637fa730de1bb2c6e95fcca3b83ea49e29e39e2fc006fa2faa463047e19828a58e52dced0ecef01f2bd3085ca6e1c0117200a3845984be8b2777e068e283e26
║  13f807289ca164ad56123a86c447698242f8e2fed408937f0f7bd2117521099c674062751b3652ea3033e19008a75d1c749f5c04f2fde7bf4d4251ccf2066ced
║  74a4522d1bf9263c720f623c478a1354982400636274792e218267aa91a6de74558183f0bfb13364d696aa8175e145a7e79de8989f732315b70ada15cc499379
║  e9794cd12fcc834eb79f73e11766be1c6e7ff24c78e7e927552d7ac310a13692068126e865c257065525dddca68e39639d155a5da875a7711d02529e9c4f5c71
║  4bc2ef923f22a809eff78b503cc37d489769bdea2ea2381ff28ddb8578ed4529a3e1fdee460e90ef6e90369689b1cdc12fd921669e99e72c821c294c53a449f6
║  fa692f3563d1e58e4c5dd568dc62aa18e824f792002e4cf872200d6b37c9c9f6c723c9aeb8acfa77d0d599b5c1ffb13a3c727b246fcc73a61372878cd0edebdd
║  cf33c237345d890723c631c7abf67c3887ce2428c8e5a5a31468f84c4bb9f935e85e99f81506067f729a4db4d8cfbe64ac9ef3d8d4abc0daf498e325c45122b9
║  6cc69962a2c5a30c9b9c73625e389b682d14c16d8eba4863d2d9a0bf7870805282f5a11ad38cb11449c6658df7dbea8ea6488ea4abf28193d31728c797813414
║  59bff09f5ebf33f17c8dbd74206701b80e4c2dc07c2da1be4bc3386e65e8b17a1720306a4e7ae32a67b1b3f7e4de8fce6026ed5c4e01dcba3853377cf877ccd7
║  a971de81bc1c4a622ff0e69200fa404cc906d72d073328c66107f0f444fc0313085c3e1ec4c33f081acce10a52ab7c7733571aae0aecdadd37872f97b46be676
║  a956e143bb031c2f5db02fc81de362455029b0f0eeec154e91b5bf66abe9c51b8d7bc553eee93db35f50a29cec2cb2d4638fde59c93d139b5e99e596a795ad5e
║  d766f6a60e4645879457c75c273b41b580724f00a7e204ea2b229481bbdfd53d597325203bb620afc6e0bbd481afe9a5f8cb13cc42360e89e0bba6582c0224b0
║  e1a35e7672aebeda0d1f171312950c9422860d0531503fc9cf4b68741100a60e6e80f44e63031c9011a549cb638aac9c7d3ee3754aa036037b167b02789d92e2
║  25a2e8c98a52038d9290890284ba064ef56d7cc737db7d84f1768805e7fd145775cac40f767ab9f188821f30722093b870b9e98fba3e76d2dc95a56be0a79e5d
║  b06b5fd365dd8a8e4b1a364f9e8fe1ce88875a6e88117ec591620fc3eff706c469d40fd26ed29d836f3541dc51e1ae3aa3cefd1a0f915cf3c854e3c9d47867f0
║  ac24481a2de7eca4ad62d20f67b380a53f7742e2a8b224b070fa825f8900e23694b2af52ab8087b653bdedd27e66b66403e20816632cc2698c2f0ba39cd26b77
║  4f51e4095716ea8963c889fa709537a27d01c912889d525dd17a4259d373dddccc48f11337c8dce45010bcfa3641a21cb0309d43eb072f3062a52c580f9fa898
║  1ac45760ce267ee2e2fbe7262d62c70c1a787f30d59e0c83b24bbf52bd56e033bb4887c61d259d5cfe5db59024cf1953605a2ad93ca835398ac88bc993d93686
║  0f0c243834ab34dba360a492c786e5c43de7b6c216496e478d3540f2d03d90265cb5a98e5753bf569594d88f49863e33a5888024a2fa55bffabe9a810f8081de
║  89b21d29f8d574781476bc30742406861718b59f5e12489cbf012e65870bdd050da18f2241c78971ebc2866b9cfa039e8a8477ddaadbb0b9b5c6801f24202d0c
║  9e941272dccbe9bd9b5f47ab66e6af2cdc30f420aa22f5479e22ef306482f89d700f35b2a246ef9a50409d5d22bff0afb74f8323d0a6cbcbdf018fb2a0749132
║  9fcf20bb25477d40ca412af038546412156ac924a09c5949d29f17448e40951affe0181b190a84c30f768f44376f0153e89664de5acd6f5b3643868e360031c1
║  134e99ab927e8397b8a2b6083b58b85675cdaa5ca60068f6660f9cd3ca212d8ccdab0d4553c1655411ba00c2188dce08bd77852d96396b6583cb966aea17dc23
║  401b82fc9263b00bf400451d9f65b056390b3d650b5aa260623eefff00caef2296ac0f73f7b349a933f440156a19569d90b0e5207be4246952fdb0f0019ae43f
║  5f8acb46fc5d96583a400e8e8cf9c10353c4ce0335e6a98a71127fa97277207dd790844b631b3e43aa1d632137634b8699159f243734da98b84dae9cbd775823
║  b12fc0716f51786e698c0b334aada0212e4d70abf7caa27f7a845a21b66da5767359b026bc65f96822271e67263833d6fff180c3c1549842722bc7e213277b65
║  c8f3b829dccfabdc49a5107a150a64062c5803ead19a89115f4a3d226a6894c038e9d4c8ecab8349aa8c006aa6c43bd4ee52c61bd2895cc6132a43bff20fa23e
║  22a0e5a2077f7a0a2aef6ad11edf526c5d89a684159af8aa3ce4023e76a3d953efc3e9b1b2f941ecd9d166208d0b48387891c9f750d0651e84923b68923cdf45
║  41c01e6b3519724276789f5aa4f74bf7abb8e13d99f5ae7a3da25621c2eef176f15a70512843a98c3f764ddb5d0911c219e69d12a55ab578cf7f31e3605086ef
║  f970352c4b0bc9e36db5bac97a565d09ce6f187b475c0b43f3d26a5f9a3b3a4ba3f4e250918f3c55f38819a233f49f0f2f9e72f5897adf027a8733acc3f83503
║  bae87d9523db0d84a9b295fe1389ae44ad2179fca734cce1707f4f326ef1b261c4372335015b74fac636db92cbbc146b2b8f6135c734ac26cbbe28948ea748cc
║  e79997e2f3fe800176f3e19cde2bee8fdf93ad196dd77e8fcc543ffd6868984f64b3e58c53811ddf752e68af7259cfd4f0933143dc333d0fd91bdf8903bec014
║  acd6c587ba1c2180f04a0115c0eebb5cfaa50b416b31b8dd51704e7ec0a5b586c3b7750b2456728416cf06dab81c33884bcb8d95112d13cc301f00e4cc356c49
║  8ccf6ec1f957333f9d46b9e40e799c137e7dc15ac641345754d23752d1549981a528e50bb95064aec1b90a042c9d53ad75122587bb80917bd6bb86741beafd43
║  74dad4f67a3b29fa55ccdc5238116ffa6c3b6a6107d3052183cbeb7040ba0a953709a9b2555f7255b1da877bc919bff849963fae1981c23ad2e9ec477e7d0a8c
║  bdd2bcea9a63c67959a165662983ea090536b2057a1e6c3c53d647a95c76916cc72004538a9af7189a2eeceb9b3fa36b5c3ca7b535cddce5fbdf88bd94f515f1
║  2c8d45d3686b1b4fef18d024eefb4d322446dabc5a4882b8075a3d76824531c62130d424180eeaef6b6dc740f5125363f60c74f8a7e70468946660b61aef5079
║  d6302550c83e36b783d7c22957ac76265cb3f1baff7c8dee38a4c9aba1e74e32a38f2ef1fc0475067f4f26f55a44c8eb942f5833e3a08f9d1876fb7ef25c84c8
║  ca6d1cf89e4dae37940676f37405f6cb76328f6b30d9fcf92a26deb63bc2d0ce2c81e500abe99763018588573468c3874c9c323ea8ccbed36d09962ad55eb490
║  c9da2a63cc2f0d35217fd25dd0103e78b07309edba0aae9c232ba118bf522d463eab8911e9070cf0e5b60b1c777324c3d60f2e93bd9151c099565fcc0db774fa
║  2de2db1e9833c27abceeb0703a4cb88520b368fd5f1e46dedc164f68446a2e879607330ae6a4cd1b1be95413cdb23337dc983878df0ba41f3947ccf11e4b490a
║  6e89d31b46126769f661c120ccfb8712e564de74bcf67be4327b4a8471fc510c26f4f94fe33b05c05619effdaa7a9fea0347060bc1076d056a382f89fbe59e23
║  fe9df2288c68375c8473932e131cacbb0f86bbc6454ef958050fa3a360ad453fd0ecef260fd954422fc501ca1d0ed2df8277deaa5a99667242afecc1d00bc201
║  b6a18d89bbba413ae8824870e8fa460e2e870a3b4008b07709e5836cee30082cca0a8c0b97b81328362945461676858800a65fbb84456e4a93c1389b998b7d45
║  bf00319ec78c37d11caf6544bee7f8a83e60186aae857de5060466ec341c19d9e30625a1fb1a13c169c51c0a45e0e8a6db840fb20ca49063921269e42ebd9e12
║  437f73c12f17a3e8b3988edc2f20379cf442176f547ff1dbc74083424bf0ddaeb9301c3040244ef2c7787cc90bbe4ca3fd23e6f9e1e9e84c8aaa477a556cdce3
║  4c4024705da1e908b2e3b9f6974e42d3d6fb1f7b279135a58a4329e254431abe4d9d3799b7c5276a6c49ccf86faf9e167e52c8f843a9a647c863613b13dbdfab
║  72259216d7881aadd0a71b739e59d055ddc0d5cf34a007b4b457380c26dc002edd62a5327ad2ba791d928fbb379cdf45f94ebc2a7f91fed7d2e32d65c9e29cbd
║  ebb85d9676002c7ab47e14ebc21fc87fe16748fc807b126cf52dfd9639c3fff3884ef352d900c12d50c5a3c1de7750f77ee88e45f53fed23bafbf6938f99d240
║  2dfc875fa9cfbc52726e3dc90998761ba1d78278184b90d98ee0802ba40a7d5b54d58085f37d018b38d698dc1c3fcb58fc4d270b8e448492709f66827ad2c132
║  e0d43509687126595d012c28aa73892a1c96d63d558fd8429035b3614b4150d4dac7bd8e492dabadc2e584793b77677647d8644d2ffbe03da0d0ecaff26fa8a6
║  7ceb0eb62572d0819c2f6e7140c2282982b19ce3a288cf4d7dd7f971fa6557780bbf647b1106552b8b906aadae2c70400bcad0cf39658db0eaae4710b15fc0d7
║  b7c42ea73ce8e81ed5f45b809aed5c875f52174bde7a7767956086642f68c1bbf5d4eb84d66f1d677f8ebe7015658611fbf9c9f4e4b91fff442c4f9e1ce777eb
║  d34fd51b0e1f75b591613660ae4d19c6cdd8165947c23472a166aaef2272ea8af4e80a2add080eef19a8c6e8dc562fae035d3eef6d2092787ebc077bf0861913
║  456b413001d0a9bc8359d30012cc8f829013c92b9edb607cda92f3a4f990e0b7a97d934e5b9d6e58267e3045b569cdb1820c1e26cf408133c6e721bbd173ae53
║  c7d5dc9e29692ca072c50c97e755cd99403c8217c2f8c4714e02ba61f2927156568e6e82a496ccd75deab83f22ce10cf209f682b081b6f447e0dbc3fbc0b65fd
║  7e4eec22479a4bbf624f3de953f3c919e2d12b3b1a2b12cabd145941117292fc62f98a16696309bd77e919efb6b926fdc0a7bfbc159e054b1321b27cd3afb155
║  0b7220baac51ab0cf246e7fcbd3b40a4fa8dd51dc7f15e13231172c4f8a5736069a194ddef886d5f3ec6cb5907a5dfa6e7573e2ac8c23737142edd4868e73beb
║  14f20567553289be6ae20d49a90ba06f14b3e11e0e60521ab785bf1602a9b725b3812abd260e157d44a5ae1628c0217106a6d17ebf30e2ae33facc1d81f77312
║  ca9a0e4f6eb17d875c8362bfd56478b59430b5a3313af6c10ff3052fef9d23f517dcde450480104cca65962ae50989e75b31c8a550c8438e22b1e989851472a1
║  216fc1aade3b67cb1b10b46d22919417f2b1fc4169e1707ffce140560663117c8e19a3ce696c5e9118691b119867539f99bb53bc2c76f698770268af8ad80cbf
║  a371b2db8ad048c67039ed88710babe05b8bedaec8f1b08e4996fb24a4ed8637292b5b8e973cac5f89f8c121a666afa6cd3a49cd20ea2b6de3e6de6d17acb0a2
║  cd3c273774d38a463418f1bc2e173b40f8701795d2b552f69ddb970fe87ffd553b50fbc406065a9c71f584e620407c8b3242eb047438ba9fc5c95abc4572b759
║  6fb19926bb63482b8eac6211d63fe4b919022988e5ed1df1e51bb545ddc21e7a625cf364e5146bc975bcc10e2a62ec6d325816bda35c4ef2f3b424d9e69814d6
║  0e81477feaf580dee250ee9b9d476dd1a6f547fcfd26304ad58007be402d69a58892156f9a4881a01b0e1120f0ab267379b77fa319dd31d65f411ba850278de2
║  5280a3fe0c28555f69afcfe50d224e565b5e687a9699bbcfe04c7ba5bed315257194a9abb2daea2066788490b5de03065169829ca2a7dd021722375497fb0000
║  0000000000000000000000040c191e272e373e
╚═══ 1 ═══╝
*)
