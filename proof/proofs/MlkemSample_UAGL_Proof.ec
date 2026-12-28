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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fa559fd0127ee040d6df3732652198e72a736d90c79d02a778d8680b9cfe189afc2f43b3273b5e93e018877eceb0f5e71416992967b006b4f904fdd5315e8309
║
║  779f4d79feb6def1c9b61b275ed4a9171c4ca9b107adc4aa4bc65f3a971a5e1e3049f6b50240a69db735f0fa9191d7b68812586877ce1f39f4d726d6325f54cd
║  57ba1f2286b22cee58b408c232ace0a46939685e750ee932d65f7d5b272dcf39a552e809605292714f6d87c86c98e5f1b90d67db050bd4605b32494c66e92ddd
║  ce4d013e5e0eb35efa8bb5ed3e44993791146959941cfbfeac26f3a00c04434017b030e27fe3750b6505f99a22c63eb4f578a00e7c43c4dd4c32e7848a47ce25
║  796d54671fb2a5224f7f7b837fa636505bd95a494df5e6c6385744c5c4d1683058112a5bdf795063c08df04933c55615835a491563f9419079935e7aceff703c
║  32d20e50c139dda4238b291c070fc8ca9acce20eefcbdc547ac4d300967b9441e7e4f7a1cef0407ed1dfd47d13cd72873109874cd79e88d91139b6cde30872d5
║  9ec44220ca9728d550a42937057966da7227be26283da6c5d21b39b520ce0f1ea32e5524cfef272070ebedd27e2bc89f05a86b9ff3e8d94a831bfc108db1fb60
║  ef3e0ae267a68068b2f184c5c9a62d1d60711a282e4cd4ecdc7f2884c0d8ee1dfa5ea8dcf9a55884117dfc971fe943f564cfedbf854b25c53c75aa4f4f482cff
║  8d0f7ee3437ee0311764e300184301bd42484696e36662f6bb0d9079e35567951d30d34a7956d7df0cb5ad2de29b856fe7fa768e10e9929298a170119fa4352d
║  4a738d36174a607ce0dae4ca94d64bcc5722251e0bec1bce9d5e4e87043a6b0b049ee28cfb962fd4300ae780441ba32ec67f6abf424978362efe69958e16ce51
║  dfd97574b811979fdff12d9b509558675144413aeecac68daedd6077b4cd91ed063ca38a2ceea6f7c27532b44a9bfcdb1a9e3090d6d8beb180966eda912698c5
║  34944b7a612184cbec066093155702154dc5d0e21eda0142e6fbd05a534a18bca4009c5068156569572f688da925231c16319921edc23b96fbc57d9bc876ff28
║  27b354bec319fdf6c887eb28bfca30849183eac6043decbd5fc6bfa51ed53245556a26fe174b557d68d287031746886b559ed79cefa6a3ed8a2eadcac339af94
║  de7a02ab45adae40b220ab57fe145960ccbd5008e8ee0761963fec5d366f168f0bd00f30593739e59314df02fae664836fbbcd671c1ce0f8edb1f4a9d96b31a9
║  5c0f7e865ee9682d43b513c9902090d33f1c30d0b56f47631fe37a55c05724bdc933f3c62f874d0a2c5a4b55fa4720a6e41fee8918ee1087a2d149ee0a08e58d
║  8b0c1c9c1416a43ed9a6b3c2171af688c18af48456752ccd6e23cb5673d89291babd3112ede7cb82cbfa2fd00099993b4eba1f4b7fe4d63bb6851d85327e8079
║  91d6906996e0768cd702385f60077054a76b046ee3aea77aabbda721ff1ca55827f54640b1d20a7b5ac17ab9785c63604b2ddc39c147ce2e2fc2517c495d27b0
║  4095c862739dffd00809e342144d5c98891a5d80b03ebc37499a7820946e3d9bf58c47f89efc6594f80e064754014f187b8b34e1effd4b803109fcf136b6844a
║  54066b3b8299d5fc7dc6eea7b85ce95969ae8484ff7e14082e2a72de07739218012e6f186fe0028a0451d9d425d80103f36bdc810a52ead9bf875d104e897eb4
║  0ba3d68bb624a7d301482be384657eb2b8281bb670d54809870316023513437ff28e64355d299f82c1a36a27b59ba0277c4b124954cb02ec9a2f49bd3da14905
║  e26bf25d7b245065bdbb52b274646dda7cd461ddb9b0affa9eee7105a24bde9791625fbad7eb452bc7267bc0b592cb175389f99c51c0903c0602a493c80425cc
║  e08011aee5dd5bfd71a677f359a47cd242fcabc881f4231cf070597a85246fb90cb3c4765d0f84038c6d55e57b14771e5c037d4e54f33ac01ce984260d7fddd5
║  7538a78d4e1330feb71c255ab2315c306d1ad146f7fa19b4329b294d67ce444069cbd5cf04e3f1ff734b83ff8027850c30cf4f7d07a15524825487764d72741e
║  1ceb3a98db9760b9da11e45559caa6a3f05800bf8679d308983e54d0b744f5d00d0a7d25b751ee0d8f9cf540136c52c1dd0f9850f862e853f49b35b44359d8ba
║  2ae8a78ee34db2fda42265415d35599ecedfc6fc0f698f0182716575382ee4ccd0cecbbc6f8285e10d8c9acab23184f484243226e7d8df894d25aa48438d9e7e
║  8bf9b1023bf6e8c7debcd15d64631094f430defc52efa04d384e377ea9f45020c68ad886e01fa1c313fb04267eecc9e9b1a5c4fd08e89aefe5ab1a0e6be5f359
║  52050385e12261fa28eb1b9049a9cf07f3f663c8cfe1b663ea933860ffb6c9aa10635c944697ebc6c849251de6320c47b5d2b0058c3c5e857abb202738d196cf
║  df044ed99294f2ded453a7a5991768ef546ebd9286d8b5526aa13c73ba317129ba946063bb237ff7522cca82890ff255890e7d21009b6b5fdee44e4c5737dfbf
║  bc74b5276ffbc8002631e9f50ac8296acd6904e3deee85dda1eb83834eb3f8b1a6934bc9d1c765137f43379e9a0648bde602bbcfdf9826d700eeff6cfda1faae
║  5cadf8a99034f9efe6efe38e8b346081e37c55c7bc42c9ee5489f338fa67e040d68104a5693a9e69148ad0f2959b499f927db32c60b72dc77679762755a9dca4
║  c7d490ab8212441a08b97b9fe615c13bc372e8d1df6885932eb53aff8977503c5b44a38abbe760bb3bc2f07f6e579d2d54f0020b8cf9214b23c2f3391cb50098
║  18f2b5568bcb5798a3c2082a0f5cc84599c8b2f629061fd5a6b18e98aa113f4b23fdf1802e33c8fa8006f1f79a36fb530c7b110d5f09a8c86d53963ccf54707e
║  83c1e2e2c72d4356ef43dbdd325758c0ffa0bb5cee72469cfe7db3f95a553a6aef9afcab79b165cf02b213e4ef6412c4c8c0f7792d23b72bd776fa3f428a7b8d
║  09fe67683b986bc5cc9cdb2018596e9b50b7f610b50985b026de806c06bd6b8c295e1f96f35be04c2b75a9652b1d6560cce2a9e3416fa3b17a619aa01d85005a
║  2264c6f674c38aa3d1717b977449cc68256c22198642a5c5f2c2e7621cf18fdc6a820eac817f8f2ce1cfb7e6f5d1adbe146a16a504c1a701222634a3d5a71a73
║  95001f1ea16abb2441b9e47c0a44bc63972eb8787801d8ca6d083bf32e0cb6a9c0c4e5dcb0baf51f11eae45c00c2b4d4e64de72605453b3e3cc98742fe537793
║  d0d0cb3ab3002952abd37dc35572b32be62f0b1e9e7c5e811bf55649dbf9a7d73e35986d75104f4d9f90017acbfcf75434ccb6f54d2551092166c7dfe6ef7a25
║  6037faa5e6878439d78bc050db50e2294282823c00aea1085c0e5d38b03cae9649b00ff3bc49db3ca7d33c6db903f61062fe8c95c8778c47c9e6653463a32301
║  cac9eb718ba0fabc901db7ed56c92d4b980a03f7b963c7c1604840d184c3165a8dc3202425e7d7a8db20eec3e5c38c060c266084334fa3407ba07d7fc0c50203
║  c43761d32d02b7164659bd83fb3e4deb376b816f76cca553e9ea1a790f161520470f43c33352b936ef10c832efcf94c0d30af0b7764da6430dea6ba6b69c3b7a
║  33373d27d779f15b46bb6779d0509485868c616f53cfc9b277387c9835e711c3e26483041287888312d3b97ea74dee2f0124087d82f9895d49d0c91df091161e
║  013be485e3ac3ddf230f1009b2fd9c18a7167ee00ec7808d720f3a4cfa56bcb7e48888401705fb9fb42f1424df599e4c4cef9515c80bcb5b4eebcbd74c0b5e01
║  340aea5b52a2a18a7537cd11234d3b82ebe0c8314edae066d1dd21ecb63ae32236b678b0e9626c390a5935dae2b07a583b89c9eeceab8cfdd48d246720199e3b
║  bb0cea9071429aa9622ca39413bfffac75b2353a43da3899de0369b93ac7fa33809cacc4751dcd13a2c4f2f73dbc0a1b94f6a8bbfa521e5c169b7585ad245719
║  b7bf05770fb5373f972ba29eaef5a4a47f17ce93cf78195d5b557dd8bcd497b6acd1e3609c231d35ed34502313df8e56bbbb101f062a42b358837495586e3c3c
║  8b4ad9e354df16a8e6131122cade13a48edea291c108f1cdbfc2ddc13c7cee6b90856fa343a46f9b3fa7c5ebf487241f573d356fea30934b02e6f447df7a850d
║  d3a92ef5878c1ce6413c1e8b770ac739df0e8db889f4cb50bdd67983bdd0a563dc90148562eebdec1118f2afdabba92040d2f19bcae28cbc12db3dde07585a39
║  8614f8b9a6155ea045708f3a685ff95bf6d7bb0fc4955632855d98ed3dc6319f8eede1db3fe733f236e7a630a7d4af544b85081d29ab831be949ad17c851df3a
║  06cfae494698b007fd0891a3a419ec24e316d2777df32ce168c67afbf9505b15bc0e1b1025f95510132c07c1f84938248b5110d9916d088396073859e2d8ae2e
║  9b5a366e17af48757f73ddcddf7ef9353483321543d745dfed6f3abd29d93692c766263135250b3d3b7654c447608151b8e9aaf8ce1654de36b7914527b748b2
║  cb2c9098096a2e4232b13dc6987fc1cd014091bb820f2fdea1cba296a3894a3c90315336b3a77912218893c85c4af2811c8a47ef1bd7e9e5a06ac36936306478
║  57b33227a2ce4a98d3bda3b9e430a81aafe98054188e26967acf3a669036314d4477480b37d4825bd4d29b3b024aeec504237ea23f7f83978839803f9c499963
║  7f9a500611fb25d3d2d11f12db6652f540fa118fe5339ccf213a05247ee97e871245647ff3540a13023eeee7135cd438b89f8f9afaf0bbd642dda3eba16ea986
║  50e72b57da536d53179d9d95ca899a781928600617079847b0f9e817cca678d2f736c0b95b6f3d3872b2d047a2d4c1049f43cdd6eae72d429df9655c1328cce9
║  f74fe9d1800c908d23d2c1526c8c55c36b0430472642cddd7ccf1c03c660b851e90cda780beb5a3c7c08b7929bf83181a222824677803b4bb557e67070f185b0
║  6baabba43b5dfa67e8cb5fcf51864bf19c489016bb339b5d9be70d0fc8038e43967b361b00dac0efee41fcfe50292a3daa0d09d7dc0a8f05df387f554bb8c7dd
║  c7b638595e186814b99d105dad930fdf37a8496b42e39981b494f384a0c9aa1b2d709136c35cdfe926edf9a1a30a817d5d472e9be89d675a6b8bdd322b7aed8c
║  dbe28ce491b2ca3ef9775ca6a9c7531d811aaaca67585237c8fd9c0e6d53fbfe71ea03223dc741b46222cc6af816d4741a587babdb38803c11e973c045a549cb
║  9a73ac47a4f15c584144d330b72946994ce075414a299b4b6e7b500e33e2b0689644d41388c284100304baa19e837c46622165695a66e94e1fcbc2dc96c4d3ce
║  56549c6c76a5d376298593471977acdd6d273103e0306e07007715494f754138ef79b90d475fed788f0a47a36d4aa605aab08c9024f70432d18893d034ecdc5e
║  4c5fe5de1a622e63c2023c50918a49641f03c2b22ac0f3a39fccb415f07a7c0eb141375be89f893d9841b24802095e633068da0ca486d6b4ac9d561efcd17af4
║  0af6c69a6db1f0dbb1f86a3420d925a5eb669cb1ec010ca1dc5acc2b21ae8167a747e72ea57fb80157e5d6d8903fee7187fa31b36e284c41aa24ea75aa1f8f1b
║  8a436d1572231d5a27c6c6aa37e8c86d8ce442217abb62255a318b821b18df64d784cca5d1e97a5800ad06db46c78bf3bec8e32a70051465befc9130578e0659
║  e8bb6b32f357e2214bda3476cc69fefb1dc0bd3fa9ebdeb246c0c5f81ab8986a31b5e6f6b02998633d32dfa7538eef9d021f4b993ea498ed60eb577f6d4722a5
║  bc1e3e4fb250386780d799d23b0418a308ad50a3d44d7f73dcb2868d6975e3cad83c9e6bec0fc560008dd1414099b111f61e8d7795040516d4a4bfc843258318
║  2a4ac824d2a0305cb7206a90402ebd3c67f965ad7735dd60470650df6aaf3e9573ba6fd502f147521a5a5f987562b53ab1e5ce3cde21d7ab624fe563ecb367c9
║  4a39b23bd6ccdc41eb6893dbca90300534b540f2b1f94366426f39838d7fa13753cef193bcc6c94c71e2da4c46646eb5099ffc36e5f1a9d2412a69bbd6a5695c
║  e04baa6eb49146592aa9b7e3a736c23183fdbd9f4fd0e3b14cb72c4f7332f37ee6108d39e78349fa26063fcb7243b4095196d37284da476f9cbf734633b24617
║  74f58cfe0b79dc44ba3ad3b3d38cfcd0a5619e9e15461e9c7b98d869a7e913bee45fed1a02096bd948c0022f49fd2cfd190aea67d79549524f11cb04eb0a86aa
║  868295fda4579f810172cb34c324efd8b3a6c3a047e8e01c818e8e5e481bc4f64a7ffe1de3c0c23152a387550620293c7cd893af5bded4b9b6b7f8fcda694f3d
║  77f0a54a577dfe4816eee0b241b366236dbbc1f9c824051381cdf77a6f9ad0907f88e8a29bb5e4ef48318b4999fcd7e21c238752d1bc5b9bf89885ccad3c8a6a
║  3ef6d6c0ebfc69d07669a5d21a1c80119dfbe41f99aef5df04ef68a1eca70f17a68d1ed532fcabee3d0518357e092c5af049991df23b4d64ab640b0bda9c5fc2
║  050c204a5e777a95d73a7e884e635be60935435f71bcc3ea32404d88a3b2bceaff5882888b8fa2d1d7e3408bc000000000000000000000000000000000000000
║  0000000000000000000000090c0e1018212a2d
╚═══ 1 ═══╝
*)
