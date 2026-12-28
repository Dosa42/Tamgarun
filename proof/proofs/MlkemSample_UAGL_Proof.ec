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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d2d829d144c24b73f207b369e8debb0e7139a46199f7f975a668944c31c9f99b91c96aebeac37bad3a84a4656c20c07d162c7322fa27093791e338a338ad2c0a
║
║  1c710c40b710255ac984a19ce12c037719129e9d404298826fc6c81a393ddd378153de03453ec3ec25de9690c18e982f529e2e856f112378d7a5d776c4cec968
║  c2c0f6cb0a7a69b8f52336e07870c6b565ba07bddbcf0c663372773cb455a020d0b85a8da30174cfcbe3e688340b2afd688f36766f07a0ff18c73f89f4b91e36
║  727a70f6af77bd3b589beef71ae26b2d13b546aa1d7ac03e691466887071c5f743764d3ec0d7963a773894cac73228f10e6a01795b5063312d95c8651d0f2aad
║  5c3da5067295a22fc794dbd83863bb1e5f9a9a433c71227de48bfdfdd6ddb732f6ae19c56e5e841476e1f9e66e680aa49d2170fe8353cf4d01502b2e11f1f57a
║  6cd5621b75be8cf1fcff23fe4d0e65dbe5ed53a189070d572503150859359eeed9fbf9d3d25a33f18ca559ee51887df30e3a2662ca8019777ea30828aa4a2c1c
║  cf4f6f03351c10463abb90d17512826349bc250277f3f9656f3a2e0943edc32a6c0acc97fc02baca826c8af09fc777c15b9539448cec8814a04677b3b2c4e4ed
║  018c5ee54efe246c4b4cd1bec394305f8b788cc4a75a2722f6be558557c495adbd382e333921e89eb9864ab33e34eff5985f7f9babf385cab07c90c6bdcdc2b5
║  fa832a804327f145228d5402f8e986ecf5309ff1337ac57468d42adfbb0f3dfb19fd7136ac76ae0a588c3c97cd255149487b64a61bb2aebc1fc2cd8d4d0b11d0
║  d734db6737fac48666213badcf36176ef2d804173f92278e8ca596ad2e5214316f5a82922c3bac4271ec19bbe21b411c13bdb5d0c76f57b971bf5206c4119662
║  466db14198ba44ec790450cefba9acf2d563b4cf096d04ab83565db4ce96847c4ad0ae0acb551140748180bc38418dfe48f8a3b5453b0b1d12eb541201eef42d
║  e961f9dbbc2f97b763006e36120461047aeee177d85e486111324c5c6d60c56261e4b66835ed4d32ce4e1b24ec27aedf345048e4138720ab5b4d21f421fe6784
║  e3d76843c5467d87314275d28a7791bb6acac5da381bdd5178713fcdfa0c4c18524ebb6b2864838c4396770ec9c21210148a1edafe0d53a3b59695789ee2df19
║  f229af5c509a1cbd925ca21c68c8c11ce567df1c92d2627e238745fef2a13797226b60e7305cd772eb92bc247fa5ceaf3364174385448f2031ad3fccba131e4e
║  59dd7022ac4f2620f2f19682a4109f4c681550c51c2513248e7c8904f61edbf37f569192fa512a1bfb3594b3a7938efe94e68ee92284f973076036bced6e94c5
║  214880444277eb138f459d5364b4113225dd97dd9fc3a6cba730fd49f834d13719addc447b1bd95acddcf01cfb9e63c020e92215aca0bf327c960b0b5532fe6b
║  0d5bcc310bd9dd67b5c66c46ea46cffa06f32692164c24380f3e3789dbf8a11d35be40069b1621353e4fc23d6b9650d5655da23cf08a5633e8fe2cccb52a00af
║  2c16465560209a6693e581d6ca98d4a2ae820a48e37af7724640cc177bc7b848c7d9db897a55eaa5854b1ab8ef688df5635082ec8c156f0f0bac56ab7d179037
║  093f08dfad9c864574541b1e8f3112406633c974656479e344b4719c9f126d81aa70dd78e43234afaa3e385954e01e1cf8c15fe29de7a6aa4822bebd2233f427
║  8eae7d46c22fe98209b9c484dd3a36bf987ee8b720cb889b3e4af3d0add979e07678d1c06a8da4cb5af9d817bd76d581f64766ab263ed95648dba76db8578677
║  073fab087ea67e0d06df2c98404305ff4c2e4a8e7352e448a8aa429891016557294d888718e2319a78656f289adc996f9bb9bdde204881d836b698148826f3ac
║  6c1908617b2cb58fff2de147afc036c243cfd0f7a9c6ba70177c76dc2f7d6ee1e48605c21620ca979d301b003c0e5084e2cab20dfdcf63493cdb5fe517fa0c68
║  562f132f0151f5dc1ac3047937c8fcf8de3426ff7858c27443eed683540a5bf174b97bc792c6eed9b226c19eeaa73dfa7e5ad6c05e057539034eed75dd690554
║  a1d73e2b77cc11174bb341bbb91339559db051fd0c385874455cd84f89629fd0435323a5d196034d70d7b1669ba1696f0159d63fbe938d002c9f1d1bc52d9310
║  1de9c7e7aa1114b9a6d841512f1ec943802bce8c81e132d23c80b85e2cae7870010b710fbba3e45abc0e8e6cb6483313d614a289589ad187b3f5ca42610752d9
║  9171182792434a037ec40bcf8665b54c38db8b5ebae38af054b1f9828032411acd6934ad12fd415f353a1cd99d3fe74395c387efc15021ac6cdf0e54d3880281
║  ac7897f5006c4466b48d1dcfdc363b74e55eaad6815340e4e16494c7f3ab77c2eb4e9fb8acfaf956443daf8c7f14cc6f572f3e3394652c3b40851c33ea218cd8
║  cb1652bcf1858b586bab8805110fda8854cd497d45766ef9d51fb2b153595e96ea901c01235522927a014d0c589130d79ffadfa637b8f147e2cc3140a893fe00
║  197eb9d1910bc7378e40cb5f3572f8fc40c6504ba3fcbb359ca5121e6a4296a86497827634cd0ccd4698aacb63cac278654c1f61455895dc19f8db388e186d08
║  c6f3ba037b6de12344ebafff8101f1d1b38f47a5292e9373a97dc08521624758f2a3e8f8abcb6e49122ee43056b05fbc51c963971c7075bd2b725d6568b6119c
║  30e1dda31d0e3f19e3aedc1717d372836335d1cffa8e991e725881b9195f1ab0bf43ac7ea426162676b2ea4b66aa481cf1dce584752408a381e514a7a7463ae4
║  132ff360856efb3de91139d6d165b2e831066a95dad39e07a38111bbf2f5ab7694338f1a58fb0e82ecd58ec12d94cdf277f127ab824a9dca8c872d5edc451100
║  a7db9ab2e128086fe09ffb74308e544565b06166c8b2e618bb32d277fdb0f0f25164b2c66f3238075f187473e41bc1c54aae1cdab1fc150f8af7013f74f145b6
║  a69f00d27f041ad1474b17083eac8fe48276858afb51deaa9872d167003b2b0431ce6bb28df2ed782837bd915f0c1a3ad68e80779e834e6ed6d46060ff4d2456
║  b552818e57ba9c9dcd5f5cc458cb758dc08eaa490973d32307b4e28d04f63f5ea37625fd8b7b33739de72b51c835acbb2272b0c825655b0519549ff203669a76
║  01743f1b78e6ffafe5fb257af5ae527bcccb7fbb07887f43fdab77b949f447c0032757d3bc25b808c7fef2ed8b663a80145c66cbeb0a5a438f4ebcc29ed3ff55
║  d21c25743a07b0e8fc7378029cb149032be967116ccbacee3c58007811df84621f89310ce919bdd178a436f1c5ef89ab6c2497355b160f55860693ff34a1e7d6
║  60a6b22acb3ae2fe99dabfb465ba392f8cd4592557ecf032ae4b347183612756084443420e8947f62a2ea27f1098db35ba72a55a79cf64b88f02f537e10de5cf
║  9b3ef7b0c671858093654cfdf2f50a49c493a9a47b0f503427f920ca845a9e57857c2cb57c81b365e9df0592006c742cdcc85cb177b294d61846a85ab3dffcb2
║  d1037c480a50fd48d4c8b01ee4383a8d3f234d827eb43da917de937252b081f2efe103f90a2d76629c2688bb40d1120a8199f3bf1c5bf440caec4c957634def2
║  de1efb764efec3aa8f92cf345cc2c7b1c3630d6e7d15abad1fc3245eda4ee6bc2809e6d97b58166243a604975a48643e8d811af699a28932ca121c1dfc714ab8
║  0bcb88150dac29ad980d77244da1428524470ee749ae09ba7ecc88b648e4374c14f6bb6b66782e16730a87690e2cd01b0bedf95e01fca1af869fa15b5ca888c5
║  58ee1a7300c13a164ced7b17c10cb4b492294f9f002dc160a2f9f07be6f0452b973721dcc25803e84445c5d3b265f2f1a5c45998e7fafe1c5b5f03c68894d91f
║  226abc40d1df7d7595ba39e99f07c8c5ef76504bee9a5ce52d1fc130ddb46f6a28712c4676c8f295132da5a78c9b860913f41fa3ad10a3b9000c9941a400f554
║  3cb89c1bef837308e82709d7939b4d727837f210bc6bba97d4e1566763ef8d4a1266e522d1f58f5720f92bfab40d27c07be5be4e66d81185a2e18b4f36f6d3a5
║  10caf26d94b31577da428a6cc7873af525dba891951951db0b071d1742c90e35126a85a71bde5d461d0959ea01f0ffca9c475492a392c0bb84f807b8d30668d6
║  e27b0d7ddd7d67cd6183c183d999ec6e6ca561dcfa07b426359a0596e730b1969f7f031949a687723a7e1d07b14c3263ca27bf8529c9a16ae55ab60d9ede6981
║  8a34543ea143ee4fc4b13bb5e669a10d25b4deb06cb66df132daee8c9337c6178de15977017ac94d8cdc10497a00313eb520f69445be4364d248d0106d5dc263
║  65d812c4b6ad8943e6b8e4f909e94f3b511fa1cb2366785c14e8ab219801caa6e1a9d843111dc0ddf26e983cb825bdafc8815aeec45e234ad98b9078cc492052
║  88581a6e6af02fa81db795d07e08913c6892f0ebf4e993b2a993feb14ac5139dcd7d32bcee5c42db882f09bb2ef5e42e89129591598da15da7145d1c2a1a489d
║  956ccb1ab2fd995c380d48beea22f2e6de6df35df84b95212b468a024d98b87438651275b090557338f5919d1a9e177d91bb7536b227bff41f3f5a57e2115d5e
║  a247b31ad9af97a1643a82a79e2db7baafae10838124c3fbd710bfc36bc18589e19104761d76ea56cad33694d4834b954da2d17bc9c8ccf7f66f1077492b3aa0
║  da328926ca7ce29c2dc1a760ae338aee17e610fec2deb10ef8948c2ccad8f1b3b6906595eb875d352631e29d9e41bae017266a0e86bb9bafeb86c34b4a347e73
║  461b90c0a8be3a252a36594bd3d899408d98b20f5a8160cdc9e87c062478ad6e9a4f74fe9c4c29d965be8d5c23b00cb7eaf8a24033d2db6514f7e713f497c0fc
║  db41b2934f9d86e4c6a00918cfb8d71ac4e68ecc355e6496c4ef7ff63e110407a0df63c708d225529afe05df1fe4aef9f24eaf5889887bc81c5d6e9aaaee2c4c
║  2ee7513f52b4a0381277c4192c03977e7a3d88ee4abc94488b2a0737581d18da7b07befdc01a22eb5c066757d4f0e0f874575e7b6fe806e022fef8adf9b94c8b
║  8dd0a03e0a8c6edbe84c62c0d08a34fcda45df00bac1c4b88c65054227473f05108089f30c2c1f797f246f4126148b012e9bc44056fe121b9bf6d2a702058332
║  17eb38d01b8cde86c83ad9732d34cb2e40493f76525280a71b27535ff63cbf588d00f329299468796b710a6976110826f4e3bc0e07ec556e8269546c39ea9cd6
║  cd7d15e110eceb4f33dbc0e48794647d56cf4ca6c15f8f006f5582a4e3013d9cc022b078e277b0b94599048ca81630489900492a42e47d6e4efbde154a80bc78
║  7c9363f1804544651731ec523693d3a98df776bb205dfc81affeeaaea58fb2667e51a4b8c9037ecbb04dfce374999e65342e540fe43d336aeebfef267059ca15
║  45f454474f7181d7e2d043cf2874ee73ecf55481d56683083c3be70b9441cc3e9d0efe02430278aa2de9c6d75280bcca7ee680a2fcbfac72cdb93f06ef02ad08
║  f1d5b02444653c2d3033a5f4d8198841543fc27911481a97ff5a6e195622428c17c583018f175d5eaa6f9088ddd322b7480c13e12362b70c8067bfc3b2d2ded9
║  c097dda6dc17fc4b22cf5fd9d135ecfc3c0450615562dc0312d0873261f913c0d77687a5b00db6c3c2da4c08ef43ec4ef572f77aa5d276a54cc2ecfc73653e42
║  37c73328a2f1384cc972a75c85ef29b8e58f70b7bab2b4ab27beebfd87b9d5b48ef4b13047d85425e6421b53259ac87362f3484ab63ef661657924d13ca998e4
║  fd101b004409f6c2095b1f810717b083caee617a4e60c2d5ffc9ad816d1d6c87cca14a317d93415a5280838ba767f30e63ebf877d564db9c15c262d20cabea9c
║  c33f958b4e749f85d1fee760aeb7176c75d680f5189059ce475e226e9fec2e283143b840b93454387302708a2e07e76ca63cb6e2b4877b8bd37c0b6f16b6c647
║  d91b906eb6d05522e8efc317f4340ce6d476641669c9c19d98bacffc006ef4f8870d301a4900a4d2c1313b5d23f25c86e2e9724c0e3b743f3cd1d651cf6370b1
║  cec1d4a85ad70add20d5d095101e9ebf896e23e076460dce83bc0e6bc4e86b48d583a90f47c10aec3bab6c287a648d2f28e6ab5c3b56f1978bdedae2230c8bc1
║  b8c14933989d19f2a99e0dc1c7be561a5f2985033d4f2af5ae2fc1b1a2b0a80823036328d0c695cfca7f2cdebfb23267d342168632f82a1f2b5e33d06f03ebfd
║  cc0cb2f1f653067094678c946719e154aa155e814081020697dc6862872042a4d6b8b11b97432269416022cfbb4afa8848b63039e6156344a549405bed855a13
║  78229f6085ef72f724640284947046275be8420b0dbd3cc2540bd7b7e9cfa645a54bd5053ac69716dca59e695d872173ceda4f96c01bda397a4ab8ea897047b3
║  2076abaf6a88cc71e94205206fd7ae49c255f9895da0a251e5b94d2b1921e7b2fcc97d74fd1b0be40c6efdc99a48c580594dd36888ae9b79fa572f96f88c82b5
║  0e2d84cae405538864859b9c2d323e5b84befc202a6768718d98a2c02c7499dadcfa383a4a627eaccadb0b89dee6000000000000000000000000000000000000
║  000000000000000000000005080c131c222a2e
╚═══ 1 ═══╝
*)
