(*
UAGL ─ MlkemPolyvec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_polyvec_ntt, _invntt, _reduce, _add, _basemul_acc for a vector of k
   polynomials, k a run-time argument.  MlkemVecSpec_UAGL_Proof.ec restates the
   results with the vector operators of Spec/VecMat.ec.

   polyvec_ntt_h, polyvec_invntt_h, polyvec_reduce_h, polyvec_add_h
                            the polynomial result for each of the k polynomials
   polyvec_basemul_acc_h    r = sum_i basemul a_i b_i * 2^-16, |r[j]| <= 1664, k <= 11
   dot_hat_h                basemul_acc; poly_tomont:  r = sum_i basemul a_i b_i
   dot_inv_h                basemul_acc; poly_invntt:  r = invntt (sum_i basemul a_i b_i)
   dot_ring_h               polyvec_ntt a; polyvec_ntt b; dot_inv:  r = sum_i a_i &* b_i *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256.
require import NttTree.
from Spec require import GFq Rq NttRing.
(*---*) import Zq.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof MlkemMul_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Loops that apply one polynomial function to every element in place         *)

op Pntt (old new : wpoly) = liftw new = ntt (liftw old) /\ cbnd new 1664.
op Pinv (old new : wpoly) =
  liftw new = scale (invntt (liftw old)) (incoeff 65536) /\ cbnd new 3328.
op Pred (old new : wpoly) = new = Array256.map reduce_coef old.

hoare polyvec_ntt_h (_v _k : W64.t) (_m : global_mem_t) (B : int) :
  UMlkem.f_mlkem_polyvec_ntt :
    v_v = _v /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\ to_uint _v + 1024 * to_uint _k <= W64.modulus /\
    0 <= B /\ B + 6 * 3329 < 65536 /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) B)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       Pntt (vec_at _m (to_uint _v) j) (vec_at Glob.mem (to_uint _v) j)) /\
    frameN _m Glob.mem (to_uint _v) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_v = _v /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _v + 1024 * to_uint _k <= 18446744073709551616 /\
       0 <= B /\ B + 6 * 3329 < 65536 /\
       (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) B) /\
       0 <= to_uint v_i <= to_uint _k /\
       vinv Pntt (to_uint _v) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (uagl_poly_ntt_h (coefs_at Glob.mem (to_uint v_p)) v_p Glob.mem B).
  auto => /> &hr hsafe hk hv hB0 hB hb hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 e2] := lea_poly _v v_i{hr} (to_uint _k) hv _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  rewrite e2 e1 ei hc.
  split; first by do! split; [smt() | apply hb; smt() | smt() | smt()].
  move=> _ _ _ _ mem safe hl hbn hfr hsf; split; first by smt().
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hv hB0 hB hb; split; first by rewrite vinv0; smt(W64.to_uint_cmp).
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

hoare polyvec_invntt_h (_v _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_invntt :
    v_v = _v /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\ to_uint _v + 1024 * to_uint _k <= W64.modulus /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) 32767)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       Pinv (vec_at _m (to_uint _v) j) (vec_at Glob.mem (to_uint _v) j)) /\
    frameN _m Glob.mem (to_uint _v) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_v = _v /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _v + 1024 * to_uint _k <= 18446744073709551616 /\
       (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) 32767) /\
       0 <= to_uint v_i <= to_uint _k /\
       vinv Pinv (to_uint _v) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (uagl_poly_invntt_spec_h (coefs_at Glob.mem (to_uint v_p)) v_p Glob.mem).
  auto => /> &hr hsafe hk hv hb hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 e2] := lea_poly _v v_i{hr} (to_uint _k) hv _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  rewrite e2 e1 ei hc.
  split; first by do! split; [smt() | apply hb; smt() | smt() | smt()].
  move=> _ _ _ _ mem safe hl hbn hfr hsf; split; first by smt().
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hv hb; split; first by rewrite vinv0; smt(W64.to_uint_cmp).
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

hoare polyvec_reduce_h (_v _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_reduce :
    v_v = _v /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\ to_uint _v + 1024 * to_uint _k <= W64.modulus
    ==>
    (forall j, 0 <= j < to_uint _k =>
       Pred (vec_at _m (to_uint _v) j) (vec_at Glob.mem (to_uint _v) j)) /\
    frameN _m Glob.mem (to_uint _v) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_v = _v /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _v + 1024 * to_uint _k <= 18446744073709551616 /\
       0 <= to_uint v_i <= to_uint _k /\
       vinv Pred (to_uint _v) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_reduce_h (coefs_at Glob.mem (to_uint v_p)) v_p Glob.mem).
  auto => /> &hr hsafe hk hv hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 e2] := lea_poly _v v_i{hr} (to_uint _k) hv _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  rewrite e2 e1 ei hc.
  split; first by smt().
  move=> _ _ _ mem safe hl hfr hsf; split; first by smt().
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hv; split; first by rewrite vinv0; smt(W64.to_uint_cmp).
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_polyvec_add: one loop over the 256 k coefficients                    *)

op [opaque] ainv (r a b k : int) (m0 m : global_mem_t) (n : int) =
     sepN r a (1024 * k) /\ sepN r b (1024 * k) /\ frameN m0 m r (1024 * k)
  /\ (forall j, 0 <= j < n => cf m r j = cf m0 a j + cf m0 b j)
  /\ (forall j, n <= j < 256 * k => cf m a j = cf m0 a j /\ cf m b j = cf m0 b j).

lemma ainv0 r a b k m0 :
  sepN r a (1024 * k) => sepN r b (1024 * k) => ainv r a b k m0 m0 0.
proof. by move=> h1 h2; rewrite /ainv /frameN /#. qed.

lemma ainv_rd r a b k m0 m n :
  ainv r a b k m0 m n => 0 <= n < 256 * k =>
  loadW32 m (a + 4 * n) = cf m0 a n /\ loadW32 m (b + 4 * n) = cf m0 b n.
proof. by rewrite /ainv => [#] _ _ _ _ h hn; have := h n _; smt(). qed.

lemma ainvS r a b k m0 m n :
  ainv r a b k m0 m n => 0 <= n < 256 * k =>
  ainv r a b k m0 (storeW32 m (r + 4 * n) (cf m0 a n + cf m0 b n)) (n + 1).
proof.
rewrite /ainv => [#] h1 h2 hf h3 h4 hn; do! split => //.
+ by move=> x hx; rewrite get_storeW32E hf //; smt().
+ move=> j hj; rewrite (cf_store _ r r k n j) 1..3:/# /=.
  by case: (j = n) => [->> // | hne]; apply h3; smt().
move=> j hj; rewrite (cf_store _ r a k n j) // 1:/# (cf_store _ r b k n j) // 1:/#.
by smt().
qed.

lemma ainv_end r a b k m0 m :
  0 <= k => ainv r a b k m0 m (256 * k) =>
     (forall i, 0 <= i < k =>
        vec_at m r i = Array256.map2 W32.(+) (vec_at m0 a i) (vec_at m0 b i))
  /\ frameN m0 m r (1024 * k).
proof.
rewrite /ainv => hk [#] _ _ hf h _; split => // i hi.
apply Array256.tP => j hj; rewrite Array256.map2iE // !cf_vec //.
by apply h; smt().
qed.

hoare polyvec_add_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_add :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 * to_uint _k <= W64.modulus /\
    to_uint _a + 1024 * to_uint _k <= W64.modulus /\
    to_uint _b + 1024 * to_uint _k <= W64.modulus /\
    sepN (to_uint _r) (to_uint _a) (1024 * to_uint _k) /\
    sepN (to_uint _r) (to_uint _b) (1024 * to_uint _k)
    ==>
    (forall i, 0 <= i < to_uint _k =>
       vec_at Glob.mem (to_uint _r) i
       = Array256.map2 W32.(+) (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i)) /\
    frameN _m Glob.mem (to_uint _r) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ UGhost.safe /\
       to_uint _r + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _b + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint v_n = 256 * to_uint _k /\ 0 <= to_uint v_i <= 256 * to_uint _k /\
       ainv (to_uint _r) (to_uint _a) (to_uint _b) (to_uint _k) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hb hn hi0 hi1 hinv hlt.
  have h0 := W64.to_uint_cmp _r; have h1 := W64.to_uint_cmp _a; have h2 := W64.to_uint_cmp _b.
  have hi: to_uint v_i{hr} < 256 * to_uint _k by move: hlt; rewrite ltv //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have adr: forall p, to_uint p + 1024 * to_uint _k <= 18446744073709551616 =>
              u_addr32 p v_i{hr} = to_uint p + 4 * to_uint v_i{hr}.
  + move=> p hp; have hp0 := W64.to_uint_cmp p.
    have es: to_uint (v_i{hr} `<<<` 2) = 4 * to_uint v_i{hr}.
    + by rewrite W64.to_uint_shl //= pmod_small; smt().
    by rewrite /u_addr32 W64.to_uintD_small es //=; smt().
  have [ea eb] := ainv_rd _ _ _ _ _ _ _ hinv _; 1: smt().
  rewrite !adr // ea eb trunc_addW ei.
  by have h := ainvS _ _ _ _ _ _ _ hinv _; smt().
auto => /> &hr hsafe hr ha hb h1 h2.
have h0 := W64.to_uint_cmp _r; have hk0 := W64.to_uint_cmp _k.
have e: to_uint (u_mul (W64.of_int 256) _k) = 256 * to_uint _k.
+ by rewrite /u_mul W64.to_uintM_small /=; smt().
rewrite e /=; split; first by rewrite ainv0 //= /#.
move=> mem safe i hn hsf hi0 hi1 hinv.
have ei: to_uint i = 256 * to_uint _k by move: hn; rewrite ltv ?e //; smt().
move: hinv; rewrite ei => hinv; have [h hf] := ainv_end _ _ _ _ _ _ _ hinv; 1: smt().
by split => // j hj0 hj1; apply h.
qed.

(* ------------------------------------------------------------------------- *)
(* Sums of k polynomials, in the shape of the specification's ntt_dotp        *)

op dotk (k : int) (f : int -> poly) : poly =
  foldr (fun (i : int) (a : poly) => f i &+ a) Rq.zero (iota_ 0 k).

lemma foldr_padd (f : int -> poly) (s : int list) (z : poly) :
  foldr (fun (i : int) (a : poly) => f i &+ a) z s
  = foldr (fun (i : int) (a : poly) => f i &+ a) Rq.zero s &+ z.
proof.
elim: s => [|x s ih] /=; first by rewrite RqRing.add0r.
by rewrite ih RqRing.addrA.
qed.

lemma dotk0 f : dotk 0 f = Rq.zero.
proof. by rewrite /dotk iota0. qed.

lemma dotkS f k : 0 <= k => dotk (k + 1) f = dotk k f &+ f k.
proof.
move=> hk; rewrite /dotk iotaSr // -cats1 foldr_cat /=.
by rewrite foldr_padd (RqRing.addrC (f k)) RqRing.add0r.
qed.

lemma eq_dotk f g k : (forall i, 0 <= i < k => f i = g i) => dotk k f = dotk k g.
proof.
move=> h; case: (0 <= k) => hk; last by rewrite /dotk !iota0 1,2:/#.
have H: forall n, 0 <= n => n <= k => dotk n f = dotk n g.
+ elim/intind; first by rewrite !dotk0.
  by move=> n hn ih hnk; rewrite !dotkS // ih 1:/# h 1:/#.
by apply H.
qed.

lemma scaleDp (p q : poly) (c : coeff) : scale (p &+ q) c = scale p c &+ scale q c.
proof.
apply Array256.tP => i hi.
by rewrite /scale /(&+) !Array256.map2iE //= !mapiE //= Array256.map2iE //= ZqRing.mulrDl.
qed.

lemma reduce_lift (A : wpoly) : liftw (Array256.map reduce_coef A) = liftw A.
proof.
apply Array256.tP => i hi; rewrite !liftwE // mapiE //= reduce_coef_sint.
by apply incoeff_cong; apply barrett_cong.
qed.

lemma reduce_bnd (A : wpoly) : cbnd A 74902 => cbnd (Array256.map reduce_coef A) 1664.
proof.
move=> hA i hi; rewrite mapiE //= reduce_coef_sint.
by have := barrett_bnd (W32.to_sint A.[i]) _; have := hA i hi; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_polyvec_basemul_acc                                                  *)

op prodk (m : global_mem_t) (a b i : int) : poly =
  basemul (liftw (vec_at m a i)) (liftw (vec_at m b i)).

hoare polyvec_basemul_acc_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_basemul_acc :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    1 <= to_uint _k <= 11 /\ to_uint _r + 1024 <= W64.modulus /\
    to_uint _a + 1024 * to_uint _k <= W64.modulus /\
    to_uint _b + 1024 * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) (1024 * to_uint _k) /\
    disjN (to_uint _r) 1024 (to_uint _b) (1024 * to_uint _k) /\
    (forall i, 0 <= i < to_uint _k =>
       bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = scale (dotk (to_uint _k) (prodk _m (to_uint _a) (to_uint _b))) (incoeff 169) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 1664 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
ecall (poly_reduce_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
while (v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ UGhost.safe /\
       1 <= to_uint _k <= 11 /\ to_uint _r + 1024 <= 18446744073709551616 /\
       to_uint _a + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _b + 1024 * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) (1024 * to_uint _k) /\
       disjN (to_uint _r) 1024 (to_uint _b) (1024 * to_uint _k) /\
       (forall i, 0 <= i < to_uint _k =>
          bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i)) /\
       1 <= to_uint v_i <= to_uint _k /\
       liftw (coefs_at Glob.mem (to_uint _r))
         = scale (dotk (to_uint v_i) (prodk _m (to_uint _a) (to_uint _b))) (incoeff 169) /\
       cbnd (coefs_at Glob.mem (to_uint _r)) (6656 * to_uint v_i) /\
       frame32 _m Glob.mem (to_uint _r)).
- wp; ecall (uagl_poly_basemul_h (coefs_at Glob.mem (to_uint v_pa)) (coefs_at Glob.mem (to_uint v_pb))
               (coefs_at Glob.mem (to_uint v_r)) v_r v_pa v_pb (W64.of_int 1) Glob.mem).
  auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok hi0 hi1 hl hbn hfr hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 ea] := lea_poly _a v_i{hr} (to_uint _k) ha _; 1: smt().
  have [_ eb] := lea_poly _b v_i{hr} (to_uint _k) hb _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have ca: coefs_at Glob.mem{hr} (to_uint _a + 1024 * to_uint v_i{hr})
           = vec_at _m (to_uint _a) (to_uint v_i{hr}).
  + by apply (vec_frameN _ _ (to_uint _r) 1024 _ (to_uint _k)) => //; smt().
  have cb: coefs_at Glob.mem{hr} (to_uint _b + 1024 * to_uint v_i{hr})
           = vec_at _m (to_uint _b) (to_uint v_i{hr}).
  + by apply (vec_frameN _ _ (to_uint _r) 1024 _ (to_uint _k)) => //; smt().
  rewrite ea eb e1 ei ca cb.
  split.
  + do! split; [smt() | smt() | smt() | smt() | by apply hok; smt() | | smt() | smt()
                | smt() | smt()].
    by move=> _ i h0 h1; have := hbn i _; smt().
  move=> _ _ _ _ _ _ _ _ mem safe hl2 hb2 hfr2 _; split; first by smt().
  have n1: W64.one <> W64.zero by rewrite W64.to_uint_eq.
  rewrite hl2 /bmspec n1 /= hl dotkS 1:/# scaleDp; split; first by [].
  split; last by apply (frame32_trans _ Glob.mem{hr}).
  move=> i h; have := hb2 i h; have := hbn i h; rewrite /acc_val n1 /=; smt().
wp; ecall (uagl_poly_basemul_h (coefs_at Glob.mem (to_uint v_a)) (coefs_at Glob.mem (to_uint v_b))
             (coefs_at Glob.mem (to_uint v_r)) v_r v_a v_b W64.zero Glob.mem).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok.
split; first by have := hok 0 _; smt().
move=> _ _ _ _ _ _ m1 s1 hl1 hb1 hf1 _; split.
+ by rewrite hl1 /bmspec /= -{1}(add0z 1) dotkS // dotk0 RqRing.add0r.
move=> m2 s2 i hn _ hi0 hi1 hl2 hb2 hf2 m3 s3 hC hf3 _.
have ei: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
rewrite hC reduce_lift hl2 ei; split; first by [].
split; last by apply (frame32_trans _ m2).
by apply reduce_bnd => j hj; have := hb2 j hj; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Termination, for every input                                               *)

lemma polyvec_ntt_ll : islossless UMlkem.f_mlkem_polyvec_ntt.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call uagl_poly_ntt_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_invntt_ll : islossless UMlkem.f_mlkem_polyvec_invntt.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call uagl_poly_invntt_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_reduce_ll : islossless UMlkem.f_mlkem_polyvec_reduce.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_reduce_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_add_ll : islossless UMlkem.f_mlkem_polyvec_add.
proof.
proc; while true (to_sint v_n - to_sint v_i); last by auto; smt().
by move=> z; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_basemul_acc_ll : islossless UMlkem.f_mlkem_polyvec_basemul_acc.
proof.
proc; call poly_reduce_ll; while true (to_sint v_k - to_sint v_i); last first.
+ by wp; call uagl_poly_basemul_ll; auto; smt().
by move=> z; wp; call uagl_poly_basemul_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

(* ------------------------------------------------------------------------- *)
(* The call sequences of the K-PKE functions                                  *)

module UVec = {
  (* key generation: one row of A^ o s^ *)
  proc dot_hat (v_r v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_basemul_acc(v_r, v_a, v_b, v_k);
    UMlkem.f_mlkem_poly_tomont(v_r);
  }
  (* encryption and decryption: invntt of an inner product *)
  proc dot_inv (v_r v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_basemul_acc(v_r, v_a, v_b, v_k);
    UMlkem.f_mlkem_poly_invntt(v_r);
  }
  (* inner product of two vectors given in the normal domain *)
  proc dot_ring (v_r v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_ntt(v_a, v_k);
    UMlkem.f_mlkem_polyvec_ntt(v_b, v_k);
    dot_inv(v_r, v_a, v_b, v_k);
  }
}.

lemma tomont_lift (A : wpoly) :
  liftw (Array256.map tomont_coef A) = scale (liftw A) (incoeff 65536).
proof.
apply Array256.tP => i hi; rewrite liftwE // mapiE //= tomont_coef_sint /scale mapiE //= liftwE //.
by rewrite -incoeffM; apply incoeff_cong; apply tomont_cong.
qed.

lemma tomont_bnd (A : wpoly) : cbnd A 1664 => cbnd (Array256.map tomont_coef A) 3328.
proof.
move=> hA i hi; rewrite mapiE //= tomont_coef_sint.
by have := mont_int_bnd (W32.to_sint A.[i] * 1353) _; have := hA i hi; smt().
qed.

lemma scale_cancel (p : poly) : scale (scale p (incoeff 169)) (incoeff 65536) = p.
proof. by rewrite scaleM ZqRing.mulrC r_rinv scale1. qed.

lemma invntt_dotk k f : 0 <= k => invntt (dotk k f) = dotk k (fun i => invntt (f i)).
proof.
elim/intind: k => [|k hk ih]; first by rewrite !dotk0 invnttzero.
by rewrite !dotkS // add_comm_invntt ih.
qed.

pred acc_pre (r a b k : W64.t) (m : global_mem_t) =
     1 <= to_uint k <= 11 /\ to_uint r + 1024 <= W64.modulus
  /\ to_uint a + 1024 * to_uint k <= W64.modulus /\ to_uint b + 1024 * to_uint k <= W64.modulus
  /\ disjN (to_uint r) 1024 (to_uint a) (1024 * to_uint k)
  /\ disjN (to_uint r) 1024 (to_uint b) (1024 * to_uint k).

hoare dot_hat_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UVec.dot_hat :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    acc_pre _r _a _b _k _m /\
    (forall i, 0 <= i < to_uint _k => bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = dotk (to_uint _k) (prodk _m (to_uint _a) (to_uint _b)) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
ecall (poly_tomont_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
ecall (polyvec_basemul_acc_h v_r v_a v_b v_k Glob.mem).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok m1 s1 hl hb1 hf1 _ m2 s2 hC hf2 _.
rewrite hC tomont_lift hl scale_cancel /=; split; first by apply tomont_bnd.
by apply (frame32_trans _ m1).
qed.

hoare dot_inv_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UVec.dot_inv :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    acc_pre _r _a _b _k _m /\
    (forall i, 0 <= i < to_uint _k => bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = invntt (dotk (to_uint _k) (prodk _m (to_uint _a) (to_uint _b))) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
ecall (uagl_poly_invntt_spec_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
ecall (polyvec_basemul_acc_h v_r v_a v_b v_k Glob.mem).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok m1 s1 hl hb1 hf1 _.
split; first by move=> i hi; have := hb1 i hi; smt().
move=> _ m2 s2 hl2 hb2 hf2 _.
rewrite hl2 hl invntt_scale scale_cancel /=; split.
+ by move=> i hi; have := hb2 i hi; smt().
by apply (frame32_trans _ m1).
qed.

hoare dot_ring_h (_r _a _b _k : W64.t) (_m : global_mem_t) (Ba Bb : int) :
  UVec.dot_ring :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    acc_pre _r _a _b _k _m /\
    disjN (to_uint _a) (1024 * to_uint _k) (to_uint _b) (1024 * to_uint _k) /\
    0 <= Ba /\ Ba + 6 * 3329 < 65536 /\ 0 <= Bb /\ Bb + 6 * 3329 < 65536 /\
    (forall i, 0 <= i < to_uint _k => cbnd (vec_at _m (to_uint _a) i) Ba) /\
    (forall i, 0 <= i < to_uint _k => cbnd (vec_at _m (to_uint _b) i) Bb)
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = dotk (to_uint _k) (fun i => liftw (vec_at _m (to_uint _a) i) &* liftw (vec_at _m (to_uint _b) i)) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    (forall x, !(to_uint _r <= x < to_uint _r + 1024) =>
               !(to_uint _a <= x < to_uint _a + 1024 * to_uint _k) =>
               !(to_uint _b <= x < to_uint _b + 1024 * to_uint _k) => Glob.mem.[x] = _m.[x]) /\
    UGhost.safe.
proof.
proc.
ecall (dot_inv_h v_r v_a v_b v_k Glob.mem).
ecall (polyvec_ntt_h v_b v_k Glob.mem Bb).
ecall (polyvec_ntt_h v_a v_k Glob.mem Ba).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hd hA0 hA1 hB0 hB1 hA hB.
split; first by smt().
move=> _ m1 s1 h1 hf1 _.
have eB: forall i, 0 <= i < to_uint _k => vec_at m1 (to_uint _b) i = vec_at _m (to_uint _b) i.
+ by move=> i hi; apply (vec_frameN _ _ (to_uint _a) (1024 * to_uint _k) _ (to_uint _k)) => //; smt().
split; first by move=> i hi0 hi1; rewrite eB //; apply hB.
move=> _ m2 s2 h2 hf2 _.
have eA: forall i, 0 <= i < to_uint _k => vec_at m2 (to_uint _a) i = vec_at m1 (to_uint _a) i.
+ by move=> i hi; apply (vec_frameN _ _ (to_uint _b) (1024 * to_uint _k) _ (to_uint _k)) => //; smt().
split.
+ move=> i hi0 hi1; apply (bok_bnd _ _ 1664 1664) => //.
  + by rewrite eA //; have [_ ->] := h1 i _.
  by have [_ ->] := h2 i _.
move=> _ _ _ _ _ _ _ _ m3 s3 hl3 hb3 hf3 _; split; last first.
+ by move=> x hx1 hx2 hx3; rewrite hf3 // hf2 // hf1.
rewrite hl3 invntt_dotk 1:/#; apply eq_dotk => i hi /=.
have [e1 _] := h1 i hi; have [e2 _] := h2 i hi.
by rewrite /prodk eA // e1 e2 eB // -mul_comm_ntt invnttK.
qed.

lemma dot_hat_ll : islossless UVec.dot_hat.
proof. by proc; call poly_tomont_ll; call polyvec_basemul_acc_ll; auto. qed.

lemma dot_inv_ll : islossless UVec.dot_inv.
proof. by proc; call uagl_poly_invntt_ll; call polyvec_basemul_acc_ll; auto. qed.

lemma dot_ring_ll : islossless UVec.dot_ring.
proof. by proc; call dot_inv_ll; call polyvec_ntt_ll; call polyvec_ntt_ll; auto. qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemPolyvec_UAGL_Proof.ec ◇
║  kapsam ─ 24823 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  604152454488c1a0961669bea87b1fb7b5b5b28c7cbc5f0f09c433207263c1f3e0238874edb75b8d7f4ccaaecd77db7aca8d20597b23a03276ef5c932a3b3907
║
║  ad36aaa689899b7970ca7d93575753ce54fc4914a6135c20fca6e01a35148ff3369de0036a361862eb84aadc1d168e43dd3e7f789507124ed8d479b86223c688
║  d4f445741e7fd3831f7d1ff202e18d44d2cbe9470675722701a01eeb2cb3edf93da28f52b125de559a63be31a869e65084cfb7ae722345bc84f73c5a78d0bf11
║  29b3bde1ae7dc57971ff8b23102a8242d5ce182b6380f3aec82778712bf974c77d479ce150629952957e694cbc675d56b1715b3a92358cfc08fee635c4aa365d
║  331012df5ae73adce6bf7a1a2fc74cb9b1e8fdde09531336f13c3f05072522e89583c8b575aa6621339c991cb7a014274b88585c19e752064e0ad6ac1b9661fa
║  367e7e2399fe10a1f9d072807d27359e58f43455827366bc6ed688ebb92888675017c3c781b37944287344099d013224433e3329767e3614b6e4fda8b11cbf64
║  76bf65b0ee62af403b1bcd9a8b69e902d3c2e8c404a3ded34803076f394560bd01bd6c63fda7c85a4a7eb3139d2c3111daeca4668200e7c9966c1ac56e0f95e9
║  9c029fc9e9bab727f140fdccb05c4604fe1645f3ff705300668952910fabbc483fb09541d755bd7b44c955744c899e45f01ff235025da34851f9c8ac998d372a
║  307faa4e3b048fbac0eb4c9bc4ed792b2869abe5e83ca79ff68e9488c723f8ac0321303151d8163f459191b137aaa5e98d90cac1cf328a09c97bed0b61a4ee4a
║  b84a15a9704e03b4f4bfd9ce085ab43fc7c12a97d4a4b086de78d2eae280757d3b9e75ad3fc3158aeff68dc38246f4bad099a64241f9cd2113fb7bc3ab398afd
║  bb6600be1a7788007c0baf202538cc8c524577e269cfa3ca1ea586733adaecd3b7ddf6bd58ba3bc6bc216f9564040f5677b848088e5de5d6b21e49f85065fa9e
║  53c2cb5c0756ea3422fac820379aed0f9162807358d08d6e651b2a15832e076e367435622406ba75dd2122cdb00efa484ae1e32afac9d85c9a5311dc86d9916e
║  e66158db985b5819ddb61a8fdfd5b41ad9f6828e2233e5c3d3f1b4f71f103e8803c1dc2e02e0b8f72366fc1f8969d030a8fb89ae8a91899be4803ebd0ef96ef6
║  1d11c70168fb974bb0c0954063ed8efa26904f39dfb4994ba45509d154b27079b421d9cf31df7dbdb5205c58d51309c86d14a66f793ccfc8e6e31070d190f095
║  a60bf406caa4aecfd4eac161bb0ba32b86faae0b50d1eb289a0fcdbaeb8d4150ea980994c45746c2e3c7db36bc65a4960fd64655f7846a0806888ddca4f3a43e
║  576f45f372dc6234690a87b86d5b0b9cdb4a6e1a65cc90d5241eeef152e542770201e0a2c9fd29a4d5a82d226189732fe1c339092355fcc37ff102eeeb6f0f6d
║  32991a354f294ad5bae5d1315fd854fc96cb27cd295a2dbb3979b44d0dd0acf53a8040a95cfa32622728e5db494637dd046efe8f5fe3721c4e48904b37c6bd78
║  89ece456296d6175bdfdefba1192ee2b199b3fdda0db6201453113c88508b3a4da09a36dfbb2a11e7b24bf75598502ee746a0809d429dd34de9a68cbd2520261
║  b81ab3cdc666da9d9055d186a9c53d1a8e4809722d86f29cc6a8d13caabb2c3e63b11d16aad24405ce4489eb9c957a3d3c94b25347d5fb94acbb4bfaa3e259c2
║  8553a82b4188e1f3400aea533a211303ab599aab9ac5f44f54addaf31a2544037c2b7f2631a6b0c16abc00f422d796ed467b057eee5b93d926877b039341157d
║  42b3f0294279ac085a7227d373fc752ca1bb487879a3b4dd3ce4dea1257b2130af603b5a724965ba5bfdb97d3dc549abbcca622a4c0e571e84293054a4461366
║  0978470a97b65296fef329be1e3f8250a3646be8f3863f0eb02ebbe3506e8bcca86980c3bf4dff5303c83441b9be1bdbae6b46234e5a731698c9df240448d9ca
║  cd95a1a12788df06f92309ddf4bec974e6855e4973c97cb3f8143ad19af12c99d48c5c6699b965ccbee458f570462502cc00ef62fd61f6e8a4dc4390939ae7b1
║  2897db8094d3a22dc6fcb67e9832ac3ba9e19b8417dc86c4aad21219b770a1a7d521282998a47959d78bf89143fee8b576696ccf638bec5fc427a4e0f14b9154
║  c41fadd6f6d0d95e94695a0b9fb0d79708568dead219866e1cbd45a62a06746b03fa2047247f61ad722222827602c1bf48742508fabe8cc702b5f9f3be03169c
║  353b80ce93ca60e3a93195bb559d1738e70fadca84acba597601941590c20a32dbe588c8b5882efad4ce707b15f26b5a3a120e5e6af5a6e5ab666a69969d4c5b
║  1b297735acef1e9e32474a8f90cbf8af2d6b8f054a1950d473d427946275f46b555f669df4d78c12f43ce556f176480a5a4bdca6e59db966b659929ddf0a3ec8
║  fe3f696d210b8e00822c874127e1a94de4c4a8adcca837ec9212570b333c38c4c926539f9af975a8accf754267a311f5644a12b415a86b5c303287c303d1aad6
║  66f750683de6f9b4b277e1fcf35c491672dee0611dee114a1e62ddb2e6392f078e536e78aba599f81578f2bf4963fd2d12271f7447bb7cdceea54ffb7b82a3c2
║  cddb050775ae50cc61388526e0932aa9da80dedc105414362543da190f2b32dce668109d11ef14a86a28482dbd1c812c8238cd09eff93643a5dac2d3533d7e42
║  9a9de72457800401fbdb4ca59590ea65350cfdec83b0d876be1281a6e872f90be171f520a86d4ff8ea52a92762ee74a4a88dc31235151eb21e02b3bc260013ba
║  2666c93f16c50d589c407438a1c3d739d87f4fbd7e50645011b78c4ab7d9cd9b9d0b3720b6628dbf9ad6288050928a16ce3c1d5d90fb09fb8ae610c9b07bd727
║  a61736299a52c18c9a13510a6ad1c64f12d9129c5f6b7f34679d23c4ca46a95644fd77a849c5a2a112d67b663c906177a3f380f2336cd98c6b7e5cf1aa475702
║  aeb07555623dbabf8d55f6005a647794473637ed4f80801dec65a2e3279a57336dd1ab329f6432c2f40d649ff401e4371752183a6783f83ab3bd8c9b6b436f4c
║  276c24466616603a2805e95aa087092cbf6cff6133e61bb2d9925dcf0bd6283475f79d269ae51118b5954790dfab605ed9283cc74e597694be3802b0fb394ce6
║  46e242b705190fdaf02f74830f3e057b6ec335be2f75b42c20324e17212c283315f013965ecb42660c1552b23548b0a173e33cd6ced3450b30bfa7483fbdfa4c
║  680959e07cf08016d953fd4a1cb6018747a9c16d800c9091ddafe1bb8562c479b456f5ad983c249bc69da19df54f89ac3d220bfea480a20fb8fbc720116ef3d7
║  124dc26b4fa3b959d59032b29c09008b4f1799ec8764fc9afbe84d36c9ab6cd480305c79787914f0c44f8fb1bbe031d64e01bded0e567e337e9213037875b643
║  6ad9843659d8b9673550c6afdfbe2687ba71c90cd3e217ae36fe5abda34c867e4cf62437e6d68b4e9326d437c58a79df44345f6602c7aee072201d45b5b7f425
║  8f8d86236d217f9e811db05b9a9d9e5a60ead13286eb19596a83cad13cc8b6245892e23b732d01f9dce6765269cc3c77b86736e8aee6b086dc47daa6661965fa
║  2d471a17f3102e8aca035c55cc5633dc39027f883987700456bcc7167878085b9ac32737ffc21dabc8efcca0deede1efc7c66480205162b1fb7778d731e024ae
║  810ec80111340cdadc51c63f09d46f5e8992e83519aabb2d4cc0f837c8181b5a9017b77bae6f381e948f1e1f966211756caddce6cf3b1d02f93b720878610895
║  99765adc77265ff74ad25d67c6ddc2e522ea17b3de454331615f48092049fc7b58a31e3c03c5482211eeea8165c473393d3f1041da0ee97b4507eae262ff5922
║  7cd9c39a529ea12f0feb36edbeb808b49386e357984aca67a9d030691507914b40ef93123e30696d8b048178cf8193d300ae02df734f9e59f5df425cdff6213b
║  91c14a1230a93b437a9e39630b8b7b0decebf605470687fc0ff18647cdad798e9a061f60bef10f49239d943a60bc8e2552fcc05488f9df812acec6dabcae46cf
║  b4fc1f48d665b836b14631a8da06419ece256a57633f832d7721d42febedc9010c478b650f8946ed31835433254eeef6515beca1eb1e744995844cd60a1772d6
║  a654a993682e1b7743c782cd0db62c59c3e472bdacf386a131b67a3ce2d5989daf722a452771d28c5ebf288c9478d8d474dd42f562f37c889aae8043213079e6
║  ab2fdbef9bf70dd83fe2e78fd96d2038c08f089bc5f9898ae0b558de56f3895915fa8a6e8ae03a16fe58ab198a5c9a201bd4d64896cb1cfac088e4793741e8b3
║  3eba3fa731ff4edcecc51acab570e6c17bb94f04356e0054c992baa33eee5b7b9b6cd721b20843f43c61efa2ba1db62d378e13c65a329d2ff270d72448b1623f
║  494fbec658a875464dff2227293ef77adc05523d6fa5373dc131ea35eaaf8cca4ef8723911874ee3d4aed651b8f4c1aca732fd771fa7e54e7d0150cebe0d964f
║  59237ffb71e4bff406bd04fdfa7c15310878a90b8162b2c9e17bbb1ee0d553fd775bcda6c4b4e9a9063af368873435b83da34e0b73d7e856bcd54e32dab9e206
║  2fffe219770a0bae9c7da3046b8caf9fcb7eb54d28c4019f14a0f7847e3cb157dd78c6ca5362496bfb03fcd0029f14428ffc897fee574d9c4aa96597cef62986
║  c934a6b1d8d8e2d8529a4b4eb0a5fda07abe72b85d2e81aa22837511de2ab0dda2302af5d1249dda21ee4ff9f9c68a9b0a7996b3d90c81d0bb558371d3767759
║  62b2fc82d971816dbee9a9c851140732751c92b093693d67ae8acd8f029bf33e1c9e3c1cfcac6be17ab5d9cce2103c600b460dfe7058350bdd68f6739900f2e0
║  d36c5680985b8effc239a66701ab3887b11a973d9e656064e06e175432c17f8d85a9f35588f99112c05ab97406bd6a09a6933db4c5ad88c377bbc193d05b1488
║  b547783e2c6ed3479b65b7a62936efa60f3bce7a79a4e484036731938f46b7e69aa02d3c9f901d81d29f96778fcf2bb8ae02c2c6cc7480993e6c1c9c7caf1649
║  6ea55338856d58b21e30461ecf6346f33248c9765f05c782ae7b6aae140df6d71da703e6d0101a264a30ffbbfdd9070a6904358e8303c37e1adf3d5708358968
║  36833d959f24de190aa7db8e87f1475e0074481fdaa4cedb68fe5cec4c9765f2426211ebd579f8dfb82e150c8900d277a9f0072b751f15835215c11227225057
║  8a2b9ae7a0ded5225d87d437784b7abf0a776d6e2b319117aac8ccb451cb27b03245dc3482703e582086951a767455804e3cfe9f9efca02c4d823ceaf8e1c59d
║  9df1acbd9adeb1a68b764e81695bbe7e90f9853168246d9d651adf456fb8dba9ba9b262b6fb7cffae8dc663c5f71c88b161d2143ad88825b34f7fa8efa70f3b6
║  4dd199d807248daf5296679444d7dd54a896fdd572b507d02a2803466b3293a8b50f2b36979706f845ffec90276ae3d91435a7bb2ad7e081832612bff4ef658b
║  4a2c202009791e79885c8d04e1225fb48e2e391c22069a96b16bef2a7cf1282904a4655f4200cc753ac6cb117fcae1bb3f86e5f16c62c1cb5aa1193bd2998cc0
║  d1d7eb3652ec4be6a1ab764294203410e3c938c77088b95ff8e6f8952786d8052b1d37f1b27dbf1188b43d0edc02f643711fa02ddf7e8ff197eebd29b6fb4785
║  7f86b0eb0feb4113528b987e2e7fbd8295683d76ea0b426a501abab6bc9f73996952ed215c7e8aaac4ee1dbda3be24aa7688fc973e77bda9cc15e560aa80751d
║  78b6a9ef23486152edb523b4d1083f36287227c2bb9bd930d3b17d63619f5adcab979ceb6b4d054d0655a8b681c642f88851675ac3069735218794862c00c6ea
║  acf572fca5f4b7d93b89ed87e1eff3316078c2b1bc46b46de031b3257def3afd7cd329a8f9e94c82e6e586553450270cdd783568ca5d0c119888ec8c2fd632cc
║  b216146fe6c92150ebd33c905fc71a155d5f8bce3a726a59363d160553e5bc28798fc6589ce91ea093218445d1dfdedd46c5b420a775bf71b68540491e9af207
║  1b949f30b99c299b7c2e81873e67f3003cca364f88be4b954ce5954939da9188d6c616c87c7cec383fb167f10e3dac994a03ead979b97a9e58860e86913cba58
║  1ac49d3d8bcb1d93a1795aa3358f32ee04e2a60f6c0b2a402cdf68e7e0072d8a843ceea59dde87fee515f82ba33fe8e9afaf7b2326113a088ff05edfe449eb13
║  0efd0c61cffe7e24cc4b2b415e067cdf181e0d5ecfeb06e5a5bbaded14591c366274d3ee6a8378d7bc273805250f4ad1b1b54d3dd3227a1c67fc22a8c7d78433
║  6e4c7343e1ed957112321b9e058491830769cbccf3881401c485440345cfd82e1b390a72da50b4841d44c760a9ab42e4b6535629d679c072d8d128cf694983ee
║  cece0e4ea394309767c7e39bf01fe7c8692721b4b35dd19d7ac7cb4d56be6d38315bd19beaf06122bb47cd80219adebf7db0811611ee69b961e3237cc4480265
║  0a374254f9375f6676a7cc070f6a6f9099d3d7ed2364717e838a8eafb4b6defb03532c3a405b8b8ef9011735546595b2c3c4cedcfafd313f6f818ba7d2f50000
║  0000000000000000000000050b14202229363e
╚═══ 1 ═══╝
*)
