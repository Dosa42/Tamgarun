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
