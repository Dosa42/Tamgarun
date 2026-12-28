(*
UAGL ─ MlkemBasemul_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_poly_add, mlkem_poly_sub, mlkem_basemul, mlkem_poly_basemul against
   &+, &- and basemul of Spec/Rq.ec.  The output region is one of the inputs or
   disjoint from it (sep32).

   uagl_poly_add_ph     r[i] = a[i] + b[i], liftw r = liftw a &+ liftw b
   uagl_poly_sub_ph     r[i] = a[i] - b[i], liftw r = liftw a &+ (&-) (liftw b)
                        condition: the sum, or difference, is an INT32
   bmz_spec             twiddle of pair ii = 17^(2 br7(ii) + 1) * 2^16 mod q
   basemul_h            the two words stored by one mlkem_basemul
   poly_basemul_h       the 256 words stored by mlkem_poly_basemul
   uagl_poly_basemul_h  acc = 0:  r = basemul a b * 2^-16
                        acc <> 0: r = r + basemul a b * 2^-16
                        condition: |a[i] b[j]| < 2^15 q; for acc <> 0 also
                        |r[i]| <= 2^31 - 6657 *)
require import AllCore IntDiv List StdOrder BitEncoding.
(*---*) import IntOrder BitReverse BS2Int.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256.
require import NttTree.
from Spec require import GFq Rq NttRing.
(*---*) import Zq.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import Listred.

(* ------------------------------------------------------------------------- *)
(* Regions                                                                    *)

op sep32 (r a : int) = a = r \/ a + 1024 <= r \/ r + 1024 <= a.

lemma store_sep (m : global_mem_t) (r a i j : int) (w : W32.t) :
  sep32 r a => 0 <= i < 256 => 0 <= j < 256 =>
  (coefs_at (storeW32 m (r + 4 * i) w) a).[j]
  = if a = r /\ j = i then w else (coefs_at m a).[j].
proof.
move=> hs hi hj; rewrite /coefs_at !Array256.initiE //=.
case: (a = r /\ j = i) => [[->> ->>] | hne]; first by rewrite store_load32_eq.
by rewrite store_load32_neq //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* poly_add / poly_sub                                                        *)

op [opaque] zinv (f : W32.t -> W32.t -> W32.t) (A B : wpoly) (r a b : int)
                 (m0 m : global_mem_t) (n : int) =
     sep32 r a /\ sep32 r b /\ frame32 m0 m r
  /\ (forall j, 0 <= j < n => (coefs_at m r).[j] = f A.[j] B.[j])
  /\ (forall j, n <= j < 256 => (coefs_at m a).[j] = A.[j] /\ (coefs_at m b).[j] = B.[j]).

lemma zinv0 f A B r a b m0 :
  sep32 r a => sep32 r b => coefs_at m0 a = A => coefs_at m0 b = B =>
  zinv f A B r a b m0 m0 0.
proof. by move=> h1 h2 <- <-; rewrite /zinv /frame32 /=; smt(). qed.

lemma zinv_rd f A B r a b m0 m n :
  zinv f A B r a b m0 m n => 0 <= n < 256 =>
  loadW32 m (a + 4 * n) = A.[n] /\ loadW32 m (b + 4 * n) = B.[n].
proof. by rewrite /zinv => [#] _ _ _ _ h hn; rewrite !coefs_load //; smt(). qed.

lemma zinvS f A B r a b m0 m n :
  zinv f A B r a b m0 m n => 0 <= n < 256 =>
  zinv f A B r a b m0 (storeW32 m (r + 4 * n) (f A.[n] B.[n])) (n + 1).
proof.
rewrite /zinv => [#] h1 h2 hf h3 h4 hn; do! split => //.
+ by apply frame32_store.
+ move=> j hj; rewrite (store_sep m r r n j) 1..3:/# /=.
  by case: (j = n) => [->> // | hne]; apply h3; smt().
move=> j hj; rewrite (store_sep m r a n j) // 1:/# (store_sep m r b n j) // 1:/#.
by smt().
qed.

lemma zinv_end f A B r a b m0 m :
  zinv f A B r a b m0 m 256 =>
  coefs_at m r = Array256.map2 f A B /\ frame32 m0 m r.
proof.
rewrite /zinv => [#] _ _ hf h _; split => //.
by apply Array256.tP => i hi; rewrite h // Array256.map2iE.
qed.

lemma trunc_addW (x y : W32.t) : u_trunc32 (u_add (u_sext32 x) (u_sext32 y)) = x + y.
proof. by rewrite /u_add /u_sext32 W64.of_intD' trunc_of W32.of_intD !sintK32. qed.

lemma trunc_subW (x y : W32.t) : u_trunc32 (u_sub (u_sext32 x) (u_sext32 y)) = x - y.
proof. by rewrite /u_sub /u_sext32 W64.of_intS' trunc_of W32.of_intS !sintK32. qed.

hoare poly_add_h (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_add :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _r) = Array256.map2 W32.(+) A B /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_b = _b /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\
       to_uint _a + 1024 <= 18446744073709551616 /\
       to_uint _b + 1024 <= 18446744073709551616 /\ 0 <= to_uint v_i <= 256 /\
       zinv W32.(+) A B (to_uint _r) (to_uint _a) (to_uint _b) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hb hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have [ea eb] := zinv_rd _ _ _ _ _ _ _ _ _ hinv _; 1: smt().
  rewrite !addr32 1..6:/# ea eb trunc_addW ei.
  by have h := zinvS _ _ _ _ _ _ _ _ _ hinv _; smt().
auto => /> &hr hr ha hb h1 h2 hsafe; split; first by apply zinv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 256 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e => /zinv_end.
qed.

hoare poly_sub_h (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_sub :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _r) = Array256.map2 (fun (x y : W32.t) => x - y) A B /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_b = _b /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\
       to_uint _a + 1024 <= 18446744073709551616 /\
       to_uint _b + 1024 <= 18446744073709551616 /\ 0 <= to_uint v_i <= 256 /\
       zinv (fun (x y : W32.t) => x - y) A B (to_uint _r) (to_uint _a) (to_uint _b)
            _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hb hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have [ea eb] := zinv_rd _ _ _ _ _ _ _ _ _ hinv _; 1: smt().
  rewrite !addr32 1..6:/# ea eb trunc_subW ei.
  by have /= h := zinvS _ _ _ _ _ _ _ _ _ hinv _; smt().
auto => /> &hr hr ha hb h1 h2 hsafe; split; first by apply zinv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 256 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e => /zinv_end.
qed.

lemma poly_add_ll : islossless UMlkem.f_mlkem_poly_add.
proof.
proc; while (0 <= to_uint v_i <= 256) (256 - to_uint v_i).
- move=> z; auto => /> &hr hi0 hi1 hlt.
  by have := step_ok v_i{hr} 256 _ _ hlt; smt().
by auto => /> i h0 h1 h2; rewrite ltc //; smt().
qed.

lemma poly_sub_ll : islossless UMlkem.f_mlkem_poly_sub.
proof.
proc; while (0 <= to_uint v_i <= 256) (256 - to_uint v_i).
- move=> z; auto => /> &hr hi0 hi1 hlt.
  by have := step_ok v_i{hr} 256 _ _ hlt; smt().
by auto => /> i h0 h1 h2; rewrite ltc //; smt().
qed.

(* Sum and difference in Z_q                                                  *)
lemma liftw_add (A B : wpoly) :
  (forall i, 0 <= i < 256 =>
     -2147483648 <= W32.to_sint A.[i] + W32.to_sint B.[i] < 2147483648) =>
  liftw (Array256.map2 W32.(+) A B) = liftw A &+ liftw B.
proof.
move=> h; apply Array256.tP => i hi.
rewrite liftwE // Array256.map2iE // /(&+) Array256.map2iE // !liftwE //= -incoeffD.
by congr; apply W32.to_sintD_small => /=; have := h i hi; smt().
qed.

lemma liftw_sub (A B : wpoly) :
  (forall i, 0 <= i < 256 =>
     -2147483648 <= W32.to_sint A.[i] - W32.to_sint B.[i] < 2147483648) =>
  liftw (Array256.map2 (fun (x y : W32.t) => x - y) A B) = liftw A &+ (&-) (liftw B).
proof.
move=> h; apply Array256.tP => i hi.
rewrite liftwE // Array256.map2iE // /(&+) Array256.map2iE // (liftwE A) //.
rewrite /(&-) (mapiE _ (liftw B)) // (liftwE B) //=.
rewrite -incoeffN -incoeffD.
by congr; rewrite W32.to_sintB_small /=; have := h i hi; smt().
qed.

hoare uagl_poly_add_h (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_add :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    (forall i, 0 <= i < 256 =>
       -2147483648 <= W32.to_sint A.[i] + W32.to_sint B.[i] < 2147483648) /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &+ liftw B /\
    (forall i, 0 <= i < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] = W32.to_sint A.[i] + W32.to_sint B.[i]) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
conseq (poly_add_h A B _r _a _b _m) => //.
move=> &hr [#] _ _ _ _ _ _ _ _ _ _ _ h _ mem safe [#] hC hf hs.
rewrite hC liftw_add //=; do! split => //.
move=> i hi; rewrite Array256.map2iE //= W32.to_sintD_small //=.
by have := h i hi; smt().
qed.

phoare uagl_poly_add_ph (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_add :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    (forall i, 0 <= i < 256 =>
       -2147483648 <= W32.to_sint A.[i] + W32.to_sint B.[i] < 2147483648) /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &+ liftw B /\
    (forall i, 0 <= i < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] = W32.to_sint A.[i] + W32.to_sint B.[i]) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_add_ll (uagl_poly_add_h A B _r _a _b _m). qed.

hoare uagl_poly_sub_h (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_sub :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    (forall i, 0 <= i < 256 =>
       -2147483648 <= W32.to_sint A.[i] - W32.to_sint B.[i] < 2147483648) /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &+ (&-) (liftw B) /\
    (forall i, 0 <= i < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] = W32.to_sint A.[i] - W32.to_sint B.[i]) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
conseq (poly_sub_h A B _r _a _b _m) => //.
move=> &hr [#] _ _ _ _ _ _ _ _ _ _ _ h _ mem safe [#] hC hf hs.
rewrite hC liftw_sub //=; do! split => //.
move=> i hi; rewrite Array256.map2iE //= W32.to_sintB_small //=.
by have := h i hi; smt().
qed.

phoare uagl_poly_sub_ph (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_sub :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    (forall i, 0 <= i < 256 =>
       -2147483648 <= W32.to_sint A.[i] - W32.to_sint B.[i] < 2147483648) /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &+ (&-) (liftw B) /\
    (forall i, 0 <= i < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] = W32.to_sint A.[i] - W32.to_sint B.[i]) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_sub_ll (uagl_poly_sub_h A B _r _a _b _m). qed.

(* ------------------------------------------------------------------------- *)
(* One base multiplication                                                    *)

op bm0 (a0 a1 b0 b1 z : int) : int = mont_int (mont_int (a1 * b1) * z) + mont_int (a0 * b0).
op bm1 (a0 a1 b0 b1 : int) : int = mont_int (a0 * b1) + mont_int (a1 * b0).
op acc_val (acc : W64.t) (x : int) : int = if acc = W64.zero then 0 else x.

op sgn (m : global_mem_t) (p : int) : int = W32.to_sint (loadW32 m p).

lemma sgn_rng m p : -2147483648 <= sgn m p < 2147483648.
proof. by have /= h := W32.to_sint_cmp (loadW32 m p); rewrite /sgn /#. qed.

lemma sext_sgn m p : u_sext32 (loadW32 m p) = W64.of_int (sgn m p).
proof. by []. qed.

lemma bm_bnd (a0 a1 b0 b1 z : int) :
  `|a0 * b0| < 109084672 => `|a0 * b1| < 109084672 =>
  `|a1 * b0| < 109084672 => `|a1 * b1| < 109084672 => `|z| <= 1664 =>
     -3329 < mont_int (a1 * b1) < 3329
  /\ -3329 < mont_int (mont_int (a1 * b1) * z) < 3329
  /\ -3329 < mont_int (a0 * b0) < 3329
  /\ -3329 < mont_int (a0 * b1) < 3329
  /\ -3329 < mont_int (a1 * b0) < 3329.
proof.
move=> h00 h01 h10 h11 hz.
have h1 := mont_int_bnd (a1 * b1) _; 1: smt().
have h2: `|mont_int (a1 * b1) * z| <= 3329 * 1664.
+ by rewrite normrM; apply ler_pmul; smt().
have h3 := mont_int_bnd (mont_int (a1 * b1) * z) _; 1: smt().
have h4 := mont_int_bnd (a0 * b0) _; 1: smt().
have h5 := mont_int_bnd (a0 * b1) _; 1: smt().
have h6 := mont_int_bnd (a1 * b0) _; 1: smt().
by do! split; smt().
qed.

hoare basemul_h (_r _a _b _o _z _acc : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_basemul :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_o = _o /\ v_zeta = _z /\ v_acc = _acc /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\ to_uint _o + 1 < 256 /\ `|to_sint _z| <= 1664 /\
    (let a0 = sgn _m (to_uint _a + 4 * to_uint _o) in
     let a1 = sgn _m (to_uint _a + 4 * (to_uint _o + 1)) in
     let b0 = sgn _m (to_uint _b + 4 * to_uint _o) in
     let b1 = sgn _m (to_uint _b + 4 * (to_uint _o + 1)) in
       `|a0 * b0| < 109084672 /\ `|a0 * b1| < 109084672 /\
       `|a1 * b0| < 109084672 /\ `|a1 * b1| < 109084672)
    ==>
    UGhost.safe /\
    (let a0 = sgn _m (to_uint _a + 4 * to_uint _o) in
     let a1 = sgn _m (to_uint _a + 4 * (to_uint _o + 1)) in
     let b0 = sgn _m (to_uint _b + 4 * to_uint _o) in
     let b1 = sgn _m (to_uint _b + 4 * (to_uint _o + 1)) in
     let c0 = sgn _m (to_uint _r + 4 * to_uint _o) in
     let c1 = sgn _m (to_uint _r + 4 * (to_uint _o + 1)) in
     Glob.mem = storeW32
       (storeW32 _m (to_uint _r + 4 * to_uint _o)
          (W32.of_int (bm0 a0 a1 b0 b1 (to_sint _z) + acc_val _acc c0)))
       (to_uint _r + 4 * (to_uint _o + 1))
       (W32.of_int (bm1 a0 a1 b0 b1 + acc_val _acc c1))).
proof.
proc.
wp; ecall (fqmul_h v_a1 v_b0); wp; ecall (fqmul_h v_a0 v_b1).
wp; ecall (fqmul_h v_a0 v_b0); wp; ecall (fqmul_h v_x v_zeta).
wp; ecall (fqmul_h v_a1 v_b1).
auto => /> &hr hsafe hr ha hb ho hz.
have hlo := W64.to_uint_cmp _o.
have eo: to_uint (u_add _o W64.one) = to_uint _o + 1 by rewrite uaddc //; smt().
rewrite !addr32 1..12:/# eo !sext_sgn.
have sg: forall p, to_sint (W64.of_int (sgn _m p)) = sgn _m p.
+ by move=> p; rewrite sint_small //; smt(sgn_rng).
rewrite !sg.
have ra0 := sgn_rng _m (to_uint _a + 4 * to_uint _o).
have ra1 := sgn_rng _m (to_uint _a + 4 * (to_uint _o + 1)).
have rb0 := sgn_rng _m (to_uint _b + 4 * to_uint _o).
have rb1 := sgn_rng _m (to_uint _b + 4 * (to_uint _o + 1)).
pose a0 := sgn _m (to_uint _a + 4 * to_uint _o).
pose a1 := sgn _m (to_uint _a + 4 * (to_uint _o + 1)).
pose b0 := sgn _m (to_uint _b + 4 * to_uint _o).
pose b1 := sgn _m (to_uint _b + 4 * (to_uint _o + 1)).
move=> h00 h01 h10 h11.
have [#] m1 m1' _ _ _ _ _ _ _ _ := bm_bnd a0 a1 b0 b1 (to_sint _z) h00 h01 h10 h11 hz.
have em: to_sint (W64.of_int (mont_int (a1 * b1))) = mont_int (a1 * b1).
+ by rewrite sint_small //; smt().
rewrite em /u_add !W64.of_intD' !trunc_of.
split; first by smt().
move=> _ _ _ _; split; first by smt().
move=> _ _ _ _; split; first by smt().
move=> _ _ _ _; split.
+ move=> hnz; split; first by smt().
  by rewrite /bm0 /bm1 /acc_val; have ->: _acc = W64.zero <=> false by smt().
move=> hnz; split; first by smt().
by rewrite /bm0 /bm1 /acc_val; have ->: _acc = W64.zero <=> true by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Twiddles: pair ii is taken modulo X^2 - zeta^(2 br7(ii) + 1)               *)

section.
hint simplify bs2int_nil, bs2int_cons.

lemma br_pair n : 0 <= n < 64 =>
     bitrev (64 + n) = 2 * bitrev (2 * n) + 1
  /\ bitrev (64 + n) + 128 = 2 * bitrev (2 * n + 1) + 1.
proof.
move=> hn; have: n \in range 0 64 by rewrite mem_range.
clear hn; move: n; rewrite -allP /range -iotaredE /=.
by with hint +listred (rewrite /bitrev; cbv delta).
qed.
end section.

op bmz (ii : int) : int =
  if ii %% 2 = 0 then tw32 (zpow (64 + ii %/ 2)) else - tw32 (zpow (64 + ii %/ 2)).

lemma bmz_even n : bmz (2 * n) = tw32 (zpow (64 + n)).
proof.
rewrite /bmz; have -> /=: 2 * n %% 2 = 0 by smt().
by have ->: 2 * n %/ 2 = n by smt().
qed.

lemma bmz_odd n : bmz (2 * n + 1) = - tw32 (zpow (64 + n)).
proof.
rewrite /bmz; have -> /=: (2 * n + 1) %% 2 = 1 by smt().
by have ->: (2 * n + 1) %/ 2 = n by smt().
qed.

lemma bmz_bnd ii : `|bmz ii| <= 1664.
proof. by rewrite /bmz /tw32; smt(cq_bnd). qed.

lemma incoeff_cong x y : x %% 3329 = y %% 3329 => incoeff x = incoeff y.
proof. by move=> h; apply/eq_incoeff; rewrite /coeffcgr qE. qed.

lemma incoeff_tw32 x : incoeff (tw32 x) = incoeff x * incoeff 65536.
proof. by rewrite -incoeffM; apply incoeff_cong; rewrite /tw32 cq_cong. qed.

lemma incoeff_mont x : incoeff (mont_int x) = incoeff x * incoeff 169.
proof. by rewrite -incoeffM; apply incoeff_cong; apply mont_int_169. qed.

lemma r_rinv : incoeff 65536 * incoeff 169 = Zq.one.
proof. by rewrite -incoeffM; apply incoeff_cong. qed.

lemma incoeff_zpow i : incoeff (zpow i) = ZqRing.exp zroot (bitrev i).
proof.
have /= hb := bitrev_rg i.
rewrite -incoeff_zpw 1:/#; apply incoeff_cong.
by rewrite /zpow /zpw /= modz_mod (pmod_small (bitrev i)) 1:/#.
qed.

lemma bmz_spec ii :
  0 <= ii < 128 =>
  incoeff (bmz ii) = ZqRing.exp zroot (2 * br ii + 1) * incoeff 65536.
proof.
move=> hii; pose n := ii %/ 2.
have hn: 0 <= n < 64 by smt().
have [h0 h1] := br_pair n hn.
have hz: incoeff (tw32 (zpow (64 + n))) = ZqRing.exp zroot (bitrev (64 + n)) * incoeff 65536.
+ by rewrite incoeff_tw32 incoeff_zpow.
rewrite /bmz -/n -bitrev_br; case: (ii %% 2 = 0) => hp.
+ by rewrite hz h0; have ->: 2 * n = ii by smt().
have e: 2 * n + 1 = ii by smt().
rewrite incoeffN hz -e -h1 (ZqRing.exprD zroot (bitrev (64 + n)) 128) 1:unit_zroot_ring.
rewrite exp_zroot_128.
have ->: incoeff (-1) = - Zq.one by rewrite incoeffN.
by ring.
qed.

(* ------------------------------------------------------------------------- *)
(* The 256 output coefficients                                                *)

op bmcoef (A B R : wpoly) (acc : W64.t) (i : int) : int =
  let ii = i %/ 2 in
  let a0 = W32.to_sint A.[2 * ii] in let a1 = W32.to_sint A.[2 * ii + 1] in
  let b0 = W32.to_sint B.[2 * ii] in let b1 = W32.to_sint B.[2 * ii + 1] in
  (if i %% 2 = 0 then bm0 a0 a1 b0 b1 (bmz ii) else bm1 a0 a1 b0 b1)
  + acc_val acc (W32.to_sint R.[i]).

op bok (A B : wpoly) =
  forall i j, 0 <= i < 256 => 0 <= j < 256 =>
    `|W32.to_sint A.[i] * W32.to_sint B.[j]| < 109084672.

lemma bok_bnd A B (Ba Bb : int) :
  cbnd A Ba => cbnd B Bb => 0 <= Ba => 0 <= Bb => Ba * Bb < 109084672 => bok A B.
proof.
move=> hA hB h0 h1 h i j hi hj; rewrite normrM.
apply (ler_lt_trans (Ba * Bb)) => //.
by apply ler_pmul; have := hA i hi; have := hB j hj; smt().
qed.

op [opaque] binv (A B R : wpoly) (acc : W64.t) (r a b : int) (m0 m : global_mem_t) (c : int) =
     sep32 r a /\ sep32 r b /\ frame32 m0 m r
  /\ (forall j, 0 <= j < c => (coefs_at m r).[j] = W32.of_int (bmcoef A B R acc j))
  /\ (forall j, c <= j < 256 => (coefs_at m r).[j] = R.[j] /\ (coefs_at m a).[j] = A.[j]
                             /\ (coefs_at m b).[j] = B.[j]).

lemma binv0 A B R acc r a b m0 :
  sep32 r a => sep32 r b => coefs_at m0 r = R => coefs_at m0 a = A => coefs_at m0 b = B =>
  binv A B R acc r a b m0 m0 0.
proof. by move=> h1 h2 <- <- <-; rewrite /binv /frame32 /=; smt(). qed.

lemma binv_rd A B R acc r a b m0 m c i :
  binv A B R acc r a b m0 m c => 0 <= c => c <= i < 256 =>
     sgn m (r + 4 * i) = W32.to_sint R.[i]
  /\ sgn m (a + 4 * i) = W32.to_sint A.[i] /\ sgn m (b + 4 * i) = W32.to_sint B.[i].
proof. by rewrite /binv => [#] _ _ _ _ h hc hi; rewrite /sgn !coefs_load 1..3:/#; smt(). qed.

lemma binvS A B R acc r a b m0 m k :
  binv A B R acc r a b m0 m (2 * k) => 0 <= k < 128 =>
  binv A B R acc r a b m0
    (storeW32 (storeW32 m (r + 4 * (2 * k)) (W32.of_int (bmcoef A B R acc (2 * k))))
              (r + 4 * (2 * k + 1)) (W32.of_int (bmcoef A B R acc (2 * k + 1))))
    (2 * (k + 1)).
proof.
rewrite /binv => [#] h1 h2 hf h3 h4 hk; do! split => //.
+ by apply frame32_store; [apply frame32_store | ] => //; smt().
+ move=> j hj.
  rewrite (store_sep _ r r (2 * k + 1) j) 1..3:/# (store_sep _ r r (2 * k) j) 1..3:/# /=.
  case: (j = 2 * k + 1) => [->> // | hne1]; case: (j = 2 * k) => [->> // | hne2].
  by apply h3; smt().
move=> j hj.
rewrite (store_sep _ r r (2 * k + 1) j) 1..3:/# (store_sep _ r r (2 * k) j) 1..3:/#.
rewrite (store_sep _ r a (2 * k + 1) j) // 1,2:/# (store_sep _ r a (2 * k) j) // 1,2:/#.
rewrite (store_sep _ r b (2 * k + 1) j) // 1,2:/# (store_sep _ r b (2 * k) j) // 1,2:/#.
by smt().
qed.

lemma binv_end A B R acc r a b m0 m :
  binv A B R acc r a b m0 m 256 =>
  coefs_at m r = Array256.init (fun i => W32.of_int (bmcoef A B R acc i)) /\ frame32 m0 m r.
proof.
rewrite /binv => [#] _ _ hf h _; split => //.
by apply Array256.tP => i hi; rewrite h // Array256.initiE.
qed.

hoare basemul_inv (A B R : wpoly) (_r _a _b _acc : W64.t) (_m : global_mem_t) (k : int) :
  UMlkem.f_mlkem_basemul :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_acc = _acc /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\ bok A B /\
    0 <= k < 128 /\ to_uint v_o = 2 * k /\ to_sint v_zeta = bmz k /\
    binv A B R _acc (to_uint _r) (to_uint _a) (to_uint _b) _m Glob.mem (2 * k)
    ==>
    UGhost.safe /\
    binv A B R _acc (to_uint _r) (to_uint _a) (to_uint _b) _m Glob.mem (2 * (k + 1)).
proof.
exists* Glob.mem, v_o, v_zeta; elim* => m o z.
conseq (basemul_h _r _a _b o z _acc m) => />.
+ move=> &hr hsafe hr ha hb hok hk0 hk1 ho hz hinv.
  have [#] _ ea0 eb0 := binv_rd _ _ _ _ _ _ _ _ _ _ (2 * k) hinv _ _; 1,2: smt().
  have [#] _ ea1 eb1 := binv_rd _ _ _ _ _ _ _ _ _ _ (2 * k + 1) hinv _ _; 1,2: smt().
  rewrite ho hz ea0 eb0 ea1 eb1.
  by do! split; [smt() | apply bmz_bnd | apply hok; smt() | apply hok; smt()
                | apply hok; smt() | apply hok; smt()].
move=> &hr hsafe hr ha hb hok hk0 hk1 ho hz hinv safe _.
have [#] er0 ea0 eb0 := binv_rd _ _ _ _ _ _ _ _ _ _ (2 * k) hinv _ _; 1,2: smt().
have [#] er1 ea1 eb1 := binv_rd _ _ _ _ _ _ _ _ _ _ (2 * k + 1) hinv _ _; 1,2: smt().
rewrite ho hz er0 ea0 eb0 er1 ea1 eb1.
have := binvS _ _ _ _ _ _ _ _ _ _ hinv _; 1: smt().
rewrite /bmcoef /=.
have ->: 2 * k %/ 2 = k by smt().
have ->: (2 * k + 1) %/ 2 = k by smt().
have ->: 2 * k %% 2 = 0 by smt().
by have ->: (2 * k + 1) %% 2 = 1 by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_basemul                                                         *)

hoare poly_basemul_h (A B R : wpoly) (_r _a _b _acc : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_basemul :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_acc = _acc /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _r) = R /\ coefs_at _m (to_uint _a) = A /\
    coefs_at _m (to_uint _b) = B /\ bok A B /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _r) = Array256.init (fun i => W32.of_int (bmcoef A B R _acc i)) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_b = _b /\ v_acc = _acc /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\
       to_uint _a + 1024 <= 18446744073709551616 /\
       to_uint _b + 1024 <= 18446744073709551616 /\ bok A B /\ 0 <= to_uint v_i <= 64 /\
       binv A B R _acc (to_uint _r) (to_uint _a) (to_uint _b) _m Glob.mem (4 * to_uint v_i)).
- wp; ecall (basemul_inv A B R _r _a _b _acc _m (2 * to_uint v_i + 1)).
  wp; ecall (basemul_inv A B R _r _a _b _acc _m (2 * to_uint v_i)).
  auto => /> &hr hsafe hr ha hb hok hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 64 by move: hlt; rewrite ltc //; smt().
  have ezi: to_uint (u_add (W64.of_int 64) v_i{hr}) = 64 + to_uint v_i{hr}.
  + by rewrite uaddv to_uint_small //; smt().
  have eo: to_uint (u_mul (W64.of_int 4) v_i{hr}) = 4 * to_uint v_i{hr}.
  + by rewrite /u_mul W64.to_uintM_small /=; smt().
  have eo2: to_uint (u_add (u_mul (W64.of_int 4) v_i{hr}) (W64.of_int 2)) = 4 * to_uint v_i{hr} + 2.
  + by rewrite uaddc // eo; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have [es hs] := sext_sint g_mlkem_zetas.[64 + to_uint v_i{hr}].
  have ez := zetas_ok (64 + to_uint v_i{hr}) _; 1: smt().
  have en: to_sint (u_sub W64.zero (u_sext32 g_mlkem_zetas.[64 + to_uint v_i{hr}]))
           = - tw32 (zpow (64 + to_uint v_i{hr})).
  + rewrite /u_sub /u_sext32 W64.of_intS' /= sint_small; 1: smt().
    by rewrite ez.
  have b0: bmz (2 * to_uint v_i{hr}) = tw32 (zpow (64 + to_uint v_i{hr})).
  + by apply bmz_even.
  have b1: bmz (2 * to_uint v_i{hr} + 1) = - tw32 (zpow (64 + to_uint v_i{hr})).
  + by apply bmz_odd.
  rewrite ezi eo eo2 ei es ez en b0 b1.
  have ->: 2 * (2 * to_uint v_i{hr}) = 4 * to_uint v_i{hr} by ring.
  split; first by do! split => //; smt().
  move=> _ _ _ _ _ _ _ mem safe hsf hinv1; split; first by smt().
  move=> _ _ _ _ mem0 safe0 hsf0 hinv2; split; first by smt().
  by have ->: 4 * (to_uint v_i{hr} + 1) = 2 * (2 * to_uint v_i{hr} + 2) by ring.
auto => /> &hr hr ha hb h1 h2 hok hsafe; split; first by apply binv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 64 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e => /binv_end.
qed.

lemma basemul_ll : islossless UMlkem.f_mlkem_basemul.
proof.
by proc; wp; call fqmul_ll; wp; call fqmul_ll; wp; call fqmul_ll; wp; call fqmul_ll;
   wp; call fqmul_ll; auto.
qed.

lemma uagl_poly_basemul_ll : islossless UMlkem.f_mlkem_poly_basemul.
proof.
proc; while (0 <= to_uint v_i <= 64) (64 - to_uint v_i).
- move=> z; wp; call basemul_ll; wp; call basemul_ll; auto => /> &hr hi0 hi1 hlt.
  by have := step_ok v_i{hr} 64 _ _ hlt; smt().
by auto => /> i h0 h1 h2; rewrite ltc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* FIPS 203 basemul, times 2^-16                                              *)

lemma bmcoef_bnd (A B R : wpoly) (acc : W64.t) (i : int) :
  bok A B => 0 <= i < 256 =>
  `|bmcoef A B R acc i - acc_val acc (W32.to_sint R.[i])| <= 6656.
proof.
move=> hok hi; pose ii := i %/ 2.
have hii: 0 <= ii < 128 by smt().
have := bm_bnd (W32.to_sint A.[2 * ii]) (W32.to_sint A.[2 * ii + 1])
               (W32.to_sint B.[2 * ii]) (W32.to_sint B.[2 * ii + 1]) (bmz ii) _ _ _ _ _; 1..4: by apply hok;
                 smt().
+ by apply bmz_bnd.
by rewrite /bmcoef /= -/ii /bm0 /bm1; smt().
qed.

lemma bmcoef_spec (A B R : wpoly) (acc : W64.t) (i : int) :
  0 <= i < 256 =>
  incoeff (bmcoef A B R acc i)
  = (scale (basemul (liftw A) (liftw B)) (incoeff 169)).[i]
    + incoeff (acc_val acc (W32.to_sint R.[i])).
proof.
move=> hi; pose ii := i %/ 2.
have hii: 0 <= ii < 128 by smt().
have hz := bmz_spec ii hii.
rewrite /bmcoef /= -/ii incoeffD; congr.
rewrite /scale mapiE //= /basemul Array256.initiE //= -/ii /cmplx_mul /=.
rewrite !liftwE 1..4:/#.
case: (i %% 2 = 0) => _ /=.
+ rewrite /bm0 incoeffD !incoeff_mont !incoeffM incoeff_mont incoeffM hz.
  pose x0 := incoeff (W32.to_sint A.[2 * ii]); pose x1 := incoeff (W32.to_sint A.[2 * ii + 1]).
  pose y0 := incoeff (W32.to_sint B.[2 * ii]); pose y1 := incoeff (W32.to_sint B.[2 * ii + 1]).
  pose e := ZqRing.exp zroot (2 * br ii + 1).
  have ->: x1 * y1 * incoeff 169 * (e * incoeff 65536) * incoeff 169
         = x1 * y1 * e * incoeff 169 * (incoeff 65536 * incoeff 169) by ring.
  by rewrite r_rinv; ring.
by rewrite /bm1 incoeffD !incoeff_mont !incoeffM; ring.
qed.

op bmspec (acc : W64.t) (R P : poly) : poly =
  if acc = W64.zero then scale P (incoeff 169) else R &+ scale P (incoeff 169).

lemma basemul_lift (A B R : wpoly) (acc : W64.t) :
  bok A B =>
  (acc <> W64.zero => forall i, 0 <= i < 256 => `|W32.to_sint R.[i]| <= 2147476991) =>
  let C = Array256.init (fun i => W32.of_int (bmcoef A B R acc i)) in
     liftw C = bmspec acc (liftw R) (basemul (liftw A) (liftw B))
  /\ (forall i, 0 <= i < 256 =>
        `|W32.to_sint C.[i] - acc_val acc (W32.to_sint R.[i])| <= 6656).
proof.
move=> hok hR /=.
have hv: forall i, 0 <= i < 256 => W32.to_sint (W32.of_int (bmcoef A B R acc i)) = bmcoef A B R acc i.
+ move=> i hi; rewrite W32.to_sintK_small //=.
  by have := bmcoef_bnd A B R acc i hok hi; rewrite /acc_val; smt().
split; last by move=> i hi; rewrite Array256.initiE //= hv //; apply bmcoef_bnd.
apply Array256.tP => i hi.
rewrite liftwE // Array256.initiE //= hv // bmcoef_spec // /bmspec /acc_val.
case: (acc = W64.zero) => _.
+ have e0: incoeff 0 = Zq.zero by done.
  by rewrite e0; ring.
by rewrite /(&+) Array256.map2iE //= liftwE //; ring.
qed.

hoare uagl_poly_basemul_h (A B R : wpoly) (_r _a _b _acc : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_basemul :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_acc = _acc /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _r) = R /\ coefs_at _m (to_uint _a) = A /\
    coefs_at _m (to_uint _b) = B /\ bok A B /\
    (_acc <> W64.zero => forall i, 0 <= i < 256 => `|W32.to_sint R.[i]| <= 2147476991) /\
    UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = bmspec _acc (liftw R) (basemul (liftw A) (liftw B)) /\
    (forall i, 0 <= i < 256 =>
       `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] - acc_val _acc (W32.to_sint R.[i])| <= 6656) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
conseq (poly_basemul_h A B R _r _a _b _acc _m) => />.
move=> &hr hr ha hb h1 h2 hok hR hsafe mem safe hC hf hsf.
have [e1 e2] := basemul_lift _ _ _ _ hok hR.
by rewrite hC e1 /= => i hi0 hi1; apply e2.
qed.

phoare uagl_poly_basemul_ph (A B R : wpoly) (_r _a _b _acc : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_basemul :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_acc = _acc /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _r) = R /\ coefs_at _m (to_uint _a) = A /\
    coefs_at _m (to_uint _b) = B /\ bok A B /\
    (_acc <> W64.zero => forall i, 0 <= i < 256 => `|W32.to_sint R.[i]| <= 2147476991) /\
    UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = bmspec _acc (liftw R) (basemul (liftw A) (liftw B)) /\
    (forall i, 0 <= i < 256 =>
       `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] - acc_val _acc (W32.to_sint R.[i])| <= 6656) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_poly_basemul_ll (uagl_poly_basemul_h A B R _r _a _b _acc _m). qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemBasemul_UAGL_Proof.ec ◇
║  kapsam ─ 32447 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  dd3d61e8bfa9ea92d1fbf51fe2842d495b8a9b38d8177ce98091494a38e3cd9583e2c1b236db863c7bf5127fb881ddcdd1cbea4dde9a8b65f2521beafc30770a
║
║  da4c42614f8e290fb05fe404812438fb8b363f5c19814f754ba5c7f5bb687342fc5a5516b904a8985147112e827490e88c186b4438603f2253ebbff7de8332e5
║  b3cd5f68fa079b8b51e0a669eeed13791d2a7d335283358fcd83b7aa9ce7cf56b3f83409bc5c683e59a5036e06b7a30a7665409e913fc917a2c2f16138cb453f
║  6ed876bbd7ca1924b666de63087e416f62d5a84a6cc09be58b5923a55801f042a2f41edeef5409546913f3ffb6547ae13ad4c2f66cf355f064df1e398c4c3980
║  f15c29565ade060d2bd3815c863d2b13b630115a745d11950afe6350082fa95f7393548bd30a3ae4a998553550509526e1fc72538af1c5f3d0dfcf753a61c61d
║  42c557a213713a37017baafc73300cfe045f6da20f9f56b6678be7154951d296670f4286af6a02b9042bf9cf2f1159804adcdd63df62bde6f5b7ad62dfdb5f02
║  8afc42792cd0fe19f1ed7628747469eb648a2c87802eeab29e8c2a334db8e879c3617bb3854da47b46810afe0f3289660e3411996ffdd64017f6cddd9a7e5b49
║  4cbf488bdfbfe8f6a98854e14d7f8dc4737d6f563c9e2f530cb83d854a0b6cd851c9e08fcb5f27deac02f7ad3a5a32783139e7673bfea7b20da2e4d68a2864c8
║  2cf263f72020eabd3d836346442b2ac95eb8e5a34341d336457b717da6be93a322ff9c47d18e59f7c0872d1a4a7f875c7f331c894dafb02de13f195180c85af5
║  622a30d2743cac3ea8faa4cb4590a6ae0026300c77671a17aaeca40f270f815d46ecf257f5a9fce4e23df93e0476194bbdf247b53576779578b271e00ec0f0c9
║  c76e609e4a2c9167a1bf97e054c5960cee9ce9c4c22fb6a136c360fbff31dda645c8aeaec87c70025743e77d25c7cb85fbef6643c7a6d949109e3643504600f8
║  2e1641fb2e440dd6abd2fe4fd7b0d95034af25e338f226af2a2d980c1ab9141a2d6a5f1e628337b599ebeb1023146a3397ce44def317806b96e8e7d59fc3192c
║  6eee5add4fff5ca5951a93e09b759b6a4fbda1ce70af1a4a19e1df49ed747da3a717cab301bcba2be171c5e9579c6ac3d3663e708cc5b0f3cfa3c1aff31fe97b
║  2f3f18b63d951f0aff32f219d43788581523b9ba458ad8b82e6b879c2f3619ee66894964b4700dbd860ba9acb08ff2b259e411a464a9da9a315cfe495cf954c1
║  c011f2fd10bdd471d7270daefcb2435bd9df3440b59b9e048aeed01e7b78a88e4d71c3422ac50c38be9c90e80750f790f1479cc477852e6b1413fabfa7d5e8c1
║  dfcba989ac9ffa3b56828d719b7237ff9f9ca2deaa75c920975056092ef2a66f16c3c43685363723ffec66a8ae78f9703e23b6898f3be9d4904e8d013e6f6ab2
║  a8ad0699bab0ef9e5276be5475e08b76d114db03d5ada85d032c47d52850a305d3e7ce0c6b3ee099336b07df963447185bf78a07568e2212a78279f5dfe31e84
║  88d303586d1499c41bb09d0405c6951625a67aa9f70f44dc1c1a8e53db4a14143d6460fdd188761b84488ac2dc9b14c22ca0321cf1f1bad34c4ce4c375a652df
║  d9b01e8d4cb9d53a7ed259674dcf06325abf71986b3110a32978c52c28e9990d304a58c34e30e98014e42b9d893883acec1c4132295c6708ccb3117d7b207e4c
║  447f6a0280380288fcb0668cae2a07610763088ec42f07a2873aef217ae1126d1667fbcc3c411efe5f3d29b8473783f61e983694b2f697c871d4d2985fcbdaaa
║  b4c68d399d1fead402e306b820b80ea60db49ac91097510f1a2f6ee8da0897938b53c0e05cda30c477761932e0a048f8053ae9f81d4cce925aaa9b95fead87b5
║  b8a5b48b472ca8a586f43e3928f645143ca32ea18254ccb41d99c230fb508a610bdf094711b6ddca6a8e867bb2820d53977a3aa2dc97f6ef6cfa1b195ac3ed7a
║  002002f5ff741f3c70157afdee04bb6bf7be964cc5b150d96a3ce254b5caabc0cb47703380e49e1f61a887934edc6cf5a2cd02e1db8e8fc2d2bc17286fb185bd
║  3acf76bba16e57ccabe7122d1c531c9526c2224b2e53be4c409f2da75d3205ed09939ba607869cb5ffbac64db102ff3063c8a1304673767d925ec9b8887bc656
║  e19066f87ef3908c1682f6bc22466e3f20d7bd82aa6f618abb63db6bcf5b14ef5ad9ef33d4d1ef138afacd4312cca558cd3a1b426f73ed916fbf36e8d326523e
║  c152cf2c2df6b0d44967299bc1ff0e12ccf7e8b6cdefe498d2fdc34f35275dee40c2ae734cdf39916543bc6e06c3d875065b2573bb1ca9d696d073cb2727bc69
║  989af41cd88db8e7257a362f158a520e1289b59ab4ab572fb2961064bb761c1bced5fa14a8f75d54cc56bbd9be2309171072f82dbbf6a958c65aefdddc375f24
║  c862e17654ca47ce61567069ae5454c986da46861962b298d36d212563fc030943995e1e6b4bfc693cb3ad679649393e2002700c8d2b6c470fc913bf36fead15
║  ea4a3d574fe99fb36337f4cb6df4c56c3089b07ab0d1fb41d180230b3a22366a565d2555fedc88febc40ee23b18c6cfb9f29d1ad613ae0af511a45816fb85f62
║  e43ee0b726f0b78d02bffa2934f39bcaa15b0d5febfa524c1d76ec4f65aadec0642309f9574972f580d05fce692e761281a1a85efd882b5be2de7208f835907d
║  37ab0543cb62aae0918fe26ef5ab5b79285029fb96bb85f1a4d6f62715fa294e710aecba91a2edd0f659bb50a99ea0660a55a673c7ae2845dfec3eb283f6e73c
║  0e05df7a6d72031483494ab3bfc50f7ef397b3959c0f20f8384539ba1fcf893150ed27329f8414d562051d7734f29012eea84f280f4fcf14d66a54d141d2eea4
║  6acdb9d14abef1ca086cb55e3cf9de6c7737a3608fae5b6406e00a08c4bff086e2b515a7e6c5ac560937706d74edd83a3f640715fd83e446adf8c422c7cc93ba
║  a8d0767f279b8211fa7b5b2ab86bcc1816fb77851fc700abf6ee370bec93abb96b012c492c6aa2486f64c34fa4ff79eea60e6944641d8cdff976a9829e0278c4
║  195beaefb273829f3dde91e4501f533a31ff39497e0d8159bf059591478e8ffc3618c3240a562a85ebac89ba0de3c048b7ab238972c89c714566493235f5008c
║  ee2131e39420e15591f200ea7f2169008d9f03927fb663595f5495b752f58468b0d1f2bd9d0c5e601595fab96469d7c6be1aa68f04194f9458df825281157a7e
║  5aa56be2ed6e3ee833bfec44e1f679e79e679ee323b9f251c119b98e1b54d0050cb7dd430736fb6d83f1156223dca697e810e2eae4fc476515ba2cf139bcac73
║  ea6ea5f9dc0224986c54835bc65d451bc20dbc42d7d2bd11b400e5e5be8d274f33acc46ac9b086794b89fcc6b4aa9b44fd96e23c9b44e7189c91bf5ac7f5dc0b
║  e0fa4065a20a5711eb259c46f0077a98863e300c692a8344126fb39b01aa734a46527f858f9c164111ecd313420d72a9be532fafcaa433aabf0e78d62f4481d0
║  661582e4517db08efb7fb55293178d2358178e52b0c81dc2a5dbefab6bda5c9a4fc9109755a39d4fc65a3650dc8288529275cab9343105b8353447e171fd5952
║  601def17ae36ec8928cab66602633da4181177a4ac35609193f16b4806a356da8b78f5511f461561b3820905f28c47bd15f6d2747541485e51971353bf024454
║  4ac1382b35b1f4bf044c573f675b27ea9dbcc1a151d0b890b0f4e6fad87be642c7ba390e91d1a170fa0e655a0f09433927fdce3474e83d775891c4ed761e32a2
║  8097b99ab9945f2220f871ef62e4ec24fc69f56455a1de2f2a51989f09a4c4054c599b76ad1eb192e62325d444c6500080e57a531136c303a16f019a469f2cc3
║  a8651f71aa54943d995276d39bae382464e47c05977a38367a488c79472430f91609de1324d2632a3d32ff82ac791a137fa1f353c6b3a27e9072cae3904ac9bf
║  b8106ff9e5b1599e8906be32310cf4fc87fb0457b803feaecfcd940eb12431e45c9d4d0c4efb702c429160059a1a61bc867a937675ca299f941602df0c3cb33f
║  504f5efc84b6da5743db763e1ce3f19b2e1de4d62f54f3cdaabcd9621dc1866d0ff95e6b8e3b30e360a7ee85fc4d315abe6e3c2db0911ebd5f28fa68cfa93555
║  bf0b405ff2730bdfecf77af2d341312dcfd73dc59fefc15620eec20163f2120fa35698f397a891252395c61c6ceedd5e5928cc0eb5e66c77cec6808299ed7303
║  bdde6da6ef3909a04ad6ef83b0033aab38fa94350ff586fd8f2a505d07d22609315307ee95fcd2484978db31818ffb4053f667b3f8fa7a9393ff557fe3c30b87
║  503289f2bb0a957656be75d27141a87ea9aa45d01ff2d5904875aeb442943e85b3ed6ef6ca6664ecd6fa1222f1c56a8233533d0d3f88a0267e331cfc56f96f52
║  ae05db874acd81b12d44d694388b36bc100c7a4dfbef1234c0f5af33e7f226e43e0792d6843f8514a935a2bdc2e34076648bf928589755b4b22aefcf4316e3af
║  11527e493438b13d7485bfd870f72bfbea36a461593ade3e227e5e90deb374991c57a469f2ecd30897e5f1d7df10aa4acc0c6477ef6b17cb4dfc5cba9401eb70
║  28e12bf128315f91892c0ab985f2f428b0764f7c7269579db4b5c3caa484742c6090913d5ac24237a4ee00c0ea96ee9c570ff5b1d0f728af3e508eb5aba50f4e
║  aa458fcecb53086c3800a78c4301cbea49c607ac2650b7093f9371a396e2c55bad938a287481e61cd1af0f4fe00f8ea909d1e644607a1038e4c1e9a8fe54a2b8
║  24707d85163406e682a3417aa0ccd78df67f70b8db418c756663d6ac9f0b9b2b30160cd4066fc7f8c270c6bda7bdf38dcf3550d5c43b0891d8c2dece376b4282
║  7cdb9b1ce4b5d9acadba546c673111259832feda241531daf551abdb987007cc7ced6f1b59473c477e4e7b2e3b16cce804496c5c6bcb8e023723ddefe962b42a
║  ec3ccbe0bbab24832a75c17115cdea233ec785ccfc66ec2e064804444b57637a846c7bb97241b90f2a38f68ba069878115e8d2253ef527eee60e3f598a82efff
║  8ac3fef91a9dd0808b62ce651c2b9c69af5df59a19afeda815e56e4aa712357c6c04ac76dac095593f06ea531bf68d982de96f10970732a6e2638eec4c7a5ae9
║  9e17c84422a899424fad3327162d608bd0e206df280878d3760ce6e63ca7669f75562f97c9c9b8af36fb29afeda4eb400c73b5e59dd17c23e64717c54d32cb0e
║  cee9a314b3e787c7756232e1809c8622a40e3d1fa70f2b1bb9344e1aeff1c2533235a214b4ed34400d24bb6a72cd20c74c07213f11bc9f9413392a1d074a3a3c
║  f59b98869ab0f315624892cc0bc1c9efdcdc7a9a4cb7a9fad785ddba1eb269346d66d2a0395c63991c3e67e589abb44e0d1a77d11829dc8aa27f99bc4b0a3dd1
║  009fd4fa70d58050e2003220bbf13c219ec155815f7dc1e88a18c5d2fb62dff8fcb0cc6801aa41dfdca3fef6eaae474634f08a537fb20b1e8136df403a6f8a4f
║  11361ac3662f094c9cf88d65e952fd84834cc212c859f4cf64b8929534d4af9f03a332ac6f6615aa59c49d2e891e68561dd6c4f8b6c1988ce61f23ef4e41201d
║  7b0014d5ab9927af8d3577c9c1d2482edb574ae12f6d63d9680ffdd8b4fb5b0277804f1f2e8b11eb75fe931723d595856e49de0b2517adc5b3c16ddc88774e05
║  47107b6505437ef9a9a6a8dc5a2bb5ed1b008a73421f2afa325dcb058b1b6f29c4741600552ea6f3aad8f2f31da65a565a3821047c5e585fba7311678e9f7a7a
║  92d9101e5f0884e4544ea7b31dcef12a201bc61d07c69f6fdc633d9c8b2762193e85be6d0df7d149227bccf2a902227a720332c4f9d82677849011123c471e86
║  96430036326903e4ac8967ec28e7bd4a12db1565cc822e91fda7fa4efc6d03f76ecefa974503596f49f938b27731b68d81ffed813bb25ef6e76c857624eea32c
║  c4229a1262729df0f124f46f57611b9b8de2f880d414f9496c0d4d75e8c73f92b9b282a811f1e77a72c8e8275c7ba1585cc42de1484eb9302f2866d1b10a7b2a
║  5152758cc57da0ce3c9c7946e4f05aa114716dfdb4d60d1a26e0cea03113d6a476f7418bea9472fb6492cebae88e52388c1dcfc9e54fdb358d908ecfdb167b1a
║  2e0b22a639e8c3bc33ceef7eba362e9f34f268677ff821a9156e9151ece977f1410fcbc88aaf0dbe8edefca994b6e9835b4d81947056875aa9fa346a272edd13
║  560a365cde2dfef7f8bb0b9f079c8532308e8122119703d096d5d18c0bafa73b575360de99ba47cba1b41441475d310eff0ff8c95fe7b5ef1d81b87cb04e40a8
║  fd971f94b1f7a296e062dd627bd49509a3e48e15cb5bfe8d7b11a7fd27f8a7dbcbc03788dd24b5d7675e710e6433701981ec3ec4d037224fcb0b54560332f561
║  559be87d7ce7a319eb538b1ea9c7e37fb5b0649bcfe5aa73fabac6b53e3cff9cb1b72064ebc60d8d1f7684d9975e896c59ecdf45e331c8177a44faea4b7fecfe
║  0d9a9cb7d7f8222b3c41496d905f195f697baaacdc256d9cbaf52028386184a2ca10125380a8aaaed003072d398194aaadf20000000000000000000000000000
║  0000000000000000000000060d0e151a212932
╚═══ 1 ═══╝
*)
