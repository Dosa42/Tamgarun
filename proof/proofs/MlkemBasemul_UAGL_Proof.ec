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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  485d6a01d0db5fb9061c54dfb0d8a830d0cca6182dadeac4cf4fa567f1bb4baac69ad73d0c4e3eaed9d8162a00297aea788e71c3ea36a079b4e38db2f214e90b
║
║  b0e565f5282f00ec82c1e5101f39c5a294a703c1a60dce89234c8983fc93aaa107e1a6e6d02157502ed7189dd0899ccfadef74c1ad410ed7838a03c4d5b6c36d
║  0165e233eb2661b301425d8a6a83e6012a8003e07efd0214ecd6e417549f520730598393630cd986213b5f512640bd794a80a52efeb2a4bb818cc7ff6078fdaa
║  7550250a723cf1a1612afd68774d9052e4165ed434678f838eeba11ca180794260027a5f09c476a7412fbc8a5cca51655df0ecb2a41f0c99886a6b9d1ef1a262
║  4ff40ea0b45691a64c87c3aa2afa5846489ebe27134942e3194e3c5a191d1173a3120e31ff7867629bbe7270a2aa91d08b9ad8ce23efd26333f769c254016e78
║  16daa35c11627a5499db87ea330bd7bfc65c18c1287b247147549972066062c782e0e35c9724d6a091356ce3f49d9a46ad509e86d0c80c9b987faca8e6b9e039
║  8c8e1c3c4616d6c84581bebd03dd8be496d5a16db98bcc15d5a4217f342a55b0fff47e66537e87019ad6442582bf694e552f8de28fb2f1e33dbb8d22306e7cf9
║  7fa2fc14af0dfc29348f77162bd51d80189b44ff86b58864e69ab40ba24fcc42932dae66ff0f7f3108583a0e5ebc8efa45604042aebd6de8d6bcbc61558179eb
║  4f1113ffeeeb78b92363918caea3d90a84557eefbbb513ff8588a8c53daa1db8248ad22284d6fc52d490b6dc74ef0b6fb884191b91e983fd5b7abf58e968aaac
║  5b7367ff03a4400f28657b0d1d4bea563b292c36b8b73e70564bde63bf5608d870a8e257daaa37441dc816a6b80efde9d3319d0249e4592057b604d039f8a659
║  134d4fff0a3daafb4ae405022e4ebbfea5c9158be9a10ec8cdca0cd1b4469828ba640b393672af0108b555c3e62bc7f3d942991b2d72986746ce9a9c3d66210a
║  8550ad4e8e0a3f6690106d53c46226c5ef4816fa7937d9d14762dc82e1c2035fe569839024972788fca554068c7d40df539d5653b834b68619f4cedbb6ce022c
║  962e2b103bc54784e5b6a027839ef25f63bf515164d6d62a5bfb69184d87942284d2c437b85464e9c658b9fe8e5b59d17bafb0feb0f73186b7cd6dda0de856e3
║  099b701273a4ebff204522850261d6fe01847467d228034eef83f03fc09a7c6e6464b9a2322bdc927dbcbb79016246df03c8d1a57f5e1fd53b9abae1c720a60a
║  0298dc4296f1a879834a91b09c23c7aa985eb153dca2de3e5c50733d020b43b1ac6d27af3d2eaa6fb662ec111879452943b6e96642fefc6d13e0ff595fbcf1e3
║  507a730defa4b4580a53a9db634bef3188403581556a1b5ed5178a5078adfafb206752548222f21d0c5893515bb658e3b3f07bae1292b914aa4260ceba78c4b2
║  0d36db813524fa94554a3bcfaaedf6e726f0e3e6b0ff17f3b73018c95041b3a60d50416600bb08d343f9dc6d3e44a083a2534d60a2b44daaaa9c2ec82b9e419a
║  ad883cae7777b35f3e59f39cf2c0e26b40a3bef3ed27de5b949c2ff2ec56ad07cf5740f935f8aa07d300311dd915835b0d8e8d7b9088cdd32b3937e9a4654600
║  c6ed788e3b46dfb32ca5d92f5bc5ca458092f4ec919359f33d1a9b03c4b20ab4f6c16e0e6d224ad3d57ee67ed778db7a9f659b8590141547cd6c38f6fca16b3a
║  446c22aba96d142bf5ad070a7bc2fbe2a45406a5f5be5e532ce9a63085ce9f2d4d73f116367686dce30e49918bec8990fd5985dd0bf3a192d53a347ee585566a
║  0c8aac5c85affb4287b9dae1d1e7ebde873b59c9c80b74f787ad4731074835f4e0de5b497fad6363fc33d96ed0728be7f21277a8907dff5d4925a4a551cbc5fc
║  3f190659a4bf16e0c821c1a63183f10c9b5ab73cca8d3b31d43f76affcb4e0f14958c3242ed86042e6137874d98916908b758694015ec8c56d63de10eeb9da3f
║  2ee86ff8da978c1de229a0cfc3586b820c353369ba70b18fdba8344f93863d46ec83358819f396e78320a7ddfb5826f5e2c6513f8ba0a7671fc5e9361b7f39e5
║  6d2b8a9ab61214ea018d70195d7a631dbfe86a125ae740d8ec84507d2964a1b0d62b2c738b39a8bc1f697d94d9e0df00c164cca92a2ffbcd8d7e037c5645e11e
║  a27a39c3ac486bdcdb29dca177d5957cc2d85c9cb3bf10951b063a5796b26c1f090d1e18425c621d33482b7304a8771c8c7ee3f91ba8f7637158c4c26edb8dbc
║  d99c2c71ff2e0caf849f1b89fae278dba10e7bdb48a0179f6b33b9dc9619368917356fb90f2b63785487c368ed03cce5775d9be38623e2b7b81b01ebfcb15207
║  c18d5bda3977d86701d184a443b9a6193c674a4f2d9a46ef0d79039bd94080f886db3e89a03432439be198ed9464e452aa312c124c5308f63e2e642297ddd91c
║  f19842c3c5336f14a084ec29f5e6490e97354d5eea9f5304f6376c9d6942523eaf7e40889e045e2a0b3beba6dfa4fa104ba9539f64ffe3eaf3de8cd8f149a909
║  e59b2317aa81265518b34619dc6cf856216d1a819339df0424bd0a4e46e8dbfdb28dc41c6d53bde7bf9a15ed7b809c5f5e5ac97439fcb8e379f0101c3868c279
║  265504d2903c568fc20ebb04e5fafe645f3e9684e33afffc5ed7c637acb635f38788cf7a61bc0cbad372f80eb239329a6b1cd342b57d346c6245e06cbf8db3cf
║  0cb4e3d2a98f1533faa9ccb2443b7f5b7181d843bc814b1b5bac4812a932df64cc0c5fd503b72662cf8ea311f698fc2dacd626301635233a0ce0363465ce434c
║  b75cd6d16ee338ce8bce3cda4d82e6c182a00ce85ad67762ea05aa3b1c30c85039b5a3a8915b95db65a3d100b661fe001c231f6a34f3bcd47b0ef592bc4cb050
║  278bab6caabba3887e009056973fcb7ab62540be0ca2304b7d9b5d0dd1c5f62dde24815cf78f9fc00346009149e0eb38c727bb14acb7a614502f8e49b301d492
║  6904ead104c398f423d712a6e6dbc70774154715e5b0001c857d543e6f683e3773028425964979d6ba110fe7f247097890367bf79b2bac98f423b2ec4e9c5b9b
║  a60eecacd4c9352dcd8e10c370615888958ab34339ce2f2ff58340b8774fd3736ae677e740d846ac366afd5d6410b7b7cccd98d5bb1a1e64c2bc9616a05bf910
║  8ea3a9145e6216e11510eb70e12323bed0200f3b5b6eb84f48512de0d9f2a62a2ee270fe3431504639a8160725ab7c567ad85dd822aa5118090c1e4d21643a26
║  9c6415fdc61b3570cab289fec42143aca7bfc6e754db971573de097e49a3ae609a6db7d75fa95fd9b9c7b18f454f88432fb4f6a287361c50a2840ebda7583772
║  439af1d8823ef492a5e21a0822efc640cbe2560d4614d5d76ba0ef7d4c3cf594fb8efd2046604dd929c7474a32fbb9e3e5edabf13103e36ab08fc1163e3fabaf
║  b5968dbc8586a8c4cd2f24613d479cbcd75ee11eae2dd1e795bcb6019b593b6dc22f47ca55c52b845b1abde5d55a07338d3b4bf835c36445cef40e95ce5f3652
║  d97dd8f84ed9e00af5f4e2feb0f5d48c920ed6ce9202cc23bb937e7732255848e736877d82f24e55ed1d47f7b585d5c6f3dc786e23872c13e5193d7cfde07e33
║  dd68eccdb0de4bd91e80939731b11929fafcf3f555f8249a498fb8a7b5954f17043d9e6f383535a7cd39587acbe1ee78cf6e7eb800ecf2c276cc4d47a03a264a
║  6d7ff2a56904a6da219c624cbebe10876373049887fe90486d6d8e4a3581c77b7c1ff16a50140988c48c3e28a55bf8a0eff17ebce4f3d985be265d48a40dd55f
║  ea54c719fdebcd2abc9cf68c51447fa3d77d9a37e5bb0b68300e65f763259059fca8ab397b4754ef80e25a8dac909b78aa577000789b18ac4b6ec6aeee349bdb
║  26c2ec64c17d41ebb5641ba262be25659f58d1fbb179e0b76f64ad00e32ad902906f08eb84eb0919ff5ba3131e592d35b8898c28bf8acab10cbef5c53f1ea596
║  914790d3451abf1f558b2366ae0b26286796aabe9128fbb04350d7ad26de1378538f0952f9d385fc2de1f0b62c55db500b78235a84a61409347807ea31a72a43
║  bdcebc96bc16e30ba215e3718372ca48adc9518d8bf7edb24aa0f82c4936a5958e0d98782f02454fa5771b59aea82bc5d0bced019385154e3ec0f0f2cd5143af
║  838df68292638e9005329aaf90a7a61af839eec8ea82e45e55c62eceff0f07353982361592b2320d193e93cb5a7dd2b65fd25881ae6a467affa7bfad678c63c5
║  fa8e3318ae26b10174b8aef8df536a9ac69ab45a0c82d6517b008ef09d5889f615e94a831f2555a9adf85fc3b93e7872e15e8dfad27a51e1c0474d2520c57697
║  cac04a4d9be546bbd3e24a90d1f78e61ff0fa9baa8c43778d19aa9be656a1a52c130780ada99f21d17df6032b462681f70481a16f3308bdf10c7c212f327d0d0
║  df4218aa1d1f777e7291fe476fef5f22cebdf3350c6d98deb2f52b94e444c835b03cc8c3d0b2427452ab6c51f05118cd72eca45e52ea7804679b19aa8dbfe9f5
║  6a55f64e3af3565a8870ce88d145c5f899a21c8f4d4ce712a4e2d88e02f70a3c177d4e77e757f08ddbd45042c5fdfec8e19c49a0a2c0463c933633121e40687e
║  3b46a044307126d3676b13945d7ceec5ec87961443daaf96f8371b3433aba22575abdc827950461bbc297769c4e2147490a4e4ac726709d2dd8069156c54fdc3
║  05fae9194bf6b76eaf3ec29125cabaa3c27f62c7b37106d870e6c2eb0afd2c97de0f44579793890be822318a8bc6f1aba8dfd592fc8c6a8ae5fa7599187fc87a
║  13d7e24da4a57adb34acacf0ae9d01fcd5be3816eebd899d38374c7c429ea5c682b8267ec68e3fe6592cfd551f210cd176b4808046bebdef3ace56d2afd18aec
║  e8df6b1cecac503ff2aec7add52fe15b3582e2e8ef000022fa9afc0ce8225868836be193811416de8b259f0343b934cb649af9d5e01b4bb57871bd7854d88ad8
║  2abf41987e640d41d010a3c3639770218c33f06d75fbfa6ffb86edd484347622fad7c50a44cf45eb72947d47d8baec10e3a24ebb182bf9c0e950a4289db76c7d
║  a95e5f8a06429c5860664b94d6e52b962a5552dcd064a00c45d9d226d4cddef74258e02a008300eba66a31f078628080934d06b674104474e5b7a834c9364f85
║  ab54729ddb4749cebee07f1e0e6a082bdcb92875f3c08f210adf2156eb2a9881926e944bb43939286d91eaeb11707980cffb01a279987c8b2c6caef20aad6683
║  6b68234e5e759674652ed2934f897f98dc9bc7671c1f53fd512d6ba1b8816d9be2c63d2275ddbbbf630b5a6c8792fecefe0674a7cfde2118b9836428940b46c1
║  182731cafd3656334c54fb3ff0479f4320aad0b289c3cd34d9719dc307fa406a8dfa663f2f4c781119e19b2391101fac032bedb35ebab6b835fc19beb1309311
║  999a00f00a3660cb3f94ebe2a1cf4588209e4020d1f7c3116cd1e825389912f68be56d190b1099eb690175065fb0ee6dd9ec81c2fc68fb5399281bf96207fadd
║  d258f2cb29638d5c07c8fb9de100b582bde3acc5d445844a85c57c65a0412e9d32992ca0febba2fb20604b225800c40653efd57167b33c1b3d1af6ea479dd5d7
║  c81afeba1abb57e0cf7ead81fdbe5e8a952a6d9e3c0b7e9eac036af3acb435deea8cb316129b9ea4841078183793e3b66b035203ad3213e35f0a89fc00b2e27f
║  4bedf0d4326e87a1b12b903165205291176a88e3b5d998460c51d2755ba9f9512d46f4d0e9504ed1849585906946a5520cd2711a56a3f14adcb73b91149ec497
║  e7ec8f08aeb623c4f63aa4c91658f77a83c42827568e0a70d14baf0d66e56cfcf337f857b4b8223321c22a25e97bfd053216f302536e801d75e99ecdba013fa8
║  a73dcd97ebaf1e9593ad53241363d8dd4c8afb045fa5d56b06864c17f9e1edc9d14fb24a04dc587fcddbcd63cf1a414827a79269eddf129bc4dae20eaf39a761
║  02c867c8260c41cb2d853e1da5caa05b92a6f5aeb45465cae2cd8e79283d29d12c81412a06353b19143c32e92f64eb7b8ac4a1b23190774d86c6a53d2f84d93d
║  48972d1d1051a4e4d69db871aac1d606a43ede95bedebd38ec0b18dd088005db9539759f3bbe49ff51fbb19dab0c40263aa1184332e224ce7ee58416567e0e0d
║  a9059e7ab9976be95cb98c25248775cb510d1534230b4f7f5febab2b73f2b028223eae73ee345360d75752ae4ef87a97e1eae26b07f014a0327cc6ce193573c0
║  20538a3c629da56f424e32eefa8894f35a0ca48223182666594ef88f8d51808c67747356cc666c9b23d40d153e0bc4455accd75ec843aa936e20282e92b75dbe
║  dd496d6195411cfe42cfd502b23f85a58efb77b88bcdb524cca7b9ddd30496ddaaaf4ffa5e3354170ef6e750ca38da977fda301fdea5f9d8be0cd0727b911829
║  74f5442d5259db488c7cb6721ef7cced8e78eb19a744d1f128eb68e412221c12f2f1aa08cb6c43ace7f79d1b5c84e4fd5c532ff2993c7b544906de532b6f9460
║  56780d44b4ebee3c7f85cb07454b4f717c8892f119298ca7effa083c8f909fcdeef925c2ec17486682c100000000000000000000000000000000000000000000
║  000000000000000000000002070b141a22252a
╚═══ 1 ═══╝
*)
