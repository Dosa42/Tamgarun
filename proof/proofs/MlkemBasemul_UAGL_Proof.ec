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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b78f2aa66ab1325b502297fd5c924c001c4b9c73728ba3d6d7fd5947c85e1a08be96be84c3ea7b684fa158de114b0add2688b114da7a9f92a2562ecbda3edd03
║
║  976f74d07616b92ba04df5d446c0103eb0cadb338b5c5b3643fcef3670c5f00b2496c8c28c63d186e778165d429beed874c75df58c37c468e464b6125489dc01
║  a10c409a919e675ef02a2390a299f19a1a40c1d1999a489ef94ca0b36ea49bb963d1a8c490d2f08a51e3d14b3d58473177c4084820269ba17a5fc8d20dafa505
║  9542a82230a9f12f3c58394f5fb4de3110f36c46fdd1963092d0623c3e2d68306c3406b86b8a8158e839658e9451551c6b2d113d16622a393848c9e7d7061ec0
║  5ec1cfdc52e85016c3e4d8bee96e2f9f998cb8f1dae31b1f5abef2a5926f1466439e6b213533dcfb2126cea57bf25307f863aafd08a680aaede1cdd7436575ad
║  5abb80376ad3d314178627234e918ea7a183bdb5ab19355b2d795b8e238d05b60f7aa94f47343c897265823d97d142817bbee209de54ab2b0096fc62f3808056
║  7efc98286eb1cc3fac35cedc185028fe0ce2c9bb28a687758a918722e5ff6d8cd05c06380ae9f29555f6f00da816c6e246c5b15c3edf3d3990593ae858de64fc
║  8846e0abbf4cfcdcdc0534f64456da7fc17d877beb0f35b8a523699f6261899b0a6ef45c996a7c7923e6313e3294bc71813406604fbf393287b9a4c65899896a
║  e96583888c0fc94c044216b52fbfdb23ba10b1eb475efc036627150a608a92d8487b9b7eb3e65e8d979a9965daa800211e29d54872ce5cf873ab969d52be9620
║  9922a308a1461834873e918eed4e3a6dfb86a932b505beb50eec5452aba962947c6501ac88e4c0aca9c1a933986f68f3e3d463ba6b6c44860a216cfa000e522b
║  4627d4150a942a9c0d4dbd3585cd97add5ec86390442ff71cb70690347cc7f5ed014a3a987198b93d4e664f583feb5e4bc500618277a859611f164b9406a58fa
║  1a99f496fe98a28c3138e0ec877d829b6842032fabfc115b27d65ffb4efde9d30413aa94a4738fbef3ade2f18c604318a39b0e094ab6151f2ab67ca1767fc88f
║  9712571b8d9f6f146baf7d215c80cd1204dbb94dac5ecbf05a1c082f87e082c7c0462bfdbc0593f865239707dcd201847e18d94cc9c42f5a396c297a97aa7c39
║  e7cee02aeec0e4ad41eb44ad7cbea208e052d68c51ec99755686b87b780c0b1a8bd4154f7e38db07b789b2c1c9d34c17a9648b6620d2969074b1c7cda4eadb22
║  d0a5b244df13940b7f959c1593e70036ce1753bb2547a2803d47f391927db8305879b8a373cdd7e2a445b14d06206de94c8ef3026f4f0a5f3457e65bdd4d42ef
║  81cda38fb633bf6b803519be9ed6437f0d24d55a83d485bf197fdb7e0142f84b52d2dd289ef8b33c5262e2b99c096625a1c70f516f2fdc4707114edccfd6a991
║  78501a201feda2beb9ac0addc1dddd32d44b24668d7c6c38319769a452e6b178597b11009443161adbc4236664264c61155513fd42d57a9d3a9ab30b0e9d62f3
║  f6207de94791eaf685321f913234e30f79cf420bd34eeb7c6489e909f12d006c1572486abdffe9cf8646cc6d4c2ea3967cd9ca06e06be169443b23f282491f45
║  15d1109c8773ae00c4841e560031d81cddbfeee6374d539f90cc9d7d0c4a7717264f1d9bc44e90b3073519268e27baab0d2f6cb5a704284cc97d44bd27749718
║  794bbb2a98185f49c7ccd2f04ae412767f9a5d918d8118bf253f4c0ec29773e11f8405305d01f529d66fc37a7161732bcefacdf8f1365070f342bff8b098afbc
║  6b9ce8dd31e1e218715e8567ae3b09dc16fff6f7f120bd1bc9514cc83fb7e74959eee56078b2aa1914385104ccd0613863d936a361d57a4a4afa7e3b840c921b
║  8c501c2b0ef3217ecdda9732cd7bbfd61de64a9b84c6f5c5ef413fc3cba764685296e3f297eb91fdf90603cc01ed64c0b43d75b6eb60e328165822f4fe78faa3
║  af9e64b8495ba25b2f26fd6f2a3531cf9b21d98bb6f705acfdceba7dfefb382d2c02940558a2a46f46af9c222eef9bd3a46c084b14dfdcf927d0241c02ef7a4c
║  1e5294c3970a1e9e4a0027d01dee30bcb0df8b919f39dde7f290cc7ff10d10f7bf5dbaad44423903a082c56e4c72db24ba870397489a710ebc4f834a4a22bf1e
║  ed8a11ccf6d14dd09d4f09aedb065d84382dc21e8341d17f7b464aed01d6f23d55ea2b059b999172af11c4e8e88a5ea4e535d48c2cc6ea7f16768c9c0e507749
║  d98be9a60b2b705b2fd5b31087ced36ca6610c22827862c09c9b99dc3310860f3a17985604d4b3f2c75e33295f766f997e0e175c5eab9dc31031b4252b6799be
║  3fa7853280ed3d67da2ef55ce27849b3575a898df06cb516e26c64a8e2a3e97d62b33b985f540d219300d209fe754f39c83b2355d98feeb1ea8c699cc61d4b0d
║  0846725b27cf80f649f430e8fbfd83187aabaf7f21541294684beac13def671d77bb90ecb693132f6c584d2094495d78861080ce31c0fc9ee2be425f790fcf4e
║  1a7cccd61cfd94d48da58f6cb8d8e0dbad60b0191efb5b4aaf134892f7c54d72d75312785cbed393018e86f49e04f74594a0d24b20dcd4b61d7b680444052748
║  180f8417a084d4c019ec6783e01666b5a7b71f937984c853ca36f9011df4be3a65212dea7137141a3117c88cd435ae15ab7a87e8dd679690a7083aa1f6bcb6ea
║  9eb03591b13706f096fa187ae1a0f4f4dae2382a09ff333310417e531db31abd4b5f98f390022becb1ecdf1dab2052d3fba21029b99329787189b3a176da048e
║  2435335b00fd619554aaad01a9db5c9df60164be473972c602939fbec0acc32cbf5f229b5efdd318eeb7cfa9d427f9fd40bb5613679815fcc36af6038fd855bc
║  34142931e3f94ad745072876b708bebf4b8128d77e0510841009e912266c9ab9d648057b3025463e75361ff3e2646c76f75e2c9e63a55be6f1025af8455e04f1
║  ba37d2f16f8c45ab08a377d6b180c6e4065413857f31f62d65066db216eaf290056df166a9c80de2e59de3063f902c21816ab76c223b334748152eb72429a85c
║  5050cd0a775c9025e3e84e1c9c8d122579989ec9bea8a616e076ea6e49f6139087acc27072e3cd5dd66724c19e7db8e10e5f95e1c05961df56ec9291c15e86e0
║  f7b04e25d15e6f43cea6310723462e0381d5f1eca781b2ded2fed77bf293a9763d3f192f4ea7e5d4bb1b6eaa459bb774dfd221efe0f185709a5daff27ca442b0
║  e8194f51dfffd50ea9863f40137f95fb033d11d31865f2246b5386124f2d25de214de1f04b06fc9a86719b3c86e75e347a58ff6510dcb751e954dfea5024cf07
║  62fcf0fb4b930d34c4209e2f93fff3db861a78d6f4e5deec3fa810283b363b5d0ebd31713fdc0fd97572a856713bfa71793ca6a0232e4ae3929c6d06520f4dfa
║  24d7a9c41bd59adaecd47c6eede1383ed889149367986c06505fff3b5a32b7417326af4d25f7f3cb88754d99e163713a2a94279822d4f8848a8e9a310003cd9f
║  f6805ae4076cee76b358a38227324b800a8ee9512598d581ad953ecdb3aba535e2352b10c0ef98b09092ab1b4833fd5181613dada992cec599c928928b299418
║  2de457c13e5119ac6d1ccdb5b206f6b4aa1f8ec57af2250e4e47aa90eab8e22518a6345bf4b3952bc2d42e26f5cb054c1aa69cb5f1f79371e792bd7ba9cb0cac
║  e8fa4db3008647cf47d350455c1fcab85154640e0a4f534b19f50ffab68ca89be531cf23dbc7da237cec93b3c9f9decd1dd85622a5de04b55c2229839f388e0a
║  2e32d319c5cefb51bca1ac429f5a52ab6ee7cc4fc23858de8cbf8416dbaf678187b14add9fcd401ed3a17cede07586f3ddc091c7b7fee4a6183499086840f67d
║  08aa28388b94a8bd8cbfaca15b2e90dc9d7039080be31ed96e7f17fed1f8a3ce7637a2f33a66073259dba4c0974bca2b1435eadc1046f65efcaee1b59e23e0f3
║  539cf30c1e6a96ebb7a058cec45aa8da39901cd6769d801942382bf1262d1a020255b565e86a5927f34712997d8db5e2e53ddc9376df15479fec81c9877e257b
║  8390e34fe52bafb6c0a8460921b48c1ca995ae571abcd2f519e686508940f3992aa79419e44d2c852b0b95175bc8d7bd1f40c650ce3ae56a66bbc4e9fec69344
║  55d2abb93d7720aa5ecf555dfe66b4dc93f9c6d10c1c028dbfa2a17432350b8b9ef425f657ab9998e31ce8ad236bea7694c66d8d1d80ff92cd52cf2876c2f826
║  a36d19e299b7de947af0d140ad05f38dd15722d976d856819491cc54f13ee6a0ab66b307b30ec84a917d50ccfe76be83659593dedc1c37325eef6a56eb4c9ee3
║  5243aacda76421fead03baa326d14d9e0d2ca6bfd2de3d9452eb8461f522783e7ca9e9ae00593fc20d0fd3d00ec05fa791b614f70091646e1df385719a0d2333
║  70c2122ad60a64ff5649bd6839b9e106370293c60193b7f076b2ad45312877002fb27af18915cd39fb5e7f1a64d4ff2fab6821e4f73249a334a1a159d1829fc8
║  756d63abe85b81d3bd68b88d0590ea38344a23264dd0d59e39dec526cae40771e24d2e77c9381bf0ae7030bd8289ff415d99c854feff14419997b499af0c458a
║  f11ad69691155bf9128a6004b1fff62b4d13e07b4cdf3748e5fdb17a41b33984d702db70078acf68037a6b8bda13b71c8fce58c9c6c3a9172670842ac55d3fbe
║  5ebda47694a59eb4a6d812e2f30646eded0edee3a5f0a1045e5d2f510b76213ec21ecdbf22685db34d9691254b971dfb9c67733b3887fb40539b15b784eb5fd4
║  a7f6053d2912a05341322d351edc320bb1a3f9c19e9911ffc0a875a1869f58a1aee90c8bd01905cff770e4928c740cff5e2e5e1e455e1abb5711ff102be30c0e
║  082a3de3d00f2d3aa439872f905868d2f6c22351f8b5ea2f374395af401e30111d3f36a394b624c63ea64c38b93a38ad72f40ea4b4389550fdd8da46444d6ce7
║  f8f21f66925be65af0edf34d15a08c4a82a05c41fece7dcc4640a1f3036f4c8c04b18db5ba19e3018fa9218c158ce93c341874d39703fe350490d36e572dd9a6
║  eb5a115730ad46751bed9ad53d14611812666bf27440b78250eddfc6cfe3dcb50c6c748bd050a4bcc4354d6d8a93af5247c0f1e393fb4e1f14a95dc5d60f3f20
║  dcd71f265d94b5119a63ede43cf5a4dd47b4fca498fee1841ddeb5140b30eed71968956bd143f36b2eca78fddb0829e0507e57f018d3231e05b887ede56c7928
║  e0531755963754bf439606679906fff4afad62d10aac717dbb0bf21fb3d02c6d95d5698621f309ee734fe701af099440278e30ac10521738cf8e097c386e8b4b
║  a4ad5b73b694d3a26df2fa3d8cd9d03cc851aca0a4e60379314141d9a91d62afec672a754e4bcbf00d26334c862a1284499b16dc94f47337bc95206f5e8e8865
║  a6fde75d72aca9050dc1cd8b671bf3e3ebe6abee729905571aaf9edeeb449a7d1ae9e73f57f031af82e99093f4435028f065fb04297336f2457df6eae67119d8
║  d643c8a7a4e114f3e10ac176a7b36ff4b476c7df0208e2109885a130e1ed29eb7bdbf354d55d4d1d6d8f98e965bcd2131038ef5444c03236dd7f68b0e0d52aa8
║  6733cf7fc2cd284827792abdc18cf785d6e0edbc96280e2ee8345d7e31b25a5f1fac0ba71eb997aaa0b461e2b23c0204bd17e6a67534501c78f853aa9e72e4be
║  cb3100faee3c4165ee8526a58a5890dc70add1efa1a9aff50c2c37eb1cc59a0b24d2d90ad901d90bef822377daad5751ed8b3bba041dd33fd49485333f6f6444
║  c8ff5354852e431f22500934ba53b9dcee8e08d3640ff059617ce602c7247fd6f9af8d2a4727de67adbf829b377ea50eb013e5e6f3e3898c310ed027048e8b02
║  52828d7b924bb7258ed0c7b9c60921c251188389427e0ba9b9eb09fe24cb728f4e8b51132b40bcb5deb4d878335720b6b24eb47b070c246c1f230b611301e663
║  b0245577b6c22c467deda14bd34d60cb91040a7a153dcfaf31cda78d209ecb424828313f2a63212875a074690d66c696e2bebfbb7aa6b6d88c15ab7bd994761b
║  3ca149f26360968f82c82b5dfead34d7f799bfae8981acf89fbda15bc2e461c11b43811181c34c927e954f1e6c7fd159334d6127ca83e7cb3f5cae32f85387dc
║  890d28404432df9198fe39b24fff5f14cf851538baee304b1b3613bd3949958f59b2c10bbf7544058c2fbc7fa3b36ece155669291eb9db4afdc4ef6fda6ac2da
║  bc2eff4330a5550cfe9d9e7a7bbdea6ace49187b953bc4bfd761360af741dafa32935e5776cde5f314c22e17fc4648c996ca58d4baf80d59e4408a82babed5e6
║  a82e8ad845a1dc372d02bfe9a8f132a07ff80eb447331ea394dd50625ddcb47b8af794a3f4af741d9d8a8e14c170a1d8097bd711d56fd5b01eefdcf52bf21534
║  7b5890930f61539bcf9550652437e7d373ebd9f0f87c90b6cb4e3a7fbb70de34bb8a48b6db2314482f0914f39aadbc684332c7b2acf3c6fac5d6dc3bbde0f672
║  0411597f93aae532485d5f637a7b809e0d1116284172ae0b355a80a5b0d9f5fb1549515f677da2bdc2c8ee0a1a7fc2a5c6d9031c2a344b535b7989a2bccce6fe
║  0000000000000000000000071017202b2f3240
╚═══ 1 ═══╝
*)
