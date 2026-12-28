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
