(* poly_zero, _copy, _add, _sub, _shiftl, _reduce, _caddq, _pointwise_montgomery,
   _ntt, _invntt_tomont of ML-DSA-87 and ML-DSA-65.

   poly_*_h       the 256 INT32 coefficients written, for every input
   *_lift         the same over Z_q (Spec/Rq.ec), with the ranges that exclude overflow
   mul_ring_ph    poly_ntt a; poly_ntt b; poly_pointwise_montgomery c a b;
                  poly_invntt_tomont c:  c = a &* b in Z_q[X]/(X^256 + 1), |c[i]| <= 4211197
   The destination may be one of the sources (sepN). *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* A loop that writes F j to coefficient j of the polynomial at r             *)

op [opaque] linv (r : int) (F : int -> W32.t) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r 1024
  /\ (forall j, 0 <= j < n => cf m r j = F j)
  /\ (forall j, n <= j < 256 => cf m r j = cf m0 r j).

lemma linv0 r F m0 : linv r F m0 m0 0.
proof. by rewrite /linv /frameN /#. qed.

lemma linv_rd r a F m0 m n :
  linv r F m0 m n => sepN r a 1024 => 0 <= n < 256 => loadW32 m (a + 4 * n) = cf m0 a n.
proof.
rewrite /linv => [#] hf _ h3 [->> | hd] hn; first by have := h3 n _; smt().
rewrite -/(cf m a n) /cf; apply W4u8.wordP => i hi.
by rewrite !loadW32_bits8 // /loadW8 hf //; smt().
qed.

lemma linvS r F m0 m n :
  linv r F m0 m n => 0 <= n < 256 => linv r F m0 (storeW32 m (r + 4 * n) (F n)) (n + 1).
proof.
rewrite /linv => [#] hf h1 h2 hn; do! split => //.
+ by move=> x hx; rewrite get_storeW32E hf //; smt().
+ move=> j hj; rewrite (cf_store _ r r 1 n j) 1..3:/# /=.
  by case: (j = n) => [->> // | hne]; apply h1; smt().
move=> j hj; rewrite (cf_store _ r r 1 n j) 1..3:/# /=.
by rewrite ifF 1:/# h2 /#.
qed.

lemma linv_end r F m0 m n :
  linv r F m0 m n => 256 <= n =>
  coefs_at m r = Array256.init F /\ frame32 m0 m r.
proof.
rewrite /linv => [#] hf h1 _ hn; split; last by move=> x hx; apply hf.
apply Array256.tP => j hj; rewrite /coefs_at !Array256.initiE //= -/(cf m r j).
by apply h1; smt().
qed.

lemma cf_coefs m p j : 0 <= j < 256 => cf m p j = (coefs_at m p).[j].
proof. by move=> hj; rewrite /coefs_at Array256.initiE. qed.

(* loop counter i: INT32, read with LDRSW                                    *)
lemma cnt (i : W64.t) :
  0 <= to_uint i <= 256 =>
     u_ldrsw i = i
  /\ (u_lt i (W64.of_int 256) <=> to_uint i < 256)
  /\ to_uint (u_add i W64.one) = to_uint i + 1
  /\ forall p, to_uint p + 1024 <= 18446744073709551616 => to_uint i < 256 =>
       u_addr32 p i = to_uint p + 4 * to_uint i.
proof.
move=> hi; rewrite ldrsw_u 1:/# ltc // 1:/# uaddc // 1:/# /= => p hp h.
by apply addr32 => //; smt().
qed.

op okp (p : W64.t) = to_uint p + 1024 <= 18446744073709551616.

(* ------------------------------------------------------------------------- *)
(* The coefficients written                                                   *)

hoare poly_zero_h (_p : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_zero :
    v_p = _p /\ okp _p /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _p) = Array256.create W32.zero /\
        frame32 _m Glob.mem (to_uint _p) /\ UGhost.safe.
proof.
proc.
while (v_p = _p /\ okp _p /\ 0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _p) (fun _ => W32.zero) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hp hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs ra // trunc_of.
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr hp hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // createiE.
qed.

hoare poly_copy_h (_c _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_copy :
    v_c = _c /\ v_a = _a /\ okp _c /\ okp _a /\ sepN (to_uint _c) (to_uint _a) 1024 /\
    Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c) = coefs_at _m (to_uint _a) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe.
proof.
proc.
while (v_c = _c /\ v_a = _a /\ okp _c /\ okp _a /\ sepN (to_uint _c) (to_uint _a) 1024 /\
       0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _c) (cf _m (to_uint _a)) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hc ha hsep hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs !ra //.
  rewrite (linv_rd _ _ _ _ _ _ hinv hsep) 1:/# /u_sext32 trunc_of sintK32.
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr hc ha hsep hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // cf_coefs.
qed.

hoare poly_add_h (_c _a _b : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_add :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
    Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c)
          = Array256.map2 W32.(+) (coefs_at _m (to_uint _a)) (coefs_at _m (to_uint _b)) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe.
proof.
proc.
while (v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
       sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
       0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _c) (fun j => cf _m (to_uint _a) j + cf _m (to_uint _b) j)
            _m Glob.mem (to_uint v_i)).
- auto => /> &hr hc ha hb hsa hsb hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs !ra //.
  rewrite (linv_rd _ _ _ _ _ _ hinv hsa) 1:/# (linv_rd _ _ _ _ _ _ hinv hsb) 1:/# trunc_add2.
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr hc ha hb hsa hsb hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // map2iE //= !cf_coefs.
qed.

hoare poly_sub_h (_c _a _b : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_sub :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
    Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c)
          = Array256.map2 (fun (x y : W32.t) => x - y)
              (coefs_at _m (to_uint _a)) (coefs_at _m (to_uint _b)) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe.
proof.
proc.
while (v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
       sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
       0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _c) (fun j => cf _m (to_uint _a) j - cf _m (to_uint _b) j)
            _m Glob.mem (to_uint v_i)).
- auto => /> &hr hc ha hb hsa hsb hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs !ra //.
  rewrite (linv_rd _ _ _ _ _ _ hinv hsa) 1:/# (linv_rd _ _ _ _ _ _ hinv hsb) 1:/# trunc_sub2.
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr hc ha hb hsa hsb hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // map2iE //= !cf_coefs.
qed.

op shl13 (w : W32.t) : W32.t = W32.of_int (W32.to_sint w * 8192).

hoare poly_shiftl_h (_a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_shiftl :
    v_a = _a /\ okp _a /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _a) = Array256.map shl13 (coefs_at _m (to_uint _a)) /\
        frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ okp _a /\ 0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _a) (fun j => shl13 (cf _m (to_uint _a) j)) _m Glob.mem (to_uint v_i)).
- auto => /> &hr ha hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs !ra //.
  rewrite (linv_rd _ (to_uint _a) _ _ _ _ hinv) 1,2:/# /u_sext32 shl_of //= trunc_of.
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr ha hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // mapiE //= cf_coefs.
qed.

op red_coef (w : W32.t) : W32.t = W32.of_int (red32 (W32.to_sint w)).

hoare poly_reduce_h (_a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_reduce :
    v_a = _a /\ okp _a /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _a) = Array256.map red_coef (coefs_at _m (to_uint _a)) /\
        frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ okp _a /\ 0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _a) (fun j => red_coef (cf _m (to_uint _a) j)) _m Glob.mem (to_uint v_i)).
- wp; ecall (reduce32_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a (u_ldrsw v_i))))).
  auto => /> &hr ha hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs !ra //.
  rewrite (linv_rd _ (to_uint _a) _ _ _ _ hinv) 1,2:/# trunc_of.
  have /= hw := W32.to_sint_cmp (cf _m (to_uint _a) (to_uint v_i{hr})).
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr ha hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // mapiE //= cf_coefs.
qed.

op cadd_coef (w : W32.t) : W32.t = W32.of_int (cadd (W32.to_sint w)).

hoare poly_caddq_h (_a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_caddq :
    v_a = _a /\ okp _a /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _a) = Array256.map cadd_coef (coefs_at _m (to_uint _a)) /\
        frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ okp _a /\ 0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _a) (fun j => cadd_coef (cf _m (to_uint _a) j)) _m Glob.mem (to_uint v_i)).
- wp; ecall (caddq_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a (u_ldrsw v_i))))).
  auto => /> &hr ha hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs !ra //.
  rewrite (linv_rd _ (to_uint _a) _ _ _ _ hinv) 1,2:/# trunc_of.
  have /= hw := W32.to_sint_cmp (cf _m (to_uint _a) (to_uint v_i{hr})).
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr ha hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // mapiE //= cf_coefs.
qed.

op pw_coef (x y : W32.t) : W32.t = W32.of_int (mont (W32.to_sint x * W32.to_sint y)).

hoare poly_pointwise_h (_c _a _b : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_pointwise_montgomery :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
    Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c)
          = Array256.map2 pw_coef (coefs_at _m (to_uint _a)) (coefs_at _m (to_uint _b)) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe.
proof.
proc.
while (v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
       sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
       0 <= to_uint v_i <= 256 /\ UGhost.safe /\
       linv (to_uint _c) (fun j => pw_coef (cf _m (to_uint _a) j) (cf _m (to_uint _b) j))
            _m Glob.mem (to_uint v_i)).
- wp; ecall (mont_h (u_smull (u_sext32 (loadW32 Glob.mem (u_addr32 v_a (u_ldrsw v_i))))
                            (u_sext32 (loadW32 Glob.mem (u_addr32 v_b (u_ldrsw v_i)))))).
  auto => /> &hr hc ha hb hsa hsb hi0 hi1 hs hinv hlt.
  have [rj [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rj rlt => hi; rewrite rs !ra //.
  rewrite (linv_rd _ _ _ _ _ _ hinv hsa) 1:/# (linv_rd _ _ _ _ _ _ hinv hsb) 1:/#.
  have [-> [-> hp]] := smull_sext (cf _m (to_uint _a) (to_uint v_i{hr}))
                                  (cf _m (to_uint _b) (to_uint v_i{hr})).
  rewrite trunc_of.
  by have := linvS _ _ _ _ _ hinv _; smt().
auto => /> &hr hc ha hb hsa hsb hs; split; first by apply linv0.
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rj [rlt _]] := cnt i _; 1: smt().
have [-> h] := linv_end _ _ _ _ _ hinv _; 1: smt().
by split => //; apply Array256.tP => j hj; rewrite initiE // map2iE //= !cf_coefs.
qed.

(* ------------------------------------------------------------------------- *)
(* The same results over Z_q                                                  *)

lemma add_lift (A B : wpoly) (a b : int) :
  cbnd A a => cbnd B b => a + b < 2147483648 =>
     lifts_wpoly (Array256.map2 W32.(+) A B) = lifts_wpoly A &+ lifts_wpoly B
  /\ cbnd (Array256.map2 W32.(+) A B) (a + b).
proof.
move=> hA hB hab.
have h: forall i, 0 <= i < 256 =>
  W32.to_sint (Array256.map2 W32.(+) A B).[i] = W32.to_sint A.[i] + W32.to_sint B.[i].
+ by move=> i hi; rewrite map2iE // W32.to_sintD_small //=; smt().
split; last by move=> i hi; rewrite h //; smt().
apply/Array256.ext_eq => i hi.
by rewrite poly_addE // !lifts_wpolyE // h // incoeffD.
qed.

lemma sub_lift (A B : wpoly) (a b : int) :
  cbnd A a => cbnd B b => a + b < 2147483648 =>
     lifts_wpoly (Array256.map2 (fun (x y : W32.t) => x - y) A B)
     = lifts_wpoly A &+ (&-) (lifts_wpoly B)
  /\ cbnd (Array256.map2 (fun (x y : W32.t) => x - y) A B) (a + b).
proof.
move=> hA hB hab.
have h: forall i, 0 <= i < 256 =>
  W32.to_sint (Array256.map2 (fun (x y : W32.t) => x - y) A B).[i]
  = W32.to_sint A.[i] - W32.to_sint B.[i].
+ by move=> i hi; rewrite map2iE //= W32.to_sintB_small //=; smt().
split; last by move=> i hi; rewrite h //; smt().
apply/Array256.ext_eq => i hi.
by rewrite poly_addE // poly_negE // !lifts_wpolyE // h // incoeffB.
qed.

lemma shl_lift (A : wpoly) (a : int) :
  cbnd A a => a <= 262143 =>
     lifts_wpoly (Array256.map shl13 A) = scale (incoeff 8192) (lifts_wpoly A)
  /\ cbnd (Array256.map shl13 A) (a * 8192).
proof.
move=> hA ha.
have h: forall i, 0 <= i < 256 =>
  W32.to_sint (Array256.map shl13 A).[i] = W32.to_sint A.[i] * 8192.
+ by move=> i hi; rewrite mapiE // /shl13 W32.to_sintK_small //=; smt().
split; last by move=> i hi; rewrite h //; smt().
apply/Array256.ext_eq => i hi.
by rewrite scaleE // !lifts_wpolyE // h // incoeffM ZModpRing.mulrC.
qed.

lemma red_lift (A : wpoly) :
     lifts_wpoly (Array256.map red_coef A) = lifts_wpoly A
  /\ cbnd (Array256.map red_coef A) 6283009.
proof.
have h: forall i, 0 <= i < 256 =>
     W32.to_sint (Array256.map red_coef A).[i] = red32 (W32.to_sint A.[i])
  /\ -6283009 <= red32 (W32.to_sint A.[i]) <= 6283008.
+ move=> i hi; have /= hw := W32.to_sint_cmp A.[i].
  have hb := red32_bnd (W32.to_sint A.[i]) _; 1: smt().
  by rewrite mapiE // /red_coef W32.to_sintK_small //=; smt().
split; last by move=> i hi; have [-> ?] := h i hi; smt().
apply/Array256.ext_eq => i hi.
by rewrite !lifts_wpolyE //; have [-> _] := h i hi; rewrite red32_coeff.
qed.

lemma cadd_lift (A : wpoly) :
  cbnd A q => (forall i, 0 <= i < 256 => W32.to_sint A.[i] < q) =>
  Array256.map cadd_coef A = unlift_poly (lifts_wpoly A).
proof.
move=> hA hA'; apply/Array256.ext_eq => i hi.
rewrite /unlift_poly mapiE // mapiE // lifts_wpolyE // /cadd_coef /=; congr.
rewrite incoeffK -cadd_cong pmod_small // /cadd; smt().
qed.

lemma pw_lift (A B : wpoly) (a b : int) :
  cbnd A a => cbnd B b => 0 <= a => 0 <= b => a * b < 2147483648 * q =>
     liftm_wpoly (Array256.map2 pw_coef A B) = basemul (lifts_wpoly A) (lifts_wpoly B)
  /\ cbnd (Array256.map2 pw_coef A B) (q - 1).
proof.
move=> hA hB ha hb hab.
have h: forall i, 0 <= i < 256 =>
     W32.to_sint (Array256.map2 pw_coef A B).[i] = mont (W32.to_sint A.[i] * W32.to_sint B.[i])
  /\ -q < mont (W32.to_sint A.[i] * W32.to_sint B.[i]) < q.
+ move=> i hi.
  have hp: `|W32.to_sint A.[i] * W32.to_sint B.[i]| <= a * b.
  + have h1 := hA i hi; have h2 := hB i hi.
    by rewrite normrM; apply ler_pmul => //; smt().
  have hm := mont_bnd (W32.to_sint A.[i] * W32.to_sint B.[i]) _; 1: smt().
  by rewrite map2iE // /pw_coef W32.to_sintK_small //=; smt().
split; last by move=> i hi; have [-> ?] := h i hi; smt().
apply/Array256.ext_eq => i hi.
rewrite /liftm_wpoly scaleE // basemulE // !lifts_wpolyE //; have [-> _] := h i hi.
rewrite mont_coeff ZModpRing.mulrC -ZModpRing.mulrA (ZModpRing.mulrC Rinv) RinvE.
by rewrite ZModpRing.mulr1 incoeffM.
qed.

(* ------------------------------------------------------------------------- *)
(* poly_ntt, poly_invntt_tomont: the array at offset 0 of the struct          *)

lemma lea0 (p : W64.t) : u_lea32 p W64.zero = p.
proof.
rewrite /u_lea32; have ->: W64.zero `<<<` 2 = W64.zero by apply W64.to_uint_eq; rewrite W64.to_uint_shl.
by ring.
qed.

hoare poly_ntt_h (P : wpoly) (_a : W64.t) (_m : global_mem_t) (B : int) :
  UMldsa87.f_poly_ntt :
    v_a = _a /\ okp _a /\ Glob.mem = _m /\ coefs_at _m (to_uint _a) = P /\
    0 <= B /\ B + qB < 2147483648 /\ cbnd P B /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = ntt (lifts_wpoly P) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) (B + qB) /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
proc; call (uagl_ntt_h P _a _m B); auto => />.
by rewrite lea0 /okp /=.
qed.

hoare poly_invntt_h (V : wpoly) (_a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_invntt_tomont :
    v_a = _a /\ okp _a /\ Glob.mem = _m /\ coefs_at _m (to_uint _a) = V /\
    cbnd V vB /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = invntt (liftm_wpoly V) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) invB /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
proc; call (uagl_invntt_h V _a _m); auto => />.
by rewrite lea0 /okp /=.
qed.

(* ------------------------------------------------------------------------- *)
(* Termination, for every input                                               *)

lemma slt_step (i : W64.t) :
  u_lt (u_ldrsw i) (W64.of_int 256) =>
     to_sint (u_ldrsw (u_add (u_ldrsw i) W64.one)) = to_sint (u_ldrsw i) + 1.
proof.
have [e h] := ldrsw_sint i; rewrite /u_lt (sint_small 256) // => hlt.
by rewrite {1}e /u_add W64.of_intD' ldrsw_small 1:/# sint_small /#.
qed.

lemma poly_zero_ll : islossless UMldsa87.f_poly_zero.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_copy_ll : islossless UMldsa87.f_poly_copy.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_add_ll : islossless UMldsa87.f_poly_add.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_sub_ll : islossless UMldsa87.f_poly_sub.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_shiftl_ll : islossless UMldsa87.f_poly_shiftl.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_reduce_ll : islossless UMldsa87.f_poly_reduce.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; wp; call reduce32_ll; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_caddq_ll : islossless UMldsa87.f_poly_caddq.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; wp; call caddq_ll; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_pointwise_ll : islossless UMldsa87.f_poly_pointwise_montgomery.
proof.
proc; while true (256 - to_sint (u_ldrsw v_i)); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; wp; call montgomery_reduce_ll; auto => /> &hr h; rewrite slt_step // /#.
qed.

lemma poly_ntt_ll : islossless UMldsa87.f_poly_ntt.
proof. by proc; call uagl_ntt_ll; auto. qed.

lemma poly_invntt_ll : islossless UMldsa87.f_poly_invntt_tomont.
proof. by proc; call uagl_invntt_ll; auto. qed.

(* ------------------------------------------------------------------------- *)
(* The product in Z_q[X]/(X^256 + 1)                                          *)

module Mul87 = {
  proc main (v_c v_a v_b : W64.t) : unit = {
    UMldsa87.f_poly_ntt(v_a);
    UMldsa87.f_poly_ntt(v_b);
    UMldsa87.f_poly_pointwise_montgomery(v_c, v_a, v_b);
    UMldsa87.f_poly_invntt_tomont(v_c);
  }
}.

lemma coefs_frame32 m0 m p x :
  frame32 m0 m p => disjN p 1024 x 1024 => coefs_at m x = coefs_at m0 x.
proof. by move=> hf hd; apply (coefs_frameN _ _ p 1024). qed.

hoare mul_ring_h (A B : wpoly) (_c _a _b : W64.t) (_m : global_mem_t) :
  Mul87.main :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    disjN (to_uint _a) 1024 (to_uint _b) 1024 /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
    Glob.mem = _m /\ UGhost.safe /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\ cbnd A q /\ cbnd B q
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _c)) = lifts_wpoly A &* lifts_wpoly B /\
    cbnd (coefs_at Glob.mem (to_uint _c)) invB /\ UGhost.safe.
proof.
proc.
seq 1 : (v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
         disjN (to_uint _a) 1024 (to_uint _b) 1024 /\
         sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\ UGhost.safe /\
         lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = ntt (lifts_wpoly A) /\
         cbnd (coefs_at Glob.mem (to_uint _a)) (q + qB) /\
         coefs_at Glob.mem (to_uint _b) = B /\ cbnd B q).
+ call (poly_ntt_h A _a _m q); auto => /> &hr hc ha hb hd hsa hsb hs hA hB _ mem safe h1 h2 hf hs'.
  by apply (coefs_frame32 _ _ _ _ hf).
seq 1 : (v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
         sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\ UGhost.safe /\
         lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = ntt (lifts_wpoly A) /\
         cbnd (coefs_at Glob.mem (to_uint _a)) (q + qB) /\
         lifts_wpoly (coefs_at Glob.mem (to_uint _b)) = ntt (lifts_wpoly B) /\
         cbnd (coefs_at Glob.mem (to_uint _b)) (q + qB)).
+ ecall (poly_ntt_h B _b Glob.mem q); auto => /> &hr hc ha hb hd hsa hsb hs h1 h2 hB _ mem safe h3 h4 hf hs'.
  by have -> := coefs_frame32 _ _ _ (to_uint _a) hf _; smt().
seq 1 : (v_c = _c /\ okp _c /\ UGhost.safe /\ cbnd (coefs_at Glob.mem (to_uint _c)) (q - 1) /\
         liftm_wpoly (coefs_at Glob.mem (to_uint _c)) = basemul (ntt (lifts_wpoly A)) (ntt (lifts_wpoly B))).
+ ecall (poly_pointwise_h _c _a _b Glob.mem); auto => /> &hr hc ha hb hsa hsb hs h1 h2 h3 h4 mem safe hC hf hs'.
  have := pw_lift (coefs_at Glob.mem{hr} (to_uint _a)) (coefs_at Glob.mem{hr} (to_uint _b))
            (q + qB) (q + qB) h2 h4 _ _ _; 1..3: by rewrite /qB.
  by rewrite hC h1 h3 => -[-> ->].
ecall (poly_invntt_h (coefs_at Glob.mem (to_uint _c)) _c Glob.mem).
auto => /> &hr hc hs h1 h2; split; first by move=> i hi; have := h1 i hi; smt().
by move=> _ mem safe -> h4 hf hs'; rewrite h2 conv.
qed.

lemma mul_ring_ll : islossless Mul87.main.
proof. by proc; call poly_invntt_ll; call poly_pointwise_ll; call poly_ntt_ll; call poly_ntt_ll; auto. qed.

phoare mul_ring_ph (A B : wpoly) (_c _a _b : W64.t) (_m : global_mem_t) :
  [ Mul87.main :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    disjN (to_uint _a) 1024 (to_uint _b) 1024 /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
    Glob.mem = _m /\ UGhost.safe /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\ cbnd A q /\ cbnd B q
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _c)) = lifts_wpoly A &* lifts_wpoly B /\
    cbnd (coefs_at Glob.mem (to_uint _c)) invB /\ UGhost.safe ] = 1%r.
proof. by conseq mul_ring_ll (mul_ring_h A B _c _a _b _m). qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the same code                                                   *)

equiv poly_zero_65 : UMldsa65.f_mldsa65_poly_zero ~ UMldsa87.f_poly_zero :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv poly_copy_65 : UMldsa65.f_mldsa65_poly_copy ~ UMldsa87.f_poly_copy :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv poly_add_65 : UMldsa65.f_mldsa65_poly_add ~ UMldsa87.f_poly_add :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv poly_sub_65 : UMldsa65.f_mldsa65_poly_sub ~ UMldsa87.f_poly_sub :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv poly_shiftl_65 : UMldsa65.f_mldsa65_poly_shiftl ~ UMldsa87.f_poly_shiftl :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv poly_reduce_65 : UMldsa65.f_mldsa65_poly_reduce ~ UMldsa87.f_poly_reduce :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
by proc; while (={v_a, v_i, UGhost.safe, Glob.mem}); auto; call reduce32_65; auto.
qed.

equiv poly_caddq_65 : UMldsa65.f_mldsa65_poly_caddq ~ UMldsa87.f_poly_caddq :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
by proc; while (={v_a, v_i, UGhost.safe, Glob.mem}); auto; call caddq_65; auto.
qed.

equiv poly_pointwise_65 :
  UMldsa65.f_mldsa65_poly_pointwise_montgomery ~ UMldsa87.f_poly_pointwise_montgomery :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
by proc; while (={v_c, v_a, v_b, v_i, UGhost.safe, Glob.mem}); auto; call montgomery_reduce_65; auto.
qed.

equiv poly_ntt_65 : UMldsa65.f_mldsa65_poly_ntt ~ UMldsa87.f_poly_ntt :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; call ntt_65; auto. qed.

equiv poly_invntt_65 : UMldsa65.f_mldsa65_poly_invntt_tomont ~ UMldsa87.f_poly_invntt_tomont :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; call invntt_65; auto. qed.

module Mul65 = {
  proc main (v_c v_a v_b : W64.t) : unit = {
    UMldsa65.f_mldsa65_poly_ntt(v_a);
    UMldsa65.f_mldsa65_poly_ntt(v_b);
    UMldsa65.f_mldsa65_poly_pointwise_montgomery(v_c, v_a, v_b);
    UMldsa65.f_mldsa65_poly_invntt_tomont(v_c);
  }
}.

equiv mul_65 : Mul65.main ~ Mul87.main :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
by proc; call poly_invntt_65; call poly_pointwise_65; call poly_ntt_65; call poly_ntt_65; auto.
qed.

phoare mul_ring_65_ph (A B : wpoly) (_c _a _b : W64.t) (_m : global_mem_t) :
  [ Mul65.main :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    disjN (to_uint _a) 1024 (to_uint _b) 1024 /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\
    Glob.mem = _m /\ UGhost.safe /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\ cbnd A q /\ cbnd B q
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _c)) = lifts_wpoly A &* lifts_wpoly B /\
    cbnd (coefs_at Glob.mem (to_uint _c)) invB /\ UGhost.safe ] = 1%r.
proof. by conseq mul_65 (mul_ring_ph A B _c _a _b _m) => /#. qed.
