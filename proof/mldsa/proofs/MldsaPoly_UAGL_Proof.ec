(*
UAGL ─ MldsaPoly_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPoly_UAGL_Proof.ec ◇
║  kapsam ─ 28715 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  474fc9ef9053f103538da388031c2111d0bd65ca57f5396207c64e871f409339af8069158282121385e6e7cd42742e4a418bdc963626846bd993a569af030b07
║
║  bb90d7c8b1ac005bad9c212f8aaef239bf0a8acca2dc1369e2959c6c9d55693de50ca9e9a8301def75719083bac807493a497edfe052e7734ac014ea3fe8d5e1
║  21e951e359bb6579ff90da7009782ef82e8edb9bb24754468537355fd6272bb467ed1eed2a570bea781db78d46771dea717696d404e07d452d507622ae6a8cc7
║  2163ef2b0c46282dd4fed34978aee7862856bcc4f25ed0758cf7f3d7f40fcfa5d986369028c1a5c3820ee4b31bb08813b05414b8680b29d3b994f4f725862a69
║  d0a19ba5783b52f8064c202e969451b0fe17864595e369c773379f1293f1bdc92c6612650fa98f69479bbde7d28d0320d38c7865019a82ea93fc7457aca51d1c
║  801120f6eaef5b8c62a7c41ebe88a445ddef82a1628de810394242167fb281a8b08bcfba2d880633b943f0c6bb8bf60f1f6f9f27614ca5e46f3ba2ee28e9ce0a
║  8bfd866789e27fab6dbd8ed3b61b89affcb5b0d7b056598c1f262639dd35798af77b6bf38ad9e2b0ec0674cde0377f2173fadc79908e64d1ff66da75787d8a7d
║  4d367117c7c4d62f5937d47e4cd1ab0dc147f4c866447825dddad533da691ce99e550b42149827ab538d67cc2b75e46d88dec21343b5d8a38dde08b5ff0145c6
║  9b7d9a26ca3b33e1d02ff22dcebad3d7244f677e0c8680b45def63e74ee442679edda64bbabd15e0a02eec84ef18d63b009820c4b34f93a749780da40bdc1790
║  278e24ac3c03ab47c802d90c7ea097acbe3d57a42121146298978687ff396fab98853c6d5ab6bec5ef769d212a782b9c6bafc7f107661df8d55daadde5b2f1cd
║  5685bfc35b7c6679e6cdf27096916d6613b50dcbd0af1056b6a3977c847be87d91c355a875c3d135c42ceefd19171844c3e4d8563c637e68dd924f54649fb2fe
║  7ccc6667fdfd6884ea47c6310464f489f8ebfb15b5d68179b5edb47a17683a83e8088fb7b557c1213e90e624a475eb2336e58111292f0f5bd0e8485656bc6bb9
║  b948a4884463b484f7079acd6745e4efbd9dfa424ad055211e06419d019fc4a8e0b983230b5a8f44d12b1b0292dc1b50e5cadaa32a9d5998eb80819b7b65ae0d
║  a013c78f25f66c78d9393ae22a2e03dd4f96859313be648fd216c1be2097245c58dacbaf784e96a4b2ca888972036f6cd19dc97ced79dc8a30d0903990b464a0
║  4b21386d35f7e765f08555094f461ba73cce7bde3c15600a09e2526bcef4a685265c349b0e355683bd44ead47fb7ae625d47ee0acc25ef912a291f962d9b0fa8
║  ee41b03396754d56f304bfc7cbe54b73c1dd49522833ce525f3c0b0e632619eec76d9688266e66b25db7436baf7e9666fc0a32777e946dde975f21b7f83d3ee8
║  2c9b4e7b97b8f068fcd861d108430146ceaff70af1798f4714f27392a5fadcd85cc82b54656235730f3cc5060a2450f38ca9faa1783c090c65fd5d636099cf0f
║  e06fefe0edd3c8723c7dc0df48df824cb46c71604ebee12aa460efd0b7e035ed788fb6d47d6eab64191af3b8192e067ed9567ea4ec61783f2e35fcd75d141362
║  3a2cdcef304e5ffc661d57a5a515a251d6ba891e9b0549f75dfc06b94b25e2365652144f0b3f2b91c634e17cc4eddbee294d43e1160af3c21e8efccc6dc5d054
║  fa721bd60e9dd9233ba2cd9eca617dc980c8044e555c9bbae540c0be437b2b013447792963ac81ba983a0b08301d671614822a2d61c01e00baae8ecc0acbe4de
║  69d8a8973b1b0bcacfd6a95423a7de0a116a98087e5a5beaac46a221d3a7395a724d7157c0236c9f754fa6a92798385ab755e59ca605ec37205372637d065fc8
║  215f67b8c541ebeb0fc8283b4f616bc45b1ee3add0663c7d1c9f67fc0914c801d4eba1863e0b65d83763981af2ef4f5d62175fe7814c2095f16fb137c9b6e1c4
║  ca5d1bc66363380c508d6d09a0e3825be1d56908ad11b73db4a4508a069f786dd37a0471bdc7340ca55c59fc0afa75dbb4b9917907c293c1de5c2b8862019a53
║  5450770b84e8769d87c4127fea4f6bcafc56a15f07963a19564db025427e3168cd534c56958b096cc2ccaca2e422e2cf09aed0f4563133c78c64e034d257effd
║  cc3ed82e44638ca179cadf00b1057e1f250c56e42e5d35b41cf83a229db3441e32158e6df645f2c317d4b881da00619b7a5a2656fd79cabdaada7566929a1302
║  b759ae6b2d21d5c4e8cea04be53703c07507d1369b6d398f5ad5cf05c9fed2199092376603709aa579c4f9e607cef1a0d0020cc8bdd1a3af7fe7e65ed5e82bc2
║  086d6f76562010f860f09330c558bc08ffdecab49fee65b567f5e0771d19f44350445a6755bbb9d74930b1bc4b932054820f2b230d1652cd62b8162e283f4283
║  71817f3798db3e01ac7e387a868e5698630e1b68664b021ca0c58f14883dfb205071d6f29929250a531f182736c918e9f753a91f26f82294253af66bccd12d84
║  3f018145d991bdf9922d4dcb428d0fe0f8ea42ac8c46e24e5dd88acfc3758cbf11ce3c298bf88b2d0ed301be13bf51fccf1513985296784a6afe82e1aee19652
║  e6a316458c8b8e6a45b4651e610f93dea2ffb862a75ba49bacabc019c709aff276f69756266e222f69557c8bac5808e47c6ab9bc44ef8a1d1401cb3b18280209
║  13eb84060b1fda316bef26855e5767fe78d9bb02fcc4ec3a1c16bc4e6efa1193f5502e38b56a278bb6f8a929327077d6d32a234583d01be64c7597f9b266957d
║  27385ddf0ed106c1f95223ac554272b90255a9649a6d678e1dd2499fbf01dbf8fe7e38f8e9a46678b323ee8d162c42c865503fe84918db6f2ac96a9de506bc2e
║  aa9434f8af55eba36e183fdb4887cdf118c4017915f5284f7c3cd417e8c6cff8a4951205ef7724234a422ff9a7546593bb84b8e67278a4c742c359a1f6abc3af
║  e59eabea3140d6f7dd4d395c7e1715d0d6a15ce993ba97182ec5792cea2e1fb96039bb698bf8e0551c6d4660391d6948e458aca497d725e0d186307c332d42af
║  46c42b11d692e26669b7916f84e4d5c0b3e67eb5e720c23c767c4d988f7428ae0023bd0346ce602346321edd84a29494263889bdfff80b71bc637fb01f4a152d
║  527ad5bb607952c72b2763e3f6e4531ad7664bada3d24b0657f8d24c1fedb2eb348fdc90d12d0496af491bc5f07f6861bb937ffb7398f9ee4234f238ac892dd0
║  1385f061d31c64f89d0e23cf22c9f47eaa8296cf07f8d55c39e667a41e4bf9841c86ff03eb312a0def7b9b1f6bdede8b0b349a3ab26d751e321462e67cf3f683
║  3c52a70cdf4cb7b2401c39fed370f392364146258dbc1f38f26da85d836f536d0268be31dd35f5b294b80137571e245c9254439cdc8da92c248cff6ebb762456
║  159a89b6f1f1f909284eaf10692cf48f495195fdd2d3ec96c03a99034ddec8fcdc482a2a1c20c00277876c42e004202d77c8655de6695e0588e660bb1296fcaf
║  7095a5ce717a6972e4c409cb5647a8c816f20a821dfb4e4a7a2df939030361b9cea4fcdeeacce32c90d2f5a3344e5abf79f8150b6e45bf1ebd5680584e2724b5
║  480b4ddb0cea34993b6f5c3551dfd759b98d5f6b8685be49a8464c74696ec12929bb84293934eb56cfdaeaa78cd0aa3df92ce9a14a2299963234b809aaac8965
║  74ecfaba50ac17653020b9cfb1dbfd411c7e9038c4c3c5e7a82abb04210a7a37dbbbd2eb84ddfaab3cf412fba82b065840d642cb9d98a2cfbbab34f5408f1552
║  1f4ffaffbe75437e13cde4c98a8fd619dad9170598b0385bebace94fc38f1ab47a362e3709e0e2786fb7a9bd2c671096b7e6b78a37ecd2cb01b136660020d79c
║  14f783284aed81919951ca41061ff982192a7a74b360c2ee6329e789c8b9cc8ac29463c964da58a3ac201004dee4e556a43bc61d91d52cee6fd088efb772a2fa
║  8259d98db0d44e5ec35b89c8f3672ab57fcdbce7e9ee66fa1cf11474c8d55f2a026e2eee4acde9520e1e13b2e0778820731024d95d5ef4959a5870529f44d1ae
║  0a539cf583899e99027db0dc06a54a7ccde0e619fb661fc37405c436b1aa9577eeb904e70cfe3022cde97358a8fec738d0e26040b6eea995a86603faa90b5fa5
║  4f9d1e5c3d4404841677006d5d475bfb98a06817fac1c6554476c8eefc66df0e02c05b4f4d01c1fbddbdeeb14a964a9862923080c7f4382b64f613e787c629c5
║  9143c2b14b4bcd9286cb5363578bd8bf399e776d6c5d07d885506d490a72dafc0fc48fc2ec04ccaaf65d68e3dc22ab0b69c47ca1b8b9bb04c7bc137978cc39ec
║  400fb3e29e60f1bb65347f9d7c6ba6d88882b8c8736b0fd935fcae819129e071dffecacdf15aadd2c03bbe8142d5220f7b7268e4fad6589a40823ba33f75f6a6
║  6f443ad54cb9d1268334779a9dd7f98658848e203473876e6da82d6ff3f23b4c8f2b3bad508522a8c2ef0ce4277115d612a3e4c3ccd695cdd08a59b2d4f215ce
║  313a6cdf9db2d24d2f17817670a9c029142941a94616c5725c91518f63f2295e4aebef0af4a195f10cf7410c20ea8393dff3ab02866bee4e543a4676cf98c4bf
║  4839f280f0f221b5491c9cfe2d934a1bc3d4fc4b99d5385446c92c10d64b541917de2a00e65cde9bfa286fd70c66622d1ca7c86d0ee60e5c786c479162edb2b2
║  254b2411e46c7f4da1c5c7e33d2087c104dbe9cafac0fd4387170998cab33058602058280a3763f990d740f139d34b3e238b2e388d6305defb87fa28318217cd
║  65a0ed58a95935cb277e6bcb48616be6df0e603ca83fe41a6aad9bed8f01a66f33516a7a3267ae85bfe1a38ed87016f33da32fb975519d0ba6804144f21db348
║  d59f8418134f089b025cf5523b1fbd1568bd4586b1f9da97d400a6868e53f1ed7ade149606f11b2942cf50d42a951079e33a009c8bb2c3256eb5bd8f6b06ee78
║  8959d5c4ba99952827396dd14ead5192fca686cf000d120ea86b0ef5d1e08e4a44604bfd270700b2f69a45a3a52555c51b62e9bf7d5451cb30143dd7a9466af3
║  0a42fb9d9136c50db077b4d848c009fd8df13e95ffeab0e4cd0dcaa5c3f9798675da6742a305c33d9aa620fbc53c6ba41637a8594f9504b615e39bd05de49a7a
║  6e3a41eeb377fe82759f54e97d76bc392ba650b04c9ead073871e0f80eb2bc17b9682bd8e4f201a6cc14a383fb4c4c5fbbbcadfc6a2d31ba1f94ef4b0cb03efb
║  2465cd0899fd59f9d38e3a741303feae9143e3f1b30dac6b00b1c5f990331e872e6d4e98ca62a7e96a01c4ffed88254462248ba27b1e729ea9b3aabce884a63e
║  86b57667e58f244afbc2446d79c36c04f3eedbf4f2f016d98382d0423e4c20fb8c2d3851768bc31b3be98e6e03bce73145ba74d016ed159356bededf549f2d97
║  3a6232935f89f7f9e0034afef33661629b70faa454e7564e66a4130c3932237657372d0418226dd127c5b6f716b7184b651d702e7b64a7c8a95f67354adf5e9d
║  9a50f34381954010ba94b387715ccd026eaea0573ab1fe90e55f7d66ff30e328be2f8d0937a387509b6e23f2301819c3a3574e7074b5e7a569d03d8949ea97d4
║  2ee033d26313e0a341bd349ac6c04cbe789cc5a4d17b9ee39a0d7340a819544952b1ce7b01aca49f6a028691d184bb8937f17f96564935c9236df47ee7fa2575
║  97c8f95435b314cf17cc3dc943b8bee3939c92357d83e2de9d0b6dc35fc7817e3c6934286aab16598e2932a59ef75cbafd53c92f7fd4761889715fe81ae319a1
║  166cbe77a03a1b5ef5729bf869cb2e73b9dd753ca30cbe2e6b6772185407219c8c2bddb1a55a9740736b0bfa5bcff1529a0d21f32c9a772b876d54a6db085118
║  b9e5363729821d51c873ede2bb52e713c93aeaa9cdcc45fa6dfb55e8801d34578a88def437617226663f353596d06577a2b7aff66ba910cd41c54101bb754c56
║  2a524a3e1d99bde08b313101e76413ad402408e664f9fa6b55e369e3432fb50fbd0cae5641cdf5209849a86463dab98838faef2a1fa97e146e6d6c6aa5ec3d0b
║  e0c428b48cc17333766b6a451f4faac53ca9805cd97a6d1ef3deb26c764042fcb8ada10460d24ff0f7d787734a51e68095d6cbf71bd25f1dc5e459878c9dd1db
║  1152c190f25d5823dc9117f78ca372c9edf02ef1a20782f0cab7ae472ffd53971bc3adcec3c8f130b7e21bea227f8721ecdaa3382245c5eb9b49c7b537390a1a
║  92ffffd53882d1c8b5a40dc3c247fe6b310b4b2b645d59bce45b30c1b1e613282fe39bf6d257cffe784fcf137a085431b8aca095257bc8324dd859925f4a65ea
║  89e7b4e25a27fb638226626c34518551700ab6d449a9d35675e3f706969f2e56b8dba4f064f0c2a65c243ddf660a9242258975adea17183b4f102d3ad5f932a1
║  05cbce219b797f978529ed11ec383680698b557429252e7ed68bfd4fbe90497fd51339d82224ec888642acebd6259351ebe178bfcd919f50aead11a3a9df59de
║  0a18585c616f728f98dcdee732b00411638b9cb8badce70c111b505e91ca3a9596b7cadbe3f1f4f603282c32575d656b80b4bcd01e2258a1cb08092f317fb6d2
║  f7000000000000000000000c0e171e28343941
╚═══ 1 ═══╝
*)
