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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8d4ccbe2dd8c206395c3549454a6cf3a7487120b4b35ecd292f305bb79c3d6afb2c18d6c4e418e047174178be8148a14129a3ec1d0604e5de20bfd9e27c0ae0a
║
║  3d089609cdc9e3697bce6fc247216e9cbeb2c767d7dda4db864cc41b698a6f320b5d67c59ab55b5dc5c3b6a35b1620dc684dd1a46ed6462c331ff8aebe13a8bb
║  043601ec324507e861b9f1832fd1ca98e822e7b98dbf8b02f7c2b57e8d3e12477ca31eac04a81481174f94665a5bb7c6d08a87d41b9639e6a06268fa4bc841eb
║  9f48b3f1a432d546bd6263d9336fbd9676f0c24c797324e5e8aa2ce123f9426b9ffe79decba8cbfae8792fec2d216eed3f858a6ab8692cdb6043add92d231cf3
║  0a9127824f312261d489bef4bc2d914be97e1a74f1901bfcc19cc41dff47469db3a9375257f4789263e2f4d85f804247f2d39e5d13ec9387e6ef2eb41671acf1
║  abefb574cc40238e081dd9fdeaaa4e225b8a602d26c77a70c701cc1f2018e4e911ea193ab81aefa825faaa5ce72d09b401a16e6496ebd56651f2047fa6f65dc5
║  0b4695ebbd5ddc78b80a0d2491b9e3263e4a54f5177e7f62eb619d797c92513fe66a0602332a20be0c13539ec3f2f7f16d2fcce13929f5886f865ea177607308
║  2023a133fea2622c866a2b860c1a3fcaa917713fe221f210b961111002c8d8d2bc37b93e35d5e775541f9eea499e967fc34c903d5f888d2fe6965f0801fb6b80
║  cfaa57719d9e49f620e03b0b1b9ab3dab5303479ae111226a959a6f17c31ddfdad774553f328d7c5ffe51796d37c223b199fc0cd3b09b822fc6bf5286ef57456
║  e839b3cade5df5ba606b0a738eea06115c26b5740e23fa8f45b553b1984cb553c1e9172e2f82057a019f49738bb0044478f334174dd92044cd65607d58442b5d
║  ce71d112aa71d3c2769aab88e07564ec2516b7a63394c40b17a2452866156410c258c30f9f83ac0bf53976c64e371f7d126431a5dfbaf0fffb46dab9dfb223ba
║  4b51da8be9f0ecd276707866c0251999d0b7d78e02c9a18640a4c79ee5cd8b0b5a7c02d05458e9d04170d1ff6788d79bfa0b78179674126641c399cd364e8831
║  8170013c693e85eca20174bb2c13b81789c4fbde4ba7f123ef0a2871ac262323802041b00e7110cf06f03a7af8a2aaa4f277344c2bd096c6093a350315132291
║  7a9cf0b133b93557f486c1c7d60ca75e76ead4d66f200640315da1ca13ac05e66621da57b782459efd6f9b2c26da77403714240d9bd95bf63fa3c7cf7f6570a7
║  982338140b24ea4e6409a726fbb0c1c4e507edc17d202cfd294406421f281529a159b13b0e2fe0e9c7d7dac53c09f739ab3b139a869ea0725f66adabdea1d1d0
║  3a10d8927da0d3b55091b974e56d67d88fd36dd8a4071a5ed9c2119b5c72ea21c0cac3dda1d8e77422e7d27a498cc0df71a001d68c089a90eb23de9617b7822f
║  fb6ac23ac2d236a76129728ed92c3b9325e17663dddc65b465b9001e8c4e02ddf09acce54f134a3753815b37e4b8192bf4bd9867f5acae55958d87cdd4148755
║  72c3fdf0b01d99a9e941f0783ddd2ecd14542cff4aec79c57e820af8358eb41f3758e1137226a1fb5c0eddc5c9f18c592e34e67774cb34d677b76732316dc814
║  e8ab1bdb6bb21765723882c84f8294b693c0ddbc0dae25d036aaf6def9f98db252dcfb82b6af55fbe75993173a3ba1409836300ab175c9c8294ae85252537afe
║  f631f46a14919373ea383c7e2dc814cc93c05762b37aa7beff184ce7dc1959602e53c3ba4637bce789917874c98819fdad99f2f15349cc2b26d743fd45236f17
║  a7006e8359a845fc32b2b896ca5361862513f8b5a7e7f9abccc7c3395ad45144a4c9cfd35b5fa8282d6235d7ef59deebb3069e5fc2de312704821a37199b4962
║  4af06090ddc1eccbdb13623a39a5fc63342909edbb52d03cc8f20769b2a3a22a781a664a6fe6d31f31e86a05f82aff75849cc27551c89919384c08e4dbe4f754
║  407b7c459bb86fb45210269881c20e7592352bb99fb27c2bda0170b5fc3f75627e29c8503d5e3e05344bfa2c04924fbcff4500b2f30418e2547ad3ea5efa6f29
║  9838e93be8f970e745f360f5ebc84b13d986993823f0ea47306bac9957f15292101057cd782bc09daa3c228cda1a952038d0bccf6628589beab0bb5f16d995fa
║  6625b16d695fd9546cc23867032424ea230cfbf56f433afdf39f4d13672427577de0f31ecbd8ddb4443ad6a11f6066e07684eca384f4d4d51c36cfb3164b7833
║  ff3585e0e2f7c640104573ca2b376380da301ff621e19acbbd49e24a637a52fa058ac0fb0ee3b3da0ca26997dd10a0a8c5a4d6ff85f6224dafb6749de28d0524
║  924fccdd43823b867333faa731415544930549b2f038ec7f27fa021d7cce39c42a595dd15f90d0aade164947b52f99eb0b203560f7230394e1b1d398ae40caa3
║  b8de69e28ae36e9b08ad3b8e3f1ce7cd4f478437bfe46b36456391fa2fe4633d2181fd8e9f3d4ba9a42237b51483be7b04d927e1d688f3f54b7d27f260eb936e
║  ebc5178955107cfeff1c19a14e66be000ce77cde6634a2bba08e7473c1e4bd2bb21e44a26d8c2f35785343948e0ab5d1791aa9c2d29f58532f8cfd04968113b0
║  665551c8b58037aaddfc46da2477158985ae42cea9f8861228e8611e53c0f9b4409596665c831fc47a17bd10adc33adaff2645c4957b1077c2f759c927762c78
║  bfa9130bb21a9a3e5125f8de7826b2f4efcc257e4ee9e84e22e909789e441558670d12817d5a104c18f24ae225af4e8e84f7f610ba51fd1bed6f982f6abf4c08
║  39398a3204cee88a1059fd0f03a74739a2093102db2cb115a4956f3921c8c2de48f8de27fbec51f45337afe2980c50d884b14afaf2e383b9673ec113858b34a7
║  57b44e282492d8a1bdddad7eb74f5e34ff3804e0a7dcc0f7f898c4954d22cb322f285fa50c6a86348b38003430a0bdb23413c98da9f12bd310a116d4520b090b
║  b6f06a69b15fd8631d59b9e0aeae547768b55410363964e18a8cdcf98af73a9ff01aa1f3cce342707324eba68967827b3cd0e9fbf5ac579aa5358378402f26a9
║  4c1cfb583301d5de2f4f7d2be825c5321a4ad9ce53dc782cc0245998436a7a82099e5f31f5c2825a6842f1f5c35834cbd18f428c11959120acd0160d017fb5db
║  1b9f4d92707e58e69d6d4a424772b9f99379514ae3dc633a659c97242acec8c4d99a957e13b44bb70fb5258e14476b75f5f33a07b48f970ca13e89daa8c334b2
║  5f8bcb69d2f50c20d559006147103db927588979731f93b467fc6dfaec00fd8bb182bb92cf8dd551f984f4358fa1ba4ef8d593756ee2413059ed4e05a4f4885c
║  d6d717aef53bfe834fef73a99b5fa2c1217c4cda712e99ef2bf64a957d806db5c6e6ccf836cd54af760b0f35bb4033fd7108790295f030e447aaedceaa2afdca
║  e6bd417636d15c9905dddc7bcc529f1ca3b5930f62bdd1343cdac09ab79ef163b0fc2ad81d5bacb184919693fb0964c9ae8f459ebeae2915bd68b5fed7a1aa9e
║  7cf0132a76438d124aca9e45a8ff55899cae8c01b2944ff732576de495cdab0880c1e692390769199d96d16fd62f9f2eeae9c8c453cf22b1da51b397617d5531
║  486d5a92e971fce996661558da7b7b9546f38d872ba58108eec2647252522a5eb1ced58f36a512f34220ca24c022284800e02a65e9e19f2e69846986e08d83d3
║  bd50ac65d07c584d5543160d25af0c7bc177fb3af7288fa8bf18408b13d8e46bd350456f80f5a6a3a9ec96a578f25309e378b5d0ca7b03943f9216e43831a4b0
║  2fe67fa53c2d3a0d971335c14105de44564cdbd63ad7494d88a82cbb89874295adae52e585bb06a54b1700313f28305347ad677985ba78cbf454e68c2195389e
║  be9909c3d08ead3e541e911ec9268fbecca42ced396b823f6af6c7140b8c026d02826ebfa2dacec7e8f290d8a3ef402ab286f6e62af51b37400d9438f4c42755
║  bd273d3d68bd1e8833259e2ba8c5fa43b86868df7d083eaa58a9ea49a7ec0e3d34bd658a2ade531f14e091507164e4b63f59941eed2e9c75fea160bed3bdaa35
║  c561e856b7cc77d30a0a4a010ca372c0e61e343a3871a4541eec36fc80b594b5e67de5e5aba820d18d1d401fb507d0520446f45bd411b6979fb8598bf3028d69
║  9c580ae2712e27ee06476e61b94c25828a79d925e9701d50ea7b5fdbc6df36cb1579f256fb5c44eed7dc19e67c34ed9780fd646aece325e82b49e60f4192bd01
║  d853ecabbee34ff4d6d6b3476fde611954136798a6a69e9e19cb009a3b440eae4de9782fcf1cc58e47ae5a3d74bb40e8b4020161cfc291a3cfaf3449e789ee64
║  07f6582c60ce1f78c74971cd1d63d6b06f2f0823b5531a35f614a11d6f4fc5ed25ee39bd2476d5e9b8c9300f9c0f34076a2ac1680656be0bcaaf651737b3b943
║  15de2b4fa0c631a41dbf1dfe874b96a88d3bf11ba72632b976f2a2dca095bccd8ae5546ee9644d0f7100727d57e4d8b2d446e3f1a5e2092dc732492b1b1330d7
║  0608ec8ba041fb4f4247a594510c300f201083f1589c88bfc03d569c6d1a7bf41ad4031bf144aecade815f392be3bb1b003261ec656d88c42f4f5438b09f7b25
║  71e1874572fef7bc012e342fec3d7cc4e4e121139f73c1849faaaa8c223233b17b9c05e575b727549d9e63286614f9154bab26cfcf3f176836fabd1d19e3e05f
║  db59cb002d97fec038cb23602cf8415ca3f832a890b5c08b42c1a07cca34a74a21dd2147f55f7f09f1ae533c0441d8c96cadb1f7bb33fd4e97380a585fdcc610
║  b9606d26e45d3a77e2f0b2bdf46fbb5f3cdf790cd7838f482e8b82ad300c491b37f3c1b347b80c0d416eb4726ae17109c3a3bc83513018fe7c07ec1751ea63f8
║  2e6181b8ec6dcd2590d272c40e42cf97a1da8f998406f9babf22c79aa77002d8e5de66b581b644b50c96707339dc86784d31b794a2fb99aaa0e7dd21cf82855c
║  623edf52746607babc74033c1061e7fee17c7f503762979de47d3aaa47eb491fa5291688b75037fbb5835c13989fdce4bf22a3aaa3b0eda6b95aee2b1ff409f6
║  97d746dfee57cceec525ce49762a6b378caf9bae245c1629385dd75e0703387960d3ff73cde00eab60ac2288d9cb1989a302e7be2a5b9bff6600f1282fa6dfda
║  7f9b85b4e132b84ac90ca4f5c7d1fca922ebab1f4dde41d7dc219a403e56b6c2354047c00751847060ed61ad777a738a5bc44a7a60d36e962ccda55e913ec411
║  4403e7192eccf678e3ac4a6821be4672fb4b27a0cbf88c1f28817913d4eba840b9ed57f6a86ff71ad2d5bee093cd90c51d28b701e214c76aa1308093ddede0fc
║  eacb55e342deae436223d4d4f050a3e466eea542ce5e07993501a6107ab9c6f4c3f4f233261c90840e76e42e107a85239abc8970b748c99b9b8a2a056126e56c
║  9176a844d7aef8d5bf4ca89f78550952cfb0463b40998faf55eb03ef4c187cdf84d9aadddd155c18e30b9e14e0c7a7d3b52295f83bfd4d8ba84c1336da3df58c
║  408aa8e10ba0f12177457cfc0c1be0b772f7156190cb3aff54567db3ffe75a9159b012d1dfa7de847d3de8af381c909c890cf6cf508c1a690d4a64644929a7e1
║  0e3986006f65101b6d619c98efe346b0441d6f10ddf94f2cf1f1a70f117a055b3d5c8412835baefb6d3e1f0763ad2e0e1c765f6be48e92a0222d053be3fa50bc
║  040685385efdd8e178c8dbfaea29f292e406fb11518815aaebe401c249b266c16af450e48037e827e0465525443f8b404db53b6e00e22dfc203d488156b402b5
║  f20c5a033e390bb5ac593708f986808c6c7baace7e2f86a8f2596119b1627dab3fd9edc030818ac5be783d9972633c6eb84c5b7f31c6ac54acfb6c757750bf24
║  ee98951bc89b6a0735c5fbd7681aa181982654361211036fcbc69585bb22fcbccd10f790fe7d909ca2175ec8fec69dd68f6496a426dec309c5b41ce641202bb6
║  2a2e44a0218a46b52d9f3405613df6e51786b16b2f3d9af3b05c3be5db291db8486d6155cd850325a7222ac4e93f931f09607bee67d1881fa296a194f87d6111
║  fd161091eef644e8b8520adc12ae50e055ffe399fc83d8d57d7949b1f58f38bac32ccbb602606325561e17110ec75a92df576a4606706aa496dd4eee671df3e4
║  e89c9756d2195f8856bb89c8ac0c8c6c8a7bfda3f1fbc6a39e07168a5bf704deb6fde8d57473e19038b93dd6548799ed9d041853acd78303b4a4f9466b9b4048
║  051d7c6dac85eeb65af3555ab947b6c47cbacde91cbc9de34829d18fca2b6e417063636b751dd9bd4aced80fc28fc4ae2e90c59769857f7f11b22574466483aa
║  d3a02558e3fd0c20f63c2660326b25f4a81935f6881f40e607451eb55300dd08469ef3a7ce5e763cf6643e64dc5391b49e853cbd63d9278374b4be3f701f63df
║  ca680b0602229c9094c46790a30d4951687cedefdd132d4daa151f06611990ece91ea28109f95d4924cc3d9cf5f42b2b3c36c704bc38bd9acf8e198efbda9a1c
║  0d283141475680839496b505598bb2ce0939587a8a9fa6b3eb262f53677ad9f2f6fe0d2e434f88cffafb484f577f88a8c9d3dcfc648ba5a72d3651c200000000
║  00000000000000000000000b1019222a34383c
╚═══ 1 ═══╝
*)
