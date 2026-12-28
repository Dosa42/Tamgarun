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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fb131bb186df2638620f1db0951e974b1635b8300bb242bcdb29bddcac81b280521aef1f72e301ec13a103f71ea85a99dd1cfb41117b5873cc2ac886ad841402
║
║  03e7507e7a84aba8544779d78a8c345a6edc674c5eab38f5ddad4ea6dad2a670c9ef40f205ba6d4906a7675f2cc9e64e44b215c59b9f110ce3868f7785c07205
║  9cefd32e5521c9103fe7f66713881d01e0ac0af770f006d462cd09220f12ec2d0bd4d2fdfa13c5bccaa756a8c39d59604e01f4cbf096638ae18c3bd780e0dfdf
║  40ab0306ba0c1e9480f3ab8b73a23adeed5994d83d1cb3abb4403d7886a2b79a709d1b4f39a473d65abe65114191c7aad3f6389d215ec046c465705580513030
║  96bd28af0f017b62635a1b6d18c228019aef12787627c8a88c63b6c8ad544273feacfa9cc1b52b463eace72e9d8dbf76722ea7ca9b9dc33c2954819f1c2d2602
║  c6ad59eac97a81cd056ebdde005d43a9b925663edd7f56a13bd31c010a9c5f49ad1a7c055045ba92967b02d8fb51f2ba35c53d07fc893f1282b6a4235d628f75
║  66f518aaf4fd286adc370f52c2a4d58a062f9775a46502011f627e165f7ea297b4994cbe16ab683620ba435fedb561a25f73a5fb75335e6eb22482c5d9ca0e38
║  5978d7072d7f9acb715ee792b7f2f7668b4db39fa07429a9d101609559b39b6c93fc6c9ee7b529d41030b4ca584401263d6c88a09e9d88364234dc5aedf5e5d0
║  91b4c91451fbd2cc3b29838030578536a335b938fee74776cd3ffca288e5c4e24a62dd3d7fcf5750c515fe9fac7f13558f30bea6231e73edccfe5db25a809e8b
║  ae46452e9964c6c474ece6e4444109d99811e805c309f3293f2526a3b165263a7a495908d4d543566555d24662387afab7f7cb034bdd44b36a91726986d66a5a
║  3f0211aca1197ed1aebbbc216e1017c08a9cb7fae7e63a6884510acec6ad729781248fdf862536b914e2fad7dbceb9253093b5b658d939e9485006e2ff15f20b
║  f510f57defd005bbeb2d42d86005200f4cbeb916ea3df14d2b57cc820d09b4a5a0206182161a7f80eba2acc96d671f914a1bbcc9a53dd0c074ddbd2e97263073
║  4ff90222b4bdb72e73be6ae0e56dd2710b96eeeea4ce0e1bac082d341b6c92a4ad3bcca78afa799ace81d6ea970e06d0be47e67f0143e433c01cf0d40c44fae1
║  55a771ddd334dbe27c9a6451e5324d590b9d41590545a4cd01060c3ea2802b4004817e5f1762ff9a2c2a827c10a042782146fa9b5dac2299df9ee12d359ec53b
║  8007a8536cf178582169c2fe3dd8c0bfe38993903202e6ae83cdb5a3717e55c8ed2566f114444cb11bf6d6514970fdde952463ec91d9db33fee6b70392da97e9
║  b827252e6f3eed07b3b8faf01390c8fcd32695c01139790d9072e692ce1869fea5df27ab5d41b1d9f75b268e97d69108571a78e508a197b0c4251e432c5f8834
║  6c3bb67e23850e202b1ab283be4b4bfac746727bae2400598f5cbd943e6118962f36b8e2f7cff248126a7d25bf6a3489f773c3d17a79348687c1fcec62da5a3a
║  e131c2884909635527ad82919ff078b21b21ea8c48c65e13fbfa95f8c536774dc2359fbadaa9173604aee05bb54889770f2642a1796a99b465108e5072bde87e
║  2b835561c05522519d5cf322093418a02a85ec26cf433a0159084432c6dbd10f6f881722532fea97ffc2f764e7cdedc8b542cfca9fa6c7306fa86c3c888426e8
║  ece79e4b6ef90915d491f3f29e767d03a565213e9f258d9812aba4e764ce73fdf9a41422e440f36251f6a3fcd92ef9c13b03d0c491ddf753c1b64244f6a8f598
║  03ffd16ed3191cd541b25f88b0108e4b807f0b4ab94719f9e17290530e1399bb8df2a638fef20a36634bd95ad320d242b1c896cfade0548136738950f32baa29
║  5da6190bf82eaa993345cc5f8f466a27e05688469187d1654e80ea25ef4b2163491bd46be125244d2dd8b4a31fac6d5ffe9ae832d375836ef22f76f9dedde1dd
║  03fcb0ebade1eaade0fb67176431cf9d1f407ad72d883de305772c54da1e2c8490edfcc4157d98c940a2c016ce70b6e6afd18495c9322758f86420ed1b2cb1db
║  81060d50570bea8dac8c177874cd8df4a13263a0426d8feed905d83b050bbe23db5004e9dfee7cb26760eb66133cf9a5252bf822b2efb3840fa8bd4fe59728fa
║  22bde0c653d03fb64192647bafda31bd41568d180284af480ca1b4ff363d89ebf56e714dc2fa967f390c7c0ba09e899bc3bdf78d496a64420d8516c409559865
║  71ffa8d88fb485189bfe8f2b9a8c937ed7a989d2d80079b3f4a999b70650d8f5f435c65f45127a5f2fec37419671ea8f9efcf1f1824eda5c323e534f19e6fc12
║  684e161c463c6b27e5676e53466b5358dfc48e47937d71c2aeae4816875d9ae9d63747e687cda4a38dfa83a8066f35dc1f4e0cb4e4e54a01b8bc494f6806d794
║  f237b1524eb31f3c685bc28d64b4f618860b6a78150605373a38da342f55f9b1ff9e6700388b200fea8b27861095ae0489e0b5c81266611a49e9c97d0336083d
║  30662fbf2c3807b19325822c8611a533ce69a6ae96e8e5c032279a5fd4c47d47417cc7cb5429a2f72c1f485ef14c9f06c7d7e89ad473e1ab2bac8e25fd8e1b7a
║  16d550cbac62e2a5dc801d3f8a190a01f320f686b608c83fd934ab0f8f2a5e7ce307d8d374dc468af7d5c94413437ecad24c76cf9b4a5c4c84bdeded651e16e9
║  51c978f4a9c9fa14a8942f4eb635e1f7ea3540cc806854c501ed99a12b9df45aa144a876c8557125e7c08809d65977f41e2ac13ce54c07c5b44932879cf7e489
║  d4fabd7762cdfc086c818a0841e279a039840d6d38f8081f5d27589bad3b4180c823a3e0f0e738414204becf78085ba5fd13f61791579e71dddeeee5f4426800
║  4db9a8091148a09a8341842641135257d9367f1373d6006bceb4ece87a85675727c1b08f4d7a9f2213850459da95615e12d806d95c8437820f4a4885beb4000f
║  8b933cf7646ee2b17f5534f91d49e4af7abeb549f71c31d2ede77c579684fb8f947593117c2e1a2d24c06c0154e2348c6ab99db7b9a3705287dc05c350aea18b
║  f98ecc24aa2e683154a059099d35f7bbeedb4c292f21ec8537b31bbba7b5676053fde2dd9450b2b623ad7d2f4ad8d8e90f5508a2af3f1f9583878abd62c1e83d
║  0bced41d0a304b841628ace6cf72dd559fddb19bb5d57644d6c41c7b30e8abcf64dfd6fb8fcaabd5290644c6d9d8e4adfe73bed35ae85c620a2b74925c5ecc21
║  7a0a7d5cf037910e7162596a64fbdee55214c3ddce3dc77664d7f4cb0a8d020808161b2ebcee18eb66bbf5c5f30400c57cdfc9c031528befe988c298442fa7e2
║  c5d17ed3bfbfc379dd07d807b290b24fca81abc261b3573115bc76892d1fa66d9f43635e09551cb7cb0b5c264177a37b5c47d00f751d6ad7ee4cc9b4eeee2608
║  eaa48674cbcc44b0a913bef0c45ee459a6461fe744bfdf9d9b72101bda9290b4e0dc5e2cd2ad8b293506dffb61e28bc10a028da57150539bcc773775ccdfc0ea
║  69a57035d6d6dc1e65e277bba2d3bdef2a66c5d8ffc13661df171c2ea3ee0d183bd27dd08d3130263ff29c1f740a4af76e3c440a8211d97c488653bb2b1345cf
║  4643e70cddbedd4623ea620eb751df21e0446eab5bea077331c7f510946d603646c3838f2843ba292ad5ba43b1ca3feac79fcbf962963dd1f5dab2db2dffb199
║  bb80a258a083b9c810f3146b55c7cbd44468926ac405d66a1b4250fd6164a69dd8c07fb70d94b502c8c18ad826cc234612f8a70694c9f0f88c96e5663f479e46
║  e0439b06408d16a419eebe699b38fb2cc269801da3619580875ca7ff5cda240639955cb96860b4753e3980f4810957437a9a2d02f09eb52f851af06efb6fbe84
║  19bc8fb863ddf0859973881aaac664087185aa33470719e9fad7ee1c30b686f2ace78b0b7b3cb3d5fa6cc28ff1dcb02550bfd740315ee3cb1a68a9de6d5d4bdd
║  0d7ef827688b9f813d07618f6c8be2db3cde73f38fb370a6ccff0aca2a99f6ea2a51d79576f33542179d66510afcdfdbb91efc6904745f6213b5b30108164577
║  0e512cea6e15b8e82ee94c6f61d6cd1e8f37cbd48ebecca6aac0b17acf7fb24ad1f5e42f873c2e0c1f09592e1128140199fb9d76a1e80fb7284db0f8569226ef
║  939da0e70af6c586615a72a76fdd3c2e403a0138e2c425239ae68b232da47d0efa819561bc881d9492c9d9c3f4488478c9caf6ebee0f97d45da75ebbb85ec2b6
║  60d1f465cea600d46166b5f133bde14d6a6a4128e29845fc42650c131729a47485d9c6c42d319824657377728bc407db2f606bff48b1c6d244a306a814e06064
║  5fa3156b59f03c85b1addcea6e7d60e1787077b3b213c6c2082bb03a91d4d0f59f981e26a7855968fb8318a60be5cf35c1f0f77e2e3cdc0146e47d93d0fd4097
║  225e2bdefe908598059bc3797cd745d8a1d419fed7b01cbe3aa59a8d9bf30b1c7d3a45d331d1843be0034c8dae5f25bb07156087b8c74e52ca50502533f0b25a
║  d1146dafed18a5c06816e586e4478d8e611f4c13ada87c0c455b5520d1a025741e36b74b3ca2a146a5bfec5f030a2a100284ec92ffb7359cce79fa6373caafd9
║  3d61af8f50b9dae20b7b77221da29eac600a829bab071521baa23715572118a7e6836ba09740e6ce0387926c922ab2b0a38ea967e6256fc78ef7bdc3e630a169
║  2e91d9805cc40f2f18b5dcaa4c1e2e243867b38246034a75e6619cdbe8f59a4afcbf42cf195d1c378953b8da8655e0af3a469f9308ce83805ea5690c44d462eb
║  370c8740c75d6193535a996b97207491747a71c3fe203721c686ddc38231efc90cc31879f2cc77f649facb6049d2ce9161b2ab5b1ef44c1dc41da7837df8c670
║  776ac91bd830196cba30aabf0d4c96b4f0fea091a149ff6f6d2321bcf12f4c4e48d614b624d334bd58e776083ef1c9ad75c3193b1ba0af65724d4dd141bf01f3
║  22eccc53bf2742f0d3794e2c8df166228ec4ae8c632646c4800d6475315d14efdd70a91320f7f7b09e39cd8467f42769b52f1dc5ff0d1c92b14bc1924e88ff1a
║  a45088d66223319b15827435a0fa3d74f75bd888ffecf99d9f783483de5ea6e4dd6a4ddb55cf34a4cc15e642f5f1b47490ba01188b9e6241616235ea99a2ff6e
║  c15bb47285af321d4cd2cf7a834c46e56a5651bf461ec3b5fee38f0bdd76123f77b1ca314f8c01dfebfb26dce4d37e9dba2e4cb8477f9b85a7b8529bcab2933e
║  ef5e3697bf4a9f78738660424c43938d712c00f57070f1bff6478b0293e916fa35082d650dc8dd5c2e9b13f15ec8cd938046755f4dc5e7394c640d3863a4ea03
║  f229ce979b128a8037b82540d06effec751b198b0f9cfe3c61da184bac4bca3dd567ff5354c8f90a95df39c8f48526000a586ae3e2660d9ea71b4dd79b01d831
║  0ff8880ab4e7477663dee808b4b30eb6c307a3ec04ccea3cbd7866cc9cb9a50827758fc2299d911bd2cc73387e9f02734b7e9d1ceddf0686e5baef133610c377
║  351216cef3afca5981a0ebc1e67c32e60be9d5e9c3d0c982b8a27256d98bba0fcd11e8892fc410b0f8dc9c6bd22e23c30a1dad8d7af6708de8786ef26658283e
║  4280d5ce8dfc848b9ce09daf4c13d57a02c8c370faa8ba602193442a8c16a9b32231751f8df640bd098c3977261630fbed1bc49f2575c430402c27b778f06adc
║  05da2f50ee130d32e8795f29c8abc6d6824f9c09521f0a53d6a1397d4055bcbda4b2497d4fac1cc9253beeb36d258b064df0e9750122d5e48d26fc28c47fcfa8
║  3a0a077bedd408abed1f18d66470e04a798d6b8bc19349164bf995a67e9603822edb32434ce93b253d179e4e4f6679955d9d2691046d31abb29a37e32b6733a0
║  a53c37a0e650d332fdbd4a58414f515a4c94b21bf835ae77e7bf76ed8c1cc45004a4f9d9cdd6ef04767ec8993f7c21ec6855537e9311a3e61bb86779a195721e
║  49858d71f6826eead0bf71a3f00d288437054f3a8ea757748e384cc3e2bcabe6e646ea189663d52ee11ab4fe09b25ffa5ff85e5e6390dfaadf31ede68adcbc33
║  ed2eea1276b82ecd574a087887737b2449ea1ade7918de258e544975311a3b67077ce9e94ca707664406ac08ceca0271e6e0a7620b6273ccfca4ada690a032cc
║  e357a9b70ba09ad5fc6afd9b8757a9cbbe0ab23bf2a4cfde26082735bd062fefcb82aaf84eb91f42d2ef446e6e615f68e23ea0cb11434f97c696037169e3c0d4
║  30003e426dc6e2b0eb3e61415830706a66088c096657754100833cfe706a7c1a8a8c2d6f67394240a66cbff122642da861c0c84c6bcbd30ac29c980b2f5e7623
║  05672d2fda98676e20d2403af16e3c9ab3628dd2ae5d36251c2245be59f91b5d67bc89bcdb889b1230bf336b5ca2713cc839189f85423af49b0d5542341a4d89
║  9741584b1483f270183ffedb9266ff8b63e3b96d01d7b48594714b8b88a660b4ec337e6697375b8feab1e5fd49a66a16bd0a92ec1efdcdecfb5c4a70edcf9445
║  41445964749ab4becde33b5c7ea4a5af1f4f878fa9b5d1292a2e33487e94dee33e457f848da6c3cce0e5000a0e3c535b67728fbae3ea255f6e707da5c9e4e71d
║  3f497990e0e200000000000a1017202a363f46
╚═══ 1 ═══╝
*)
