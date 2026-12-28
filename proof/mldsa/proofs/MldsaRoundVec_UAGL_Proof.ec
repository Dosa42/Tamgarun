(*
UAGL ─ MldsaRoundVec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* polyveck_decompose, polyveck_make_hint, polyveck_use_hint, polyveck_chknorm
   and polyvecl_chknorm of ML-DSA-87 (k = 8, l = 7) and ML-DSA-65 (k = 6, l = 5).

   varr          loop invariant for an output vector: polynomials 0..n-1 are
                 written, the memory outside a region R is unchanged
   vinv2, vinv1  invariants of the loops with two and with one output vector
   VN            the norm check with the vector length as an argument
   polyvec*_87, polyvec*_65   the results in the operators of FIPS 204 for every
                 row, with memory frame, array bounds and termination         *)
require import AllCore IntDiv List StdOrder StdBigop.
(*---*) import IntOrder Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof.
require import MldsaRound_UAGL_Proof MldsaRoundPoly_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* An output vector of k polynomials inside a region R                        *)

op [opaque] varr (R : int -> bool) (c k : int) (F : int -> wpoly) (m0 m : global_mem_t) (n : int) =
     (forall x, outN c (1024 * k) x => R x)
  /\ chg R m0 m
  /\ (forall j, 0 <= j < n => vec_at m c j = F j)
  /\ (forall j, n <= j < k => vec_at m c j = vec_at m0 c j).

lemma coefs_chg S m m' a :
  chg S m m' => (forall x, outN a 1024 x => !S x) => coefs_at m' a = coefs_at m a.
proof.
move=> h hd; apply Array256.tP => j hj; rewrite -!cf_coefs //.
by apply (cf_chg S).
qed.

lemma varr0 R c k F m0 : (forall x, outN c (1024 * k) x => R x) => varr R c k F m0 m0 0.
proof. by rewrite /varr => h; do! split => // /#. qed.

lemma varr_rd R c k F m0 m n a :
  varr R c k F m0 m n => 0 <= n < k => (a = c \/ forall x, outN a (1024 * k) x => !R x) =>
  coefs_at m (a + 1024 * n) = vec_at m0 a n.
proof.
rewrite /varr => [#] _ hf _ h3 hn [->> | hd]; first by rewrite -h3 1:/#.
by rewrite /vec_at; apply (coefs_chg R) => // x hx; apply hd; move: hx; rewrite /outN; smt().
qed.

lemma varrS R c k F m0 m m' n S :
  varr R c k F m0 m n => 0 <= n < k => chg S m m' => (forall x, S x => R x) =>
  (forall j x, 0 <= j < k => j <> n => outN (c + 1024 * j) 1024 x => !S x) =>
  coefs_at m' (c + 1024 * n) = F n => varr R c k F m0 m' (n + 1).
proof.
rewrite /varr => [#] h0 hf h1 h2 hn hc hS hd hF; do! split => //.
+ by move=> x hx; rewrite hc 1:/# hf.
+ move=> j hj; case: (j = n) => [->> // | ne].
  rewrite /vec_at (coefs_chg S m) //; first by move=> x; apply (hd j); smt().
  by apply h1; smt().
move=> j hj; rewrite /vec_at (coefs_chg S m) //; first by move=> x; apply (hd j); smt().
by apply h2; smt().
qed.

lemma varr_end R c k F m0 m n :
  varr R c k F m0 m n => k <= n =>
  (forall j, 0 <= j < k => vec_at m c j = F j) /\ chg R m0 m.
proof. by rewrite /varr => [#] _ hf h1 _ hn; split => // j hj; apply h1; smt(). qed.

(* ------------------------------------------------------------------------- *)
(* polyveck_decompose: 48 bytes of frame, 64 below it for poly_decompose      *)

op vrg2 (v1 v0 s k x : int) =
  outN v1 (1024 * k) x \/ outN v0 (1024 * k) x \/ outN (s - 112) 112 x.

op [opaque] vpre2 (k : int) (v1 v0 v s : W64.t) (m : global_mem_t) =
     0 <= k <= 256 /\ okv v1 k /\ okv v0 k /\ okv v k /\ 112 <= to_uint s
  /\ disjN (to_uint v1) (1024 * k) (to_uint v0) (1024 * k)
  /\ disjN (to_uint s - 112) 112 (to_uint v1) (1024 * k)
  /\ disjN (to_uint s - 112) 112 (to_uint v0) (1024 * k)
  /\ (v = v1 \/ v = v0 \/
      (disjN (to_uint v1) (1024 * k) (to_uint v) (1024 * k) /\
       disjN (to_uint v0) (1024 * k) (to_uint v) (1024 * k) /\
       disjN (to_uint s - 112) 112 (to_uint v) (1024 * k)))
  /\ forall j, 0 <= j < k => crng (vec_at m (to_uint v) j).

op [opaque] vinv2 (k : int) (v1 v0 v s : W64.t) (m0 m : global_mem_t) (i : W64.t) =
     vpre2 k v1 v0 v s m0 /\ 0 <= to_uint i <= k
  /\ varr (vrg2 (to_uint v1) (to_uint v0) (to_uint s) k) (to_uint v1) k
          (fun j => Array256.map hic (vec_at m0 (to_uint v) j)) m0 m (to_uint i)
  /\ varr (vrg2 (to_uint v1) (to_uint v0) (to_uint s) k) (to_uint v0) k
          (fun j => Array256.map loc (vec_at m0 (to_uint v) j)) m0 m (to_uint i).

lemma cnti (i : W64.t) (k : int) : 0 <= to_uint i <= k => k <= 256 =>
  (u_lt i (W64.of_int k) <=> to_uint i < k) /\ to_uint (u_add i W64.one) = to_uint i + 1.
proof. by move=> hi hk; rewrite ltc 1,2:/# uaddc // /#. qed.

lemma vinv2_0 k v1 v0 v s m0 : vpre2 k v1 v0 v s m0 => vinv2 k v1 v0 v s m0 m0 W64.zero.
proof.
rewrite /vinv2 => hp; split; first by exact hp.
by move: hp; rewrite /vpre2 => [#] *; do! split => //; apply varr0; smt().
qed.

lemma vinv2_pre k v1 v0 v s m0 m i :
  vinv2 k v1 v0 v s m0 m i => u_lt i (W64.of_int k) =>
     0 <= to_uint i < k
  /\ coefs_at m (to_uint (u_leas v i 10)) = vec_at m0 (to_uint v) (to_uint i)
  /\ pre2 (u_leas v1 i 10) (u_leas v0 i 10) (u_leas v i 10) (u_sub s (W64.of_int 48)) m.
proof.
rewrite /vinv2 => [#] hp hi0 hi1 hv1 hv0 hlt; move: hp.
rewrite /vpre2 => [#] hk0 hk o1 o0 o hs d1 d2 d3 hi hA.
have [rlt _] := cnti i k _ hk; 1: smt().
move: hlt; rewrite rlt => hn; have hn2: 0 <= to_uint i < k by smt().
split; first by exact hn2.
have [e1 p1] := leas_poly v1 i k o1 _ hk; 1: smt().
have [e0 p0] := leas_poly v0 i k o0 _ hk; 1: smt().
have [e p] := leas_poly v i k o _ hk; 1: smt().
have es: to_uint (u_sub s (W64.of_int 48)) = to_uint s - 48 by rewrite subc /#.
have er: coefs_at m (to_uint (u_leas v i 10)) = vec_at m0 (to_uint v) (to_uint i).
+ rewrite e; case: hi => [->> | [->> | hd]].
  + by apply (varr_rd _ _ _ _ _ _ _ _ hv1 hn2); left.
  + by apply (varr_rd _ _ _ _ _ _ _ _ hv0 hn2); left.
  by apply (varr_rd _ _ _ _ _ _ _ _ hv1 hn2); right => x; smt().
split; first by exact er.
rewrite /pre2 er es p1 p0 p e1 e0 e /out2 /inp2; do! split => //; 1..4: smt().
+ by case: hi => [-> // | [-> // | hd]]; right; right; smt().
by apply hA; smt().
qed.

lemma vinv2_S k v1 v0 v s m0 m m' i :
  vinv2 k v1 v0 v s m0 m i => u_lt i (W64.of_int k) =>
  coefs_at m' (to_uint (u_leas v1 i 10)) = Array256.map hic (coefs_at m (to_uint (u_leas v i 10))) =>
  coefs_at m' (to_uint (u_leas v0 i 10)) = Array256.map loc (coefs_at m (to_uint (u_leas v i 10))) =>
  chg (rg2 (to_uint (u_leas v1 i 10)) (to_uint (u_leas v0 i 10))
           (to_uint (u_sub s (W64.of_int 48))) 64) m m' =>
  vinv2 k v1 v0 v s m0 m' (u_add i W64.one).
proof.
move=> hinv hlt; have [hn [-> _]] := vinv2_pre _ _ _ _ _ _ _ _ hinv hlt.
move: hinv; rewrite /vinv2 => [#] hp hi0 hi1 hv1 hv0 h1 h0 hc; rewrite hp /=.
move: hp; rewrite /vpre2 => [#] hk0 hk o1 o0 o hs d1 d2 d3 hi hA.
have [_ rs] := cnti i k _ hk; 1: smt().
have [e1 _] := leas_poly v1 i k o1 _ hk; 1: smt().
have [e0 _] := leas_poly v0 i k o0 _ hk; 1: smt().
move: h1 h0 hc; rewrite e1 e0 subc 1:/# rs => h1 h0 hc; split; first by smt().
by split; [apply (varrS _ _ _ _ _ _ _ _ _ hv1 _ hc) | apply (varrS _ _ _ _ _ _ _ _ _ hv0 _ hc)] => //; smt().
qed.

lemma vinv2_end k v1 v0 v s m0 m i :
  vinv2 k v1 v0 v s m0 m i => !u_lt i (W64.of_int k) =>
     (forall j, 0 <= j < k => vec_at m (to_uint v1) j = Array256.map hic (vec_at m0 (to_uint v) j))
  /\ (forall j, 0 <= j < k => vec_at m (to_uint v0) j = Array256.map loc (vec_at m0 (to_uint v) j))
  /\ chg (vrg2 (to_uint v1) (to_uint v0) (to_uint s) k) m0 m.
proof.
rewrite /vinv2 => [#] hp hi0 hi1 hv1 hv0 hn; move: hp; rewrite /vpre2 => [#] _ hk *.
have [rlt _] := cnti i k _ hk; 1: smt().
have [h1 hf] := varr_end _ _ _ _ _ _ _ hv1 _; 1: smt().
have [h0 _] := varr_end _ _ _ _ _ _ _ hv0 _; 1: smt().
by split; [exact h1 | split; [exact h0 | exact hf]].
qed.

hoare polyveck_decompose_87_h (_v1 _v0 _v _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyveck_decompose :
    v_v1 = _v1 /\ v_v0 = _v0 /\ v_v = _v /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    vpre2 8 _v1 _v0 _v _sp _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < 8 => vec_at Glob.mem (to_uint _v1) j = Array256.map hic (vec_at _m (to_uint _v) j)) /\
    (forall j, 0 <= j < 8 => vec_at Glob.mem (to_uint _v0) j = Array256.map loc (vec_at _m (to_uint _v) j)) /\
    chg (vrg2 (to_uint _v1) (to_uint _v0) (to_uint _sp) 8) _m Glob.mem /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_v1 = _v1 /\ v_v0 = _v0 /\ v_v = _v /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\
       UGhost.safe /\ vinv2 8 _v1 _v0 _v _sp _m Glob.mem v_i).
- wp; ecall (poly_decompose_87_h (u_leas v_v1 v_i 10) (u_leas v_v0 v_i 10) (u_leas v_v v_i 10) UStack.v_sp Glob.mem).
  auto => /> &hr hs hinv hlt.
  have [hn [_ hp]] := vinv2_pre _ _ _ _ _ _ _ _ hinv hlt.
  split; first by smt().
  by move=> _ _ _ mem safe h1 h0 hc _; apply (vinv2_S _ _ _ _ _ _ _ _ _ hinv hlt).
auto => /> &hr hp hs; split; first by apply vinv2_0.
move=> mem safe i hn _ hinv; have [h1 [h0 hc]] := vinv2_end _ _ _ _ _ _ _ _ hinv hn.
by rewrite sp_back; do! split => //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* One output vector r, inputs a and b; f bytes of frame, d below it for the
   callee                                                                     *)

op vrg1 (r s k e x : int) = outN r (1024 * k) x \/ outN (s - e) e x.
op vinp (a r s k e : int) =
  a = r \/ (disjN r (1024 * k) a (1024 * k) /\ disjN (s - e) e a (1024 * k)).

op [opaque] vpre1 (k f d : int) (r a b s : W64.t) =
     0 <= k <= 256 /\ 0 <= f /\ 64 <= d /\ okv r k /\ okv a k /\ okv b k /\ f + d <= to_uint s
  /\ disjN (to_uint s - (f + d)) (f + d) (to_uint r) (1024 * k)
  /\ vinp (to_uint a) (to_uint r) (to_uint s) k (f + d)
  /\ vinp (to_uint b) (to_uint r) (to_uint s) k (f + d).

op [opaque] vinv1 (F : int -> wpoly) (k f d : int) (r a b s : W64.t) (m0 m : global_mem_t) (i : W64.t) =
     vpre1 k f d r a b s /\ 0 <= to_uint i <= k
  /\ varr (vrg1 (to_uint r) (to_uint s) k (f + d)) (to_uint r) k F m0 m (to_uint i).

lemma vinv1_0 F k f d r a b s m0 : vpre1 k f d r a b s => vinv1 F k f d r a b s m0 m0 W64.zero.
proof.
rewrite /vinv1 => hp; split; first by exact hp.
by move: hp; rewrite /vpre1 => [#] *; split => //; apply varr0; smt().
qed.

lemma vinp_rd a r s k e F m0 m n :
  vinp a r s k e => varr (vrg1 r s k e) r k F m0 m n => 0 <= n < k =>
  coefs_at m (a + 1024 * n) = vec_at m0 a n.
proof.
rewrite /vinp => hi hv hn; apply (varr_rd _ _ _ _ _ _ _ _ hv hn).
by case: hi => [-> | hd]; [left | right => x; smt()].
qed.

lemma vinv1_pre F k f d r a b s m0 m i :
  vinv1 F k f d r a b s m0 m i => u_lt i (W64.of_int k) =>
     0 <= to_uint i < k /\ to_uint (u_add i W64.one) = to_uint i + 1
  /\ coefs_at m (to_uint (u_leas a i 10)) = vec_at m0 (to_uint a) (to_uint i)
  /\ coefs_at m (to_uint (u_leas b i 10)) = vec_at m0 (to_uint b) (to_uint i)
  /\ pre1 d (u_leas r i 10) (u_leas a i 10) (u_leas b i 10) (u_sub s (W64.of_int f)).
proof.
rewrite /vinv1 => [#] hp hi0 hi1 hv hlt; move: hp.
rewrite /vpre1 => [#] hk0 hk hf hd hor hoa hob hs d1 ia ib.
have [rlt rs] := cnti i k _ hk; 1: smt().
move: hlt; rewrite rlt => hn; have hn2: 0 <= to_uint i < k by smt().
split; [exact hn2 | split; first by exact rs].
have [er pr] := leas_poly r i k hor hn2 hk; have [ea pa] := leas_poly a i k hoa hn2 hk.
have [eb pb] := leas_poly b i k hob hn2 hk.
have es: to_uint (u_sub s (W64.of_int f)) = to_uint s - f by rewrite subc /#.
rewrite ea eb (vinp_rd _ _ _ _ _ _ _ _ _ ia hv hn2) (vinp_rd _ _ _ _ _ _ _ _ _ ib hv hn2) /=.
by rewrite /pre1 es er ea eb pr pa pb; do! split => //; smt().
qed.

lemma vinv1_S F k f d r a b s m0 m m' i :
  vinv1 F k f d r a b s m0 m i => u_lt i (W64.of_int k) =>
  coefs_at m' (to_uint (u_leas r i 10)) = F (to_uint i) =>
  chg (rg1 (to_uint (u_leas r i 10)) (to_uint (u_sub s (W64.of_int f))) d) m m' =>
  vinv1 F k f d r a b s m0 m' (u_add i W64.one).
proof.
move=> hinv hlt; have [hn [rs _]] := vinv1_pre _ _ _ _ _ _ _ _ _ _ _ hinv hlt.
move: hinv; rewrite /vinv1 => [#] hp hi0 hi1 hv h1 hc; rewrite hp rs /=.
move: hp; rewrite /vpre1 => [#] hk0 hk hf hd hor hoa hob hs d1 ia ib.
have [er _] := leas_poly r i k hor hn hk.
move: h1 hc; rewrite er subc 1:/# => h1 hc; split; first by smt().
by apply (varrS _ _ _ _ _ _ _ _ _ hv hn hc) => //; smt().
qed.

lemma vinv1_end F k f d r a b s m0 m i :
  vinv1 F k f d r a b s m0 m i => !u_lt i (W64.of_int k) =>
     to_uint i = k /\ (forall j, 0 <= j < k => vec_at m (to_uint r) j = F j)
  /\ chg (vrg1 (to_uint r) (to_uint s) k (f + d)) m0 m.
proof.
rewrite /vinv1 => [#] hp hi0 hi1 hv hn; move: hp; rewrite /vpre1 => [#] _ hk *.
have [rlt _] := cnti i k _ hk; 1: smt().
have [h1 hf] := varr_end _ _ _ _ _ _ _ hv _; 1: smt().
by split; [smt() | split; [exact h1 | exact hf]].
qed.

(* ------------------------------------------------------------------------- *)
(* polyveck_make_hint                                                         *)

op vsum (m : global_mem_t) (v0 v1 n : int) : int =
  BIA.bigi predT (fun j => mhw (vec_at m v0 j) (vec_at m v1 j)) 0 n.

lemma vsumS m v0 v1 n : 0 <= n =>
  vsum m v0 v1 (n + 1) = vsum m v0 v1 n + mhw (vec_at m v0 n) (vec_at m v1 n).
proof. by move=> h; rewrite /vsum BIA.big_int_recr. qed.

lemma vsum0 m v0 v1 : vsum m v0 v1 0 = 0.
proof. by rewrite /vsum BIA.big_geq. qed.

lemma vsum_bnd m v0 v1 n : 0 <= n => 0 <= vsum m v0 v1 n <= 256 * n.
proof.
elim: n => [|n h0 ih]; first by rewrite vsum0.
by rewrite vsumS //; have := mhw_bnd (vec_at m v0 n) (vec_at m v1 n); smt().
qed.

hoare polyveck_make_hint_87_h (_h _v0 _v1 _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyveck_make_hint :
    v_h = _h /\ v_v0 = _v0 /\ v_v1 = _v1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    vpre1 8 64 128 _h _v0 _v1 _sp /\ UGhost.safe /\
    (forall j, 0 <= j < 8 => hrp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j))
    ==>
    res = W64.of_int (vsum _m (to_uint _v0) (to_uint _v1) 8) /\
    (forall j, 0 <= j < 8 =>
       vec_at Glob.mem (to_uint _h) j = mhp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j)) /\
    chg (vrg1 (to_uint _h) (to_uint _sp) 8 192) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_h = _h /\ v_v0 = _v0 /\ v_v1 = _v1 /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\
       UGhost.safe /\
       (forall j, 0 <= j < 8 => hrp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j)) /\
       0 <= to_uint v_i <= 8 /\ v_sum = W64.of_int (vsum _m (to_uint _v0) (to_uint _v1) (to_uint v_i)) /\
       vinv1 (fun j => mhp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j))
             8 64 128 _h _v0 _v1 _sp _m Glob.mem v_i).
- wp; ecall (poly_make_hint_87_h (u_leas v_h v_i 10) (u_leas v_v0 v_i 10) (u_leas v_v1 v_i 10) UStack.v_sp Glob.mem).
  auto => /> &hr hs hA hi0 hi1 hinv hlt.
  have [hn [rs [ea [eb hp]]]] := vinv1_pre _ _ _ _ _ _ _ _ _ _ _ hinv hlt.
  split.
  + split; first by exact hp.
    by split; [apply hrp_cf; rewrite ea eb; apply hA | smt()].
  move=> _ _ _ mem safe h1 hc _.
  have hb := vsum_bnd _m (to_uint _v0) (to_uint _v1) (to_uint v_i{hr}) _; 1: smt().
  rewrite rs vsumS 1:/# mhw_cf ea eb ldrsw_small 1:/# /u_add W64.of_intD -/(u_add v_i{hr} W64.one) /=.
  split; first by smt().
  apply (vinv1_S _ _ _ _ _ _ _ _ _ _ _ _ hinv hlt _ hc).
  by rewrite h1 mhp_cf ea eb.
auto => /> &hr hp hs hA; split; first by rewrite vsum0 /=; apply vinv1_0.
move=> mem safe i hn _ hi0 hi1 hinv; have [ei [h1 hc]] := vinv1_end _ _ _ _ _ _ _ _ _ _ _ hinv hn.
have hb := vsum_bnd _m (to_uint _v0) (to_uint _v1) 8 _ => //.
by rewrite sp_back ei ldrsw_small 1:/#; do! split => //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* polyveck_use_hint                                                          *)

hoare polyveck_use_hint_87_h (_w _v _h _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyveck_use_hint :
    v_w = _w /\ v_v = _v /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    vpre1 8 48 112 _w _v _h _sp /\ UGhost.safe /\
    (forall j, 0 <= j < 8 => crng (vec_at _m (to_uint _v) j))
    ==>
    (forall j, 0 <= j < 8 =>
       vec_at Glob.mem (to_uint _w) j = uhp (vec_at _m (to_uint _v) j) (vec_at _m (to_uint _h) j)) /\
    chg (vrg1 (to_uint _w) (to_uint _sp) 8 160) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_w = _w /\ v_v = _v /\ v_h = _h /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\
       UGhost.safe /\ (forall j, 0 <= j < 8 => crng (vec_at _m (to_uint _v) j)) /\
       vinv1 (fun j => uhp (vec_at _m (to_uint _v) j) (vec_at _m (to_uint _h) j))
             8 48 112 _w _v _h _sp _m Glob.mem v_i).
- wp; ecall (poly_use_hint_87_h (u_leas v_w v_i 10) (u_leas v_v v_i 10) (u_leas v_h v_i 10) UStack.v_sp Glob.mem).
  auto => /> &hr hs hA hinv hlt.
  have [hn [rs [ea [eb hp]]]] := vinv1_pre _ _ _ _ _ _ _ _ _ _ _ hinv hlt.
  split.
  + split; first by exact hp.
    by split; [apply crng_cf; rewrite ea; apply hA | smt()].
  move=> _ _ _ _ mem safe h1 hc _.
  apply (vinv1_S _ _ _ _ _ _ _ _ _ _ _ _ hinv hlt _ hc).
  by rewrite h1 uhp_cf ea eb.
auto => /> &hr hp hs hA; split; first by apply vinv1_0.
move=> mem safe i hn _ hinv; have [_ [h1 hc]] := vinv1_end _ _ _ _ _ _ _ _ _ _ _ hinv hn.
by rewrite sp_back; do! split => //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the same loops with k = 6                                       *)

hoare polyveck_decompose_65_h (_v1 _v0 _v _sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyveck_decompose :
    v_v1 = _v1 /\ v_v0 = _v0 /\ v_v = _v /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    vpre2 6 _v1 _v0 _v _sp _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < 6 => vec_at Glob.mem (to_uint _v1) j = Array256.map hic (vec_at _m (to_uint _v) j)) /\
    (forall j, 0 <= j < 6 => vec_at Glob.mem (to_uint _v0) j = Array256.map loc (vec_at _m (to_uint _v) j)) /\
    chg (vrg2 (to_uint _v1) (to_uint _v0) (to_uint _sp) 6) _m Glob.mem /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_v1 = _v1 /\ v_v0 = _v0 /\ v_v = _v /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\
       UGhost.safe /\ vinv2 6 _v1 _v0 _v _sp _m Glob.mem v_i).
- wp; ecall (poly_decompose_65_h (u_leas v_v1 v_i 10) (u_leas v_v0 v_i 10) (u_leas v_v v_i 10) UStack.v_sp Glob.mem).
  auto => /> &hr hs hinv hlt.
  have [hn [_ hp]] := vinv2_pre _ _ _ _ _ _ _ _ hinv hlt.
  split; first by smt().
  by move=> _ _ _ mem safe h1 h0 hc _; apply (vinv2_S _ _ _ _ _ _ _ _ _ hinv hlt).
auto => /> &hr hp hs; split; first by apply vinv2_0.
move=> mem safe i hn _ hinv; have [h1 [h0 hc]] := vinv2_end _ _ _ _ _ _ _ _ hinv hn.
by rewrite sp_back; do! split => //; smt().
qed.

hoare polyveck_make_hint_65_h (_h _v0 _v1 _sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyveck_make_hint :
    v_h = _h /\ v_v0 = _v0 /\ v_v1 = _v1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    vpre1 6 64 128 _h _v0 _v1 _sp /\ UGhost.safe /\
    (forall j, 0 <= j < 6 => hrp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j))
    ==>
    res = W64.of_int (vsum _m (to_uint _v0) (to_uint _v1) 6) /\
    (forall j, 0 <= j < 6 =>
       vec_at Glob.mem (to_uint _h) j = mhp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j)) /\
    chg (vrg1 (to_uint _h) (to_uint _sp) 6 192) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_h = _h /\ v_v0 = _v0 /\ v_v1 = _v1 /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\
       UGhost.safe /\
       (forall j, 0 <= j < 6 => hrp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j)) /\
       0 <= to_uint v_i <= 6 /\ v_sum = W64.of_int (vsum _m (to_uint _v0) (to_uint _v1) (to_uint v_i)) /\
       vinv1 (fun j => mhp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j))
             6 64 128 _h _v0 _v1 _sp _m Glob.mem v_i).
- wp; ecall (poly_make_hint_65_h (u_leas v_h v_i 10) (u_leas v_v0 v_i 10) (u_leas v_v1 v_i 10) UStack.v_sp Glob.mem).
  auto => /> &hr hs hA hi0 hi1 hinv hlt.
  have [hn [rs [ea [eb hp]]]] := vinv1_pre _ _ _ _ _ _ _ _ _ _ _ hinv hlt.
  split.
  + split; first by exact hp.
    by split; [apply hrp_cf; rewrite ea eb; apply hA | smt()].
  move=> _ _ _ mem safe h1 hc _.
  have hb := vsum_bnd _m (to_uint _v0) (to_uint _v1) (to_uint v_i{hr}) _; 1: smt().
  rewrite rs vsumS 1:/# mhw_cf ea eb ldrsw_small 1:/# /u_add W64.of_intD -/(u_add v_i{hr} W64.one) /=.
  split; first by smt().
  apply (vinv1_S _ _ _ _ _ _ _ _ _ _ _ _ hinv hlt _ hc).
  by rewrite h1 mhp_cf ea eb.
auto => /> &hr hp hs hA; split; first by rewrite vsum0 /=; apply vinv1_0.
move=> mem safe i hn _ hi0 hi1 hinv; have [ei [h1 hc]] := vinv1_end _ _ _ _ _ _ _ _ _ _ _ hinv hn.
have hb := vsum_bnd _m (to_uint _v0) (to_uint _v1) 6 _ => //.
by rewrite sp_back ei ldrsw_small 1:/#; do! split => //; smt().
qed.

hoare polyveck_use_hint_65_h (_w _v _h _sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyveck_use_hint :
    v_w = _w /\ v_v = _v /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    vpre1 6 48 112 _w _v _h _sp /\ UGhost.safe /\
    (forall j, 0 <= j < 6 => crng (vec_at _m (to_uint _v) j))
    ==>
    (forall j, 0 <= j < 6 =>
       vec_at Glob.mem (to_uint _w) j = uhp (vec_at _m (to_uint _v) j) (vec_at _m (to_uint _h) j)) /\
    chg (vrg1 (to_uint _w) (to_uint _sp) 6 160) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_w = _w /\ v_v = _v /\ v_h = _h /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\
       UGhost.safe /\ (forall j, 0 <= j < 6 => crng (vec_at _m (to_uint _v) j)) /\
       vinv1 (fun j => uhp (vec_at _m (to_uint _v) j) (vec_at _m (to_uint _h) j))
             6 48 112 _w _v _h _sp _m Glob.mem v_i).
- wp; ecall (poly_use_hint_65_h (u_leas v_w v_i 10) (u_leas v_v v_i 10) (u_leas v_h v_i 10) UStack.v_sp Glob.mem).
  auto => /> &hr hs hA hinv hlt.
  have [hn [rs [ea [eb hp]]]] := vinv1_pre _ _ _ _ _ _ _ _ _ _ _ hinv hlt.
  split.
  + split; first by exact hp.
    by split; [apply crng_cf; rewrite ea; apply hA | smt()].
  move=> _ _ _ _ mem safe h1 hc _.
  apply (vinv1_S _ _ _ _ _ _ _ _ _ _ _ _ hinv hlt _ hc).
  by rewrite h1 uhp_cf ea eb.
auto => /> &hr hp hs hA; split; first by apply vinv1_0.
move=> mem safe i hn _ hinv; have [_ [h1 hc]] := vinv1_end _ _ _ _ _ _ _ _ _ _ _ hinv hn.
by rewrite sp_back; do! split => //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* polyveck_chknorm, polyvecl_chknorm                                         *)

module VN = {
  proc chknorm (v_v v_B v_k : W64.t) : W64.t = {
    var v_i, v_r, v_ret, t1 : W64.t;
    var b_done : bool;
    b_done <- false;
    v_i <- W64.of_int 0;
    v_r <- W64.of_int 0;
    while (!b_done /\ u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      t1 <@ UMldsa87.f_poly_chknorm(u_leas v_v v_i 10, u_ldrsw v_B);
      v_r <- t1;
      if (u_nez (u_ldrsw v_r)) {
        v_ret <- W64.of_int 1;
        b_done <- true;
      } else {
        v_i <- u_add v_i (W64.of_int 1);
      }
    }
    if (!b_done) {
      v_ret <- W64.of_int 0;
    }
    return v_ret;
  }
}.

equiv poly_chknorm_refl : UMldsa87.f_poly_chknorm ~ UMldsa87.f_poly_chknorm :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
proc; sp; if => //; first by auto.
by wp; while (={v_a, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ (b_done{1} => ={v_ret})); auto => /> /#.
qed.

equiv polyveck_chk_87 : UMldsa87.f_polyveck_chknorm ~ VN.chknorm :
  ={v_v, v_B, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 /\ (b_done{1} => ={v_ret}));
  last by auto => /> /#.
by wp; call poly_chknorm_refl; auto => />.
qed.

equiv polyvecl_chk_87 : UMldsa87.f_polyvecl_chknorm ~ VN.chknorm :
  ={v_v, v_B, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7 ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7 /\ (b_done{1} => ={v_ret}));
  last by auto => /> /#.
by wp; call poly_chknorm_refl; auto => />.
qed.

equiv polyveck_chk_65 : UMldsa65.f_mldsa65_polyveck_chknorm ~ VN.chknorm :
  ={v_v, v_B, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 /\ (b_done{1} => ={v_ret}));
  last by auto => /> /#.
by wp; call poly_chknorm_65; auto => />.
qed.

equiv polyvecl_chk_65 : UMldsa65.f_mldsa65_polyvecl_chknorm ~ VN.chknorm :
  ={v_v, v_B, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5 ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5 /\ (b_done{1} => ={v_ret}));
  last by auto => /> /#.
by wp; call poly_chknorm_65; auto => />.
qed.

op vnrm (m : global_mem_t) (v b n : int) : bool = exists j, 0 <= j < n /\ nrm m (v + 1024 * j) b.

hoare vchk_h (_v _k : W64.t) (_b : int) (_m : global_mem_t) :
  VN.chknorm :
    v_v = _v /\ v_B = W64.of_int _b /\ v_k = _k /\ -2147483648 <= _b < 2147483648 /\
    to_uint _k <= 256 /\ okv _v (to_uint _k) /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) 2147483647) /\
    Glob.mem = _m /\ UGhost.safe
    ==> res = W64.of_int (b2i (vnrm _m (to_uint _v) _b (to_uint _k))) /\ Glob.mem = _m /\ UGhost.safe.
proof.
proc.
seq 4 : (Glob.mem = _m /\ UGhost.safe /\
         (b_done => v_ret = W64.one /\ vnrm _m (to_uint _v) _b (to_uint _k)) /\
         (!b_done => !vnrm _m (to_uint _v) _b (to_uint _k))); last by auto => /> /#.
while (v_v = _v /\ v_B = W64.of_int _b /\ v_k = _k /\ -2147483648 <= _b < 2147483648 /\
       to_uint _k <= 256 /\ okv _v (to_uint _k) /\
       (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) 2147483647) /\
       Glob.mem = _m /\ UGhost.safe /\ 0 <= to_uint v_i <= to_uint _k /\
       (b_done => v_ret = W64.one /\ vnrm _m (to_uint _v) _b (to_uint _k)) /\
       (!b_done => !vnrm _m (to_uint _v) _b (to_uint v_i))).
- wp; ecall (poly_chknorm_h (u_leas v_v v_i 10) _b Glob.mem).
  auto => /> &hr hb1 hb2 hk hv hA hs hi0 hi1 hd0 hlo' hd hlt; have hlo := hlo' hd.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hn; have hn2: 0 <= to_uint v_i{hr} < to_uint _k by smt().
  have [ev ov] := leas_poly _v v_i{hr} _ hv hn2 hk.
  rewrite ev ov ldrsw_small 1:/# /=; split; first by have := hA (to_uint v_i{hr}) hn2.
  move=> _ _ safe _; rewrite ldrsw_small 1:/# rs.
  have hS: vnrm _m (to_uint _v) _b (to_uint v_i{hr} + 1)
           <=> nrm _m (to_uint _v + 1024 * to_uint v_i{hr}) _b.
  + rewrite /vnrm; split => [[j [hj h]] | h]; last by exists (to_uint v_i{hr}); smt().
    by case: (j = to_uint v_i{hr}) => [<- // | ne]; move: hlo; rewrite /vnrm negb_exists /= => /(_ j); smt().
  case: (nrm _m (to_uint _v + 1024 * to_uint v_i{hr}) _b) => hc; rewrite /u_nez /b2i /=.
  + have ->: W64.one <> W64.zero by apply (contraNneq false) => // /(congr1 W64.to_uint).
    by rewrite /vnrm; exists (to_uint v_i{hr}).
  by rewrite hS hc /=; smt().
auto => /> &hr hb1 hb2 hk hv hA hs.
split; first by split; [smt(W64.to_uint_cmp) | rewrite /vnrm; smt()].
move=> safe dn i r hn _ hi0 hi1 hd hnd hdn; have [rlt _] := cntk i _k _ hk; 1: smt().
have e: to_uint i = to_uint _k by smt().
by have := hnd hdn; rewrite e.
qed.

lemma vchk_ll : islossless VN.chknorm.
proof.
proc; wp; while true (to_sint v_k - to_sint v_i + b2i (!b_done)); last by auto => /> &hr d i; rewrite /u_lt /#.
move=> z; wp; call poly_chknorm_ll; auto => /> &hr hd h r.
by rewrite (sadd1 _ _ h); smt().
qed.

lemma polyveck_decompose_87_ll : islossless UMldsa87.f_polyveck_decompose.
proof.
proc; wp; while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
move=> z; wp; call poly_decompose_87_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 8) // hs /#.
qed.

lemma polyveck_make_hint_87_ll : islossless UMldsa87.f_polyveck_make_hint.
proof.
proc; wp; while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
move=> z; wp; call poly_make_hint_87_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 8) // hs /#.
qed.

lemma polyveck_use_hint_87_ll : islossless UMldsa87.f_polyveck_use_hint.
proof.
proc; wp; while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
move=> z; wp; call poly_use_hint_87_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 8) // hs /#.
qed.

lemma polyveck_decompose_65_ll : islossless UMldsa65.f_mldsa65_polyveck_decompose.
proof.
proc; wp; while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
move=> z; wp; call poly_decompose_65_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 6) // hs /#.
qed.

lemma polyveck_make_hint_65_ll : islossless UMldsa65.f_mldsa65_polyveck_make_hint.
proof.
proc; wp; while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
move=> z; wp; call poly_make_hint_65_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 6) // hs /#.
qed.

lemma polyveck_use_hint_65_ll : islossless UMldsa65.f_mldsa65_polyveck_use_hint.
proof.
proc; wp; while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
move=> z; wp; call poly_use_hint_65_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 6) // hs /#.
qed.

(* ------------------------------------------------------------------------- *)
(* The operators of FIPS 204, row by row                                      *)

(* total weight of the first n rows, as hint_weight in Spec/MLDSA.ec          *)
op vweight (n : int) (f : int -> poly) : int = BIA.bigi predT (fun j => weight (f j)) 0 n.

phoare polyveck_decompose_87 (_v1 _v0 _v _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_decompose :
      v_v1 = _v1 /\ v_v0 = _v0 /\ v_v = _v /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      vpre2 8 _v1 _v0 _v _sp _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 8 =>
         reps (vec_at Glob.mem (to_uint _v1) j) (MLDSA87.poly_HighBits (lifts_wpoly (vec_at _m (to_uint _v) j))) 0 15 /\
         reps (vec_at Glob.mem (to_uint _v0) j) (MLDSA87.poly_LowBits (lifts_wpoly (vec_at _m (to_uint _v) j))) (-261888) 261888) /\
      chg (vrg2 (to_uint _v1) (to_uint _v0) (to_uint _sp) 8) _m Glob.mem /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_decompose_87_ll (polyveck_decompose_87_h _v1 _v0 _v _sp _m) => // &hr [#] _ _ _ _ _ hp _ mem safe s.
have hA: forall j, 0 <= j < 8 => crng (vec_at _m (to_uint _v) j) by move: hp; rewrite /vpre2 /#.
split => [/# | [#] _ e1 e0 hc -> hs]; do! split => // j hj; have [h1 h0] := dec_lift _ (hA j hj).
by rewrite e1 // e0.
qed.

phoare polyveck_make_hint_87 (_h _v0 _v1 _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_make_hint :
      v_h = _h /\ v_v0 = _v0 /\ v_v1 = _v1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      vpre1 8 64 128 _h _v0 _v1 _sp /\ UGhost.safe /\
      (forall j, 0 <= j < 8 => hrp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j))
      ==>
      (forall j, 0 <= j < 8 =>
         reps (vec_at Glob.mem (to_uint _h) j) (MLDSA87.poly_MakeHint (lifts_wpoly (vec_at _m (to_uint _v0) j)) (lifts_wpoly (vec_at _m (to_uint _v1) j))) 0 1) /\
      res = W64.of_int (vweight 8 (fun j => MLDSA87.poly_MakeHint (lifts_wpoly (vec_at _m (to_uint _v0) j)) (lifts_wpoly (vec_at _m (to_uint _v1) j)))) /\
      chg (vrg1 (to_uint _h) (to_uint _sp) 8 192) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_make_hint_87_ll (polyveck_make_hint_87_h _h _v0 _v1 _sp _m) => // &hr [#] _ _ _ _ _ _ _ hA r mem safe s.
have hw: vsum _m (to_uint _v0) (to_uint _v1) 8
         = vweight 8 (fun j => MLDSA87.poly_MakeHint (lifts_wpoly (vec_at _m (to_uint _v0) j)) (lifts_wpoly (vec_at _m (to_uint _v1) j))).
+ by rewrite /vsum /vweight; apply BIA.eq_big_int => j hj /=; have [_ ->] := mhp_lift _ _ (hA j hj).
split => [/# | [#] _ -> e1 hc -> hs]; do! split => //; 2: by rewrite hw.
by move=> j hj; have [h1 _] := mhp_lift _ _ (hA j hj); rewrite e1.
qed.

phoare polyveck_use_hint_87 (_w _v _h _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_use_hint :
      v_w = _w /\ v_v = _v /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      vpre1 8 48 112 _w _v _h _sp /\ UGhost.safe /\
      (forall j, 0 <= j < 8 => crng (vec_at _m (to_uint _v) j) /\ cbnd (vec_at _m (to_uint _h) j) (q - 1))
      ==>
      (forall j, 0 <= j < 8 =>
         reps (vec_at Glob.mem (to_uint _w) j) (MLDSA87.poly_UseHint (lifts_wpoly (vec_at _m (to_uint _h) j)) (lifts_wpoly (vec_at _m (to_uint _v) j))) 0 15) /\
      chg (vrg1 (to_uint _w) (to_uint _sp) 8 160) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_use_hint_87_ll (polyveck_use_hint_87_h _w _v _h _sp _m) => //; 1: smt().
move=> &hr [#] _ _ _ _ _ _ _ hA mem safe s.
split => [/# | [#] _ e1 hc -> hs]; do! split => // j hj.
by have [ha hh] := hA j hj; rewrite e1 //; apply uhp_lift.
qed.

phoare polyveck_decompose_65 (_v1 _v0 _v _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_decompose :
      v_v1 = _v1 /\ v_v0 = _v0 /\ v_v = _v /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      vpre2 6 _v1 _v0 _v _sp _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 6 =>
         reps (vec_at Glob.mem (to_uint _v1) j) (MLDSA65.poly_HighBits (lifts_wpoly (vec_at _m (to_uint _v) j))) 0 15 /\
         reps (vec_at Glob.mem (to_uint _v0) j) (MLDSA65.poly_LowBits (lifts_wpoly (vec_at _m (to_uint _v) j))) (-261888) 261888) /\
      chg (vrg2 (to_uint _v1) (to_uint _v0) (to_uint _sp) 6) _m Glob.mem /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_decompose_65_ll (polyveck_decompose_65_h _v1 _v0 _v _sp _m) => // &hr [#] _ _ _ _ _ hp _ mem safe s.
have hA: forall j, 0 <= j < 6 => crng (vec_at _m (to_uint _v) j) by move: hp; rewrite /vpre2 /#.
split => [/# | [#] _ e1 e0 hc -> hs]; do! split => // j hj; have [h1 h0] := dec_lift _ (hA j hj).
by rewrite phb_65 plb_65; rewrite e1 // e0.
qed.

phoare polyveck_make_hint_65 (_h _v0 _v1 _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_make_hint :
      v_h = _h /\ v_v0 = _v0 /\ v_v1 = _v1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      vpre1 6 64 128 _h _v0 _v1 _sp /\ UGhost.safe /\
      (forall j, 0 <= j < 6 => hrp (vec_at _m (to_uint _v0) j) (vec_at _m (to_uint _v1) j))
      ==>
      (forall j, 0 <= j < 6 =>
         reps (vec_at Glob.mem (to_uint _h) j) (MLDSA65.poly_MakeHint (lifts_wpoly (vec_at _m (to_uint _v0) j)) (lifts_wpoly (vec_at _m (to_uint _v1) j))) 0 1) /\
      res = W64.of_int (vweight 6 (fun j => MLDSA65.poly_MakeHint (lifts_wpoly (vec_at _m (to_uint _v0) j)) (lifts_wpoly (vec_at _m (to_uint _v1) j)))) /\
      chg (vrg1 (to_uint _h) (to_uint _sp) 6 192) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_make_hint_65_ll (polyveck_make_hint_65_h _h _v0 _v1 _sp _m) => // &hr [#] _ _ _ _ _ _ _ hA r mem safe s.
have hw: vsum _m (to_uint _v0) (to_uint _v1) 6
         = vweight 6 (fun j => MLDSA65.poly_MakeHint (lifts_wpoly (vec_at _m (to_uint _v0) j)) (lifts_wpoly (vec_at _m (to_uint _v1) j))).
+ by rewrite /vsum /vweight; apply BIA.eq_big_int => j hj /=; have [_ ->] := mhp_lift _ _ (hA j hj).
split => [/# | [#] _ -> e1 hc -> hs]; do! split => //; 2: by rewrite hw.
by move=> j hj; have [h1 _] := mhp_lift _ _ (hA j hj); rewrite pmh_65; rewrite e1.
qed.

phoare polyveck_use_hint_65 (_w _v _h _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_use_hint :
      v_w = _w /\ v_v = _v /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      vpre1 6 48 112 _w _v _h _sp /\ UGhost.safe /\
      (forall j, 0 <= j < 6 => crng (vec_at _m (to_uint _v) j) /\ cbnd (vec_at _m (to_uint _h) j) (q - 1))
      ==>
      (forall j, 0 <= j < 6 =>
         reps (vec_at Glob.mem (to_uint _w) j) (MLDSA65.poly_UseHint (lifts_wpoly (vec_at _m (to_uint _h) j)) (lifts_wpoly (vec_at _m (to_uint _v) j))) 0 15) /\
      chg (vrg1 (to_uint _w) (to_uint _sp) 6 160) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_use_hint_65_ll (polyveck_use_hint_65_h _w _v _h _sp _m) => //; 1: smt().
move=> &hr [#] _ _ _ _ _ _ _ hA mem safe s.
split => [/# | [#] _ e1 hc -> hs]; do! split => // j hj.
by have [ha hh] := hA j hj; rewrite puh_65; rewrite e1 //; apply uhp_lift.
qed.

lemma vnrm_spec m v b k :
  (forall j, 0 <= j < k => cbnd (vec_at m v j) 7332865) => b <= 1047552 =>
  vnrm m v b k = !(forall j, 0 <= j < k => infnorm_lt (lifts_wpoly (vec_at m v j)) b).
proof.
move=> hA hb; rewrite /vnrm eq_iff negb_forall /=; split => -[j h]; exists j; move: h.
+ by move=> [hj]; rewrite nrm_spec //; [apply hA | smt()].
by rewrite negb_imply => -[hj h]; split => //; rewrite nrm_spec //; apply hA.
qed.

phoare vchk_ph (_v _k : W64.t) (_b : int) (_m : global_mem_t) :
  [ VN.chknorm :
      v_v = _v /\ v_B = W64.of_int _b /\ v_k = _k /\ -2147483648 <= _b <= 1047552 /\
      to_uint _k <= 256 /\ okv _v (to_uint _k) /\
      (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) 7332865) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      res = W64.of_int (b2i (!forall j, 0 <= j < to_uint _k =>
                                 infnorm_lt (lifts_wpoly (vec_at _m (to_uint _v) j)) _b)) /\
      Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq vchk_ll (vchk_h _v _k _b _m) => //; 1: smt().
by move=> &hr [#] _ _ _ _ hb _ _ hA _ _ r safe; rewrite vnrm_spec // /#.
qed.

phoare polyveck_chknorm_87 (_v : W64.t) (_b : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_chknorm :
      v_v = _v /\ v_B = W64.of_int _b /\ -2147483648 <= _b <= 1047552 /\ okv _v 8 /\
      (forall j, 0 <= j < 8 => cbnd (vec_at _m (to_uint _v) j) 7332865) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      res = W64.of_int (b2i (!forall j, 0 <= j < 8 =>
                                 infnorm_lt (lifts_wpoly (vec_at _m (to_uint _v) j)) _b)) /\
      Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_chk_87 (vchk_ph _v (W64.of_int 8) _b _m); 2: by done.
by move=> &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_v{1}, v_B{1}, W64.of_int 8) => />; smt().
qed.

phoare polyvecl_chknorm_87 (_v : W64.t) (_b : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_chknorm :
      v_v = _v /\ v_B = W64.of_int _b /\ -2147483648 <= _b <= 1047552 /\ okv _v 7 /\
      (forall j, 0 <= j < 7 => cbnd (vec_at _m (to_uint _v) j) 7332865) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      res = W64.of_int (b2i (!forall j, 0 <= j < 7 =>
                                 infnorm_lt (lifts_wpoly (vec_at _m (to_uint _v) j)) _b)) /\
      Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq polyvecl_chk_87 (vchk_ph _v (W64.of_int 7) _b _m); 2: by done.
by move=> &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_v{1}, v_B{1}, W64.of_int 7) => />; smt().
qed.

phoare polyveck_chknorm_65 (_v : W64.t) (_b : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_chknorm :
      v_v = _v /\ v_B = W64.of_int _b /\ -2147483648 <= _b <= 1047552 /\ okv _v 6 /\
      (forall j, 0 <= j < 6 => cbnd (vec_at _m (to_uint _v) j) 7332865) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      res = W64.of_int (b2i (!forall j, 0 <= j < 6 =>
                                 infnorm_lt (lifts_wpoly (vec_at _m (to_uint _v) j)) _b)) /\
      Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_chk_65 (vchk_ph _v (W64.of_int 6) _b _m); 2: by done.
by move=> &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_v{1}, v_B{1}, W64.of_int 6) => />; smt().
qed.

phoare polyvecl_chknorm_65 (_v : W64.t) (_b : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_chknorm :
      v_v = _v /\ v_B = W64.of_int _b /\ -2147483648 <= _b <= 1047552 /\ okv _v 5 /\
      (forall j, 0 <= j < 5 => cbnd (vec_at _m (to_uint _v) j) 7332865) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      res = W64.of_int (b2i (!forall j, 0 <= j < 5 =>
                                 infnorm_lt (lifts_wpoly (vec_at _m (to_uint _v) j)) _b)) /\
      Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq polyvecl_chk_65 (vchk_ph _v (W64.of_int 5) _b _m); 2: by done.
by move=> &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_v{1}, v_B{1}, W64.of_int 5) => />; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaRoundVec_UAGL_Proof.ec ◇
║  kapsam ─ 40779 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  463cedabeb24961ae01f8581684c39237a15e2b64966f0e2d1fca555e1a157e8134f794d4540d47af57e920bf02000851b139f6ff443bb34657f28ad5c0c970b
║
║  143017ceeb347de93dd4edf356eea577b7dc5ade6a6e9c219ba948ecf6b53cd413a1073228c4c50494b353db4506db1f8090a1861f9020d56c30607fd528d46a
║  6e6aa1fbaf0c45a0f0f41d76b8c169da508f39876b7554a4c7de232453630e8f8b3efd652a8c5307d0360b5c5a8871d16d5a0d01ea00933cb4225a2b9c99c605
║  e279fd729e140d3a581ef9d115c2fd78e66eacafe016abcefbda594e0a8a76119ce592495d6fc533c6e2e900cb10cb21468faaa725dd4f56b033fce14100e8bd
║  0eae15bc4466075a28b976ae2bc3a8e4dc182d4371b24df7bae1a09f4244783e81cd17df71a16bc28d92959291c58e4f2165f7a470ddb62314514c8ef0993681
║  34c6c8fd922c4794606d9129faf26db1cde3c2507ddf47409d4229fbb3a59d50c76bc9161ea21f9a593cb6e5d5cfe076384015b3a8493dfa841ea0b0660cd9cd
║  9a9474b7ee3830ad19fe4102a3a3f909b6b08e5231585de45752a6247b50747454793d23855fca2725c97664a8db4a624cb9b4b37f1131d03e3b94557f9548ec
║  dd7c6a897e292ce7fc2c848dc9b0255175bf4bb41646a297360b600d9cfa6a4aa3018ce6cffecbf5987cb5852b4ae3645ac44e1dfe46392f49027e824d06b1ee
║  47ea75dab4b99bdbfc6bff0073833077a136a449cb9931478075ac9cd90ed0665b5fad5cf68bffab13f3cf3f4b0f885f45df7ce8b0319f1007d9a3e65a98cc3a
║  203eed96d7fac4a83886dd73d73beab692bbd989d83dd67439f4a48ac320f188c18c205a64b5d798c2fe374161f32dd0c12e07d739514a8a02ceea95058c1bc7
║  e48285787bf18fd8b63786b6fadb1b7c1b8d69d0a6800e3bbb3ef2e81555352be544ac827e841ab428ada8d6b5796254bf6fdaf4d681fa5ed1b66956f729de56
║  fdb1a7f3207d668ca8f95ceafe9a7b56e8f04c4e49366adaedad3e1273e1de51e0fe37ef3ea4305f607c46fc6473e81b62aec4b416e5c49a7989b184efde25fc
║  e2edf4e7bfeada470e883ea211dbe7d7b82b7e902324ab134fa2e845f1c440879ba5a9b1ca0931788fd55a74a7f318ffb8c2eda1553c7fd3272d95e1a0e634e2
║  5483aa46e857399b1076eb5e30f8ebee951c6a0142b5e8d43679776af893c58befffb1c8b5d13118e98cbbd41e0577c73040bd0fdcc3ee47c48b465018fe8bde
║  4852010109c3122995190d925385fde4cac1326b329dbee32b4e3262bae2e4e25dbc2b55f48abe39f4f68682da1eeb7b399b3a259ac9146f6417ea4900021634
║  ceece9b565ad218ab93d0a29215c01dd042f47c06d984f69ebb0878a06ffbdbd678e0522738b2a4a72162ebe6f87f6bddb9082b637cc73da4ab9107f4acb76d1
║  588ef59d71efa2122503b6693a6f6c390e7e17ceba4679cde33fe0521065e116ad86442d194252360ea931c04162e7df87b70ce5ac0a874517fb681a0ab7a380
║  282edc2c3ef67da69a8a040e7f9e521b6c3518c444410e562dc05ebb45f25ad938f2d959160a40527872820d3451eced05634740223c591e72c036b5b6feb025
║  fd20a9eeeef5fa08d4a6210e63ac2464b71b386c0436a18504084535bc20bffdb22a630a1bef82453877fe7e64d5f79c97f805e4eb0065f33ca09a9b9ee47b83
║  c7468bac1638bb8aee34091e4bc0289de9e6e07f4f8e2e2256445bdb552b9c1cb4b73ec326146fcb891b466d7ba06b63667c1b600b9c4b89ac666acdc52b5163
║  94ddf2e0938370e133b7814300ab14382e381f2dd1e7e2712a6601bc8ba5d886aad4949c85b6fa913d0aa8f6d071ba2d580a43565ad9ce7f9d38a4bd6abf2af3
║  d6f0d46152540317461d790657650561be25fd559e42a8fab6f1bf9cf44d71e0635af1a43f86261804f1c0e1199a4edd65f0c1672c9a397049d66af2fd2e235d
║  0ae0cd6b45f4d813661ab9f48b03acdc963c0e5f8d8519401b5484ead056f01bb9e5550245b4cb03a36109b59aee73c7f5cad3d8f45425ee79f914187a2ce661
║  ee3a7ba6eb9580264df376dd6f95ea1408d4f998fea041f00043ae55c80fc4b1f206562470c6f2dbf79d07904de9ffdbfa3233c4ef52aec28c256ca90ed8b894
║  87d20a02315bebe1356efeb3dc4e7435ed5972b1f8c22010c4b91b623665fc1fb193d85e896eea7e4e98fa9189623c68141902767bdca3e206aa59784bc667f0
║  f3e2ec10f445cf0f5f2cc86ff94170c9e198ac3287e096c6245680a4973316ef98aa69dc585f47620b9ed591fb2bc8dab6df1ccb5039529780d4490641ddbd35
║  1563fbf49079119ed4e5d0a9adeb7fdebe1ebd9ba51c44924a75460628dd91aed3730d86f8c245c6659cc6a3dbc1cf8ba961d530db03af8f53f2eb2d1a8eb970
║  35aa8e5926e11bd783378666d6545d27ac69dab157c9336854653a6c9d772743858fe09eb080eaee92c89efdd079bc46416b49b6599f5bffbe0f6f3c840281ba
║  d6decfb8eeb4216fc158d8b4b087a362b0ef3f1369f7b5970d6abae73e4283d3aa3fdb4d4ae8b5e30105e8a16e6de1f716fc4fd0a0365ec7ec110c181ab1ef34
║  2b886b6931e00a37d6d030149c8e8dbcf89c3f77fea22fc2bd3cbf75491257349cb13db14ae506cf371d1545cd1d8bea4f78b1868830e2b6d9e761592cace931
║  97fcf52ed5b671b5171de065c56b0088a13a4360b281a5b039667276e680856a860b7b47a9872a5e577c5ecff75143ce9ca1a00dce3d9bc440c3022b7345a0a1
║  6227a65d873cf9ab7215571370aba151d2ee0037ec7669cba43c34c7c04c57685bffdcfd293356d490ad5736e0052f1588b46ead25fdf6ba48cc16127fa0d20a
║  18a8eceb944481e555f51fed19a4bae16e3154feaa73d86790386741364d91db8e26ac750482cc88185806d72b48f6691697ef52a625487e229a65c03721e977
║  1f23d1048efd2e911a81160394fd6164475c1c8aefbeea8ccdf0baa9f9a472a22e5a221caecbe0a77ee07004534572ad93198d3b14a00adfcba51e62b12febbc
║  ce905df84a9030f66263d539f1b88b8b585c68100d18a3ec6a5a745cb5f3a370119d981b6c149e720448b81fbb03b3dc39587398d5a2987290f4df058f43546d
║  e4a095689df17935fd094db01d9e5923a6cb909c437a68df169f96e39d1948b3153fb4a741c1b33de48b424ee9cdf6b827d486d9e02229f331f32ce82b4249c2
║  f38b9140d0d4f0c6affa1ff91a44f804ff96f6e320a62f36c7c2dc3463587fa90046796b4b426e23d18fbbef3a05d53c727317ab0e4c0b002ccb424468a8deef
║  fcb6494dae818dbf4569a1c67fa561c24bc597d873cde73b26b501bcd875f49ba20a4e390568badeff61df2a4a7140ed0a862af18ca8f6e6f847b5cd01913cb9
║  3981f505df63fbcac2d6def8c0b82ec0d05a5a201017bd4fa81f6603538792c59e3957441de8b11d20a8fc1136fb527af0e5817cac0111662b3ff257ece0bdb9
║  779f4accff2508268d3e2c3a9663cc416fe4f427167394bba4e0c97985deb83c3e8178d5676dd71c8d3454381caba404c5135d7ccc08b81ad4c26f472a8f0776
║  356efb141ec069ba8b09840987e5ae4890d528ad9106078b684cc9f9a27aca3079f3a03072900095ee0d06b40d1734cb25b3298a7353b17e0b1d92fd6718f3fb
║  864f12618cf6ae21e893651d1c64bbc87e369a0bd5ebf26231816ac2437eb9098e15d25f328625ddfdf7ddc59d259b701b16dec1d34a92e4c2c3c75be1880371
║  ee25d798846443db2797add148fce73e5e1e73db525a34702222bcfc36d5dc4b8cfd94fce9aa005fb5ebc5fa99d7ad6048eec9a2c5824ea6aaf96179ef243941
║  377c502241be1e30f74ce3fabfb1fe424b9a34d8b45f84ee659ca75f57470508a41fa11a458d27bade8fbc57e7d2fbd275633c1f4409a0b5a83eafdf5388945f
║  cc3f7a00dac0474b26bb820568630767c7d39823c4a7d71a5006d616fb5cf93477a9f3c8a7350f1d96121e629c2e087b47ab5f8d660b0a872cdc31c298bba96e
║  ad5f256103eda2d5707609c1191d6db54be53a4dab660b8e8cb22e844446f14c8ebb27b140579d147f4f972fa4feef93b3ce0d17e12f4269d1051402e11759f2
║  ea41c6b91c39962d0014c697d4d28a607b7a62f787e584923358d9df45e420ab382e58158d49107ab81e65555042db3187cf2fb6c05e296c3acce6dff0344ee5
║  888c7f61ed8241ad9734bcc8492a4f86f16852fed57d068cfb9cb4d0e7dd3414e55a32393013e64a07debfd20c85f40e05dbb7f2b1cb1cf651bd0db7cfbaa8ab
║  121c66e568a5d2b761587ad6676eb8c94b9849f2e0ce179f365cdcc2f132dcdf6dca5fcc249c6fe3a69a56f391b4b56088942a1422190b3e25e23b29079a81b0
║  38f752e25a2cacd91a513e4a9fea8a51dad41233a9cd6d2712da31ba1206d496f0d5392e982f7f97f6e7eafc989b44d86b7ed3cfa9a2c218a4f32b7e2819781e
║  d36d9d31172f1f6d289da77a0996b7a2919ad655f3b9c438dce72d8d69ea5ab14d11823043401b7e603c81160065665106b4ba0715e4eaed4aba3a150b4bcfd1
║  6bf2a4949907daf281ec0bba06bb528a6c9e465a8d7797f97ebbb9ecf1c223e8b0349d01a7b069bd553e468f1e8ecf4fbe39e1056540a97beee8ad02ad0092d2
║  004c9d770ad3e7ed5a2a428b504036b2d10af7ac58d0e7367877697edd9038c2d63ae10d63736703a2bb20fa39f081a71f12ea8edd6f84f36789b46f1d358811
║  7635442d6432a6845ed39dda4c01d2e417c445db62ea2ab5702c064babef8cc7b4d3fde04fda628c84d7caef7eeddbe238b81149aa26507e3a9920e43da3b285
║  4bd74b9ed97af174a817515d13832ba25c40c063749daf95c9064aaf83d8433fcfb714751a9531257a83bcdc72b56cfbc0b61c0facc19c30fbcbefe364f4107c
║  da51e512e4dfc8ec70832be15af3be2ebd918648a25798c12945fb04a1965cb219dbcb6fe5d8d36767eaee4dac7aae86658f3a8e75a45f11c9451ed3d85d8b6f
║  25859d5ecf31c49104c71e4b3e5df7394ddca0d7c14017bf149edb3379eb978ccb5b033d561df7c1039468937d7dff285357c23243c87462811003e9e9265503
║  c2c0e9be6f67fadd98e4c1b8175e3b317bb035c889511bfc581ca7564de44b3c9a85c95d6d75d9020b2251c3d6f915b5b1bf4ee3167a4c2d79a8e308937eb915
║  c85d3b116bc9cc73ee1d3e59dbcd0bbbbaa538565b93b9c6220e043ff496e6226707bc47e32eb542e21f1fcae0edb724035aea8edfa37263541af74e3a099909
║  286a6e3b5b66a3272cce12cc974eb77f0a96282d9920db89eebb028a1e54e257339b84418d07f468543058f28875eab56965dc6a2ea15f8e2fbacca12fa72d83
║  918980e9dfda3f1e76f08d0d1279a945532e00f915481e2863b661cd81eab27f44fa3ebf9aada5e704552d0e48d918856ab09bd164e177e2fac9c7809c2f7698
║  7ac50bccd09b811f77a7aca7a7f4fe2bb679470d0ca2a755e776564f98bd09a10c9e4094cddac5d0c38468a34238be099f04a4a9043f8596945f2d0614edf5e0
║  1191672f52423408e8030b4f8c0e5296e3e250a8c05cdcee067c37123bbcdead478fb74c60e99f05bc9a59b421e59cd96932828f58d25a24645309b755810320
║  8ba7ed1d764a44b872b0545ddd982c731de2ce0d955bdb165a946b223fcb75ab7e3361afae5026d381c9d98e7cf23b14939f1b87c44bd3f43f21b6d7c258d44b
║  bdf747d4e2bff524c0b06e32ba93c27fe72272808730ebebc348a612a517fde91c9d525e9b609dde5ae47912c5720ca92e6aaa551bf29d8495df65655319fce9
║  e8ffd7a0163c152ce6ae6fd2099305c2f0d2c111a54c820d908b26abb3a5a20795f6cf9278f9126e935a7056e89843da7f0b21c468d3297b39153b72d414bade
║  64d5a2d4354da71186dff3f3720ce6a38f7886d2c4845b6c6cc68e2607b06d1d30df452ffe258c4974f68ed3df9ee7f22e668efb5356ccf1279d66af3d342a98
║  e11c51caab4c84144ff0169a43a201452972741e525c5c67fcb7436c6d339dff5aede18230405820ac5fb55aca0d814e42bd271d6f77234d2d4fea2b1338d9dd
║  122af5467f2ebbf5a1c573990285b78ab58e802d2a3b2f41e024abd0fc9ea311c237caae9ea46d5448d8909c0dd93a57077028719e941ff069da007299c7f2de
║  b327261c347eebb0840ef5f78ba347b47f4f5a71bc8fd4fcca07d9d68dcb32c76fc029152fbc8659d79f1f12b9a59751ccafad2e0cc5b03ff2b21ee12032c35d
║  561722d68ffda28bfcef5509bbb59d3d13e942e55917571a70ec3708254e9ec8f96d335aeb9ba4a06d2d015d2033faceaaec79cf4d23e73d259290e5d13f7cde
║  ba05d955b75701814ca537b841bb2e31ef42570c931d05a42fa3afc33081d1f0ceefe177065bbba31e0a51ce0510c4eb7ed1bc8c04e43f4b9ce98d95788fcef0
║  040b4359678cc4d72c496995a36490b4c7ed272945cbd4d7365c6acef4181d2d3f7fa8c7d8eef9fc2a37415b5fb354649db7c000000000000000000000000000
║  0000000000000000000000080d12181d282e33
╚═══ 1 ═══╝
*)
