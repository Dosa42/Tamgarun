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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e4e0ec10e25bbc4fd068764359ab26746eb1797e52ebc9174ccce45f0cc20e4125b80500a39c4a1a782106c1436d7484df49675ca02d5f642ba4b2650837ea03
║
║  7ca9986cbb1649ed81968eaed45c9968666daa442172d2bcfe53c703966c1381f35c661924f5f8323907f3fde6d46cc27de9c5f976993d04fa2a746f594bf764
║  dd012497c495dcf7b061a7cf50fc38c789613f069372dd15ce3a612dd8e455301bce8c548c54174295836d5acada2ed53b47ccc732bb3cdd0c307f1f519bad96
║  44a705d2058ca84d8ba2fb2bb55a22a2dfd0eeb6e73ebfc375f19c8317bf7e54640cebb1acccf5fbade4e518874e02225411237b448779c52ff06968b6dda63e
║  49c8fda647f77513c99a62db8a870f2947d4f65880276657259b2d31e7e92083800e29b6c3a1ac8ca3e652e27fda66dcee313ecf070290f4009b97efb991215b
║  4020d1b1ec6032d42ecdb330f2db498579c19bcf504a717f3a8418fa4134dfe00acb24f65426392a52ea39b951fc228765e5d2b377732e9a1c34196de5100adb
║  6a283e9dff3b398afbf2bef6aedffe66727721099be8a9104166b15625ba52edf70e2d410e503c19fcbf4cac9c5ed9a19c0c9606bd017a4e934c343a6500eb87
║  e2d4086939869ded0fb46136c9a662b724b0eceef16cd72bee5efb57e8fe8f111abe09b234e4cc1d95e2173442ec2f64404f902be1a4d3304cd843e68f16fc76
║  f9ac9aebd1bc01bc30ea4849445a1c0a30f6fbadeceb20c587766848c5afbe4e335719820ed21ac4ad098b4472b59b1cf14fc57a5dafcf422dca414fa8e7becb
║  dc3f667779ede8a6ff14f3c77ee9e887e2e4fd7c3c7ed371de39fa9b8d19207d72b596ef5c42e9549ef7341fa9b4cb779dbeeb8b568f002d8e1e74d6f28c4d8f
║  c0d020b36741434f746b158af0c1c81d7aa1be20200374946502a0ad9cf397ae19cc06d4526494b93b2f06a3b90ff3800d101dcb1bc87f9a8198f7b8819dd2b3
║  7ee5e3597035b2b517e07f677ca7207b928ea0b7fc04179ad25f7c7fdcf45f91757a8f2846431af7985b94c67ae457301d4f7394a49180fd37acec9990e9dd98
║  8347e773ecdfb4043aaf8bebec234411ae27e6b1516db44aca4f33dc5fb34c03cf27fc874ce137f47ab03163a61821d9816eec2a4cddc6b08810a40f94c49079
║  d695f832eabc8dca67b9b9ee9f0672e9c9550c0e4528bafd95c0bf65b883bfdefcfa3122aeee71df051c94ebcfbeb23ddbcee5f25fd223f4ed0d3aa375c00e2e
║  6ecf64d907ed4681b19ca0daf278c140991307dcae11e2b51c3f31c9fd80e2088c8fdc1009db0c36fe43487ada1b39ae1b2593ff3c500a56b2ba94436b73fc35
║  1f5a37132ffdf570d2142d75fec693fb49f7ff92a2c62fc45eaeafb696934b421ec479fcefb48049ea91529a6eec63f55cf5087869e494fd5453107a926b5ab4
║  9293deff6b7b1f384c185ace9645397f3f94512a99026015d1d67ac9e7b7bac7a9624bf354727af03ab60eadb084d30cf4377d6e43cde563b6199594805614e0
║  8dcab32f6156c22bb9381a6a667bf145d243ade1be617f1ce34d8e7ac7b36d128f19a3690d94333aa985545520ffc0d18fe041e3119891b8705e139b0c59d812
║  5b5f5c628490e5f8f2923f3b8e27f60083ba8cddf16329c0c662206806454dce770f241e55d09577da5afceebcf235f818ceba037c95323b1d15127b769b3e44
║  4fc05c0754d93d4b52127cf5ac108e5c216c5f1d0524abf33590a31b53ff6a426ef97e48f040d62b8bb9d1a62665d0d181575ce8efc5e4a77081076ca88a3268
║  4ae1ff879baa04e0595f35f7c077e96e37f64cf4fb785d9862210c21a52f79ddf56c0755bb187faec93d6054d5ced6cd818378acc8a4f04ca25d2cced29b97ea
║  389845a8da74a97e2cdcdf6a371039752caaf6da0f9cb357c6dfcc574a0afa25b3af6933a4300d2481393c00ff35fae2a4a2328f030e6bda3903a8521b74938a
║  72dccb52a0bd17f677400fa84db13a95312884b44f4414265b9fc4fac7d371882bf02da539a1a58b825f4d50a9df106585494dbfe88726534a7b421950e59b97
║  bcbde703ca3a19dfbd7dd614789176cdd90597ac16104fcd04542c3ea77dc89127e64c73379e2d326af71ef179434feb9124b3875fc65106ed5456f7578e3159
║  5f93120775d12396ef21ac856ce978cc24817ad55df0d25debacdc9c89d263a200686eb776a372d62bea1367d9479c7c94b2ca2271960f0afff00b6ee60b87c7
║  a4bf2a0a829f395ecc1b56333e1448475d5007d445d55c0b5f75ddf1e59caeef38beb12d3322b10173d00555066abd90011d7b8d7b99bd0620d4380e2c905f58
║  424dfbb0e5d8fdfec03856de74c3563af0b266359d11f5d7ddb85d3edf3d5382fbbd2eb605eb28c87fac652d57872a17a7a9ea2e9602bf1198035ea2f9448380
║  47ec5677e6498db43c7ff412453577704168e8fe3935b71dce0765cae53b6820423ca406d992a8766f44db718d44ac781bf212bab0c8ff3f62b9a792b63999aa
║  d81ac646dd61276d4e1164c43530e46412ebb8e6e7ae6079c593984674ac2726c6647bcf84936e140abe895698573bb68e1e6e9427f80039d8896442073b0e7f
║  cdf0ebf24ac92237af01d17b93749fc85ac5386d2ab97287d4ba77e5f6a199331f58ed2aa54e81f2e09a0073cff2eb6e85ae90c5ae05c4238fc554a626113d16
║  3469311ce17786d0a1add891941243242ef038c44888f3fdf8edbcf8e78e879a11468916e04fe588c74ddeebc27c1b594d3f5a68b4d26253dedb472ba1df0645
║  38e0583755083ac3988a63e7da2e4033764c7d1e0a60f99abc64a4a5d9ccd27049c6dfdd5c36c534757823f0625b0f8205a2d74df0c39d2ab5b54b27857c07ba
║  5ad31c5c8081c4d7226728dd7522604812b09b6b98e380102e7c42d592ea9e3716c17bd0116605683f26ce2b9b9a61bd5e801f2bfecf665666fbec2a63113d4d
║  bd138e80011f99c677259a7b8a4b7cd24fc3a84cd5e681bd49700b35a758d398d87569216a5ed87991fd0b891a1ee5b54b229d78ae596d898c8db184c80ba0a1
║  554a176b07f89dbf1327447ca06ca73d103ba30540b61a4c2c55632e0168e1c7e77d2f531c1772947d723e8dc03ebaa28644abe214f06e3644f46bb658d2fd48
║  2dd26fca02903fa90ec1f2244748134985810fcad95230a8555541cc9e47c482a8c651626628cda9949507ac0178c62c008a43914acfa7db9e89db2dbf44cbda
║  56bdab75227bd9f23d5d0140761fede769619ab7d293139a10e19eb1058fbadcad267213ad4d0698560ebdfc6201fd53cd96ba18b1c4b809d93f91c360d21711
║  18c290e6e2cf432a6719150986d952be84e5577118157fdf5704d575a38d4bd4fe7eb9f20f77745b6f77698f8d43d97ac1868f84037f5fe743ca23a2b18a716a
║  2cd0a931361e929bb59a2e3fbbaa75f0bd253ef5a0cfd59ef4fe0171651389f6dafcc247dc9a31a256be5568c5bdb72f160cec73b624b30aad461108fa3d916b
║  3d2c7bfbe2b16da8ace5a1d1c33ecb7aad76fd3f4d157301e70b9366992fe6b82b08f7d008eb88d4555f922180bc774b84e730b137fa3ffe27cd66299232965a
║  c969de1be5b9397675efd653bcf348a9b81aabe52c4abd942173215962cd2d55e9c4a5fe7ffd301020ca075363856905f719b244056194c3609bd6089897e430
║  93a2a08f4a70adc9ab0cdb99d0189081129db636e7854529fb631951d6b1c24524a2d7277c64611c6bbd9d8cf63bd480840bb03fd5740716c7a40032a44fda7c
║  d743fc31fd0b66e2231f95f75a9150d92f8326f25e5b43ae10a792370ec327719dd09e3e819fd89049682179b878a1ebcb77fd311296d2200d3c419d6c4f648e
║  3c2a372b7e2ef062b87fafab3a3b36ee30f372962b67d427813c97241f1a9356e4f652af98b05588ac222b307b1e44b11d3a83dfcb510bf37b5285bc6f1ea314
║  48651a9ba946187a6dc3c4cf2934e43f41b4972262b33ca71ed3312e7e170cf61fb71218e9ae708a4aba7864aefa1fb829f1d04e57261d39ffd9690a11797180
║  1cab63a1381bf7bf23687319396f5a516344e5494aab11bdfb51c53a7df7e861c5c4e71cb2d8285116484390a1f7541df6dd1b01fffe7512886c6036625726f1
║  24c20007af58787c7e34dd0258cc09ff0bd23987cedd20688677964ddda667c64ab0f99dc6675570fec59c9dd8e056782f42e202ba5b9900466a357dd9cadeb8
║  4086bf52dda9258da6c94ba52d9ac64abe3c984fbf31d57a5266cff1862a7a8f4a893a8d8a4231fcabbc7ba1ce47acd8beb85ec381696c70273dc67be844b1f3
║  000dc3ff006a18b0c7cd9d9648b8b9b25ee5b46c0dad7aba437867687680e1f8d5293052e552e9a9abeee4b0ac88d18487500b27ca4c2ef8047de6dbfa93596b
║  c50682120ab3352e50c42abc716d658918b64add4c3042978320639ef262830968d52dc2673292f90ca39dcf19bdb9c662e3d6346456a577aac3800b8e8b7899
║  e871f60d1cec48bbb2138cc45ca0349c20c0a63a4d741af3a1f5603e9035409c86658b1b9ab0e4cfe9c76cc2412c5c0d7843c43c49c6a271fb4c1465854e3e16
║  cb35bfc99261f07f899e9799098cb0573a41763718b1576fc2346561a4016178eaef85d25fdf6071b7e494f08707d153aa4996494fa485178753d960b340fc18
║  6e300eb2261b7984abdc7fc908f1d01eff440963a9f507fc2861f093b20331255c76d54f82a488e60922db57204eef26e55e582a653b936c394211f3969e9498
║  82627b552f20b3d282c3070f858f2e790e9da3027f078b21667a0a6c246531a45c9cde2e7c47179693a259dbc4985bd05165bec09539379f2114dc05beac2d9f
║  d469696cb27f8ce095688c11d3c2872188bfdc888570515c19972f3cb30d9418594b3f70d001ea6459ee30c11578c3c73ef6aaf0fee536a808a5c9fe40647411
║  5f967149d8e6e6944135b29665fe644f20422f0596aadf28ed4bae2d925d5653f36598b0ea053c5a3fd61a1ae32b449bf8a83c7f4c92e31502095128df1c93de
║  008c4c1e5e38a37f3769710eb480ba1b58383b94c51b2988a61c82289d38eb82bb07a0f1dc4626303dc0e2186801ad739899d7d7cfad6bfc3ebffd0d457ac5f3
║  0ee352f03cde57689ccd7dc044729c63ddb006571260a39cca58ceec152af8a70ade3217687bb88ef6c1df685ef3b926fcd8734e03cbaeb8a1602e82ff4442c8
║  daeda12b40215d269ef49a28e5774dd518be84e921f7e1feafb6ef3df08e7811bb34d0f123aeaffec5d23f34ed171372e5f56e992c130d024131f6f7ab1f0a4f
║  439de4b51b70ff3804e2fab080901e2420795cb790c3ec3eb4ada39444c72a8017e197610562647c535709e92daa23e34d9c63d4765dc4b656d6395427dda044
║  5b6d4e3b91db6cbbbf7861a79f74481610e4253da524ca4198c0d9eafdf0ee3a520484a3c89fbdf3a50d69bee3ab5526ff641cd8038a8d15d12d3f02aca611ce
║  eb7f98e9abedc162a947fb1dd82ea03b88d767e91660dddc5a0f221b68558d15d8c846c73b36d546f9f8c1f40bcd0b5b5b9ebf844a8d77eecc829211e7a896e1
║  0ae078aa21214980ae8da7a4824d8293aada9de557b20f35ead95cfe4ab74d2d293075d295f2bbbddb9b3be81e8c4a3b096d7844c18f7bb68b2865a77778b03c
║  da901581ce47944aef37ae34cfcac6ae51e369c4e0b5717a8861daea707c08e2fc974cdb9b1a71e0315ba949ab6ebc665ea622759433a834cef437c842680658
║  34919d7b0c1362e1e85c0db50dfd89f6cc8f848ea4a2f74edaa96ed07a711bf9f44dd7118046ae8e0ac9c2ed842271aebfc9c535296cde5bf245a990d550a517
║  1347aeb4ec2b746e43b0917a834e73b060745a996b19625897ac43ea224d2fbf5ff4392a26ea8e24c68e945dfcb0aa8c8908bf465aebe67918c56d886faecabd
║  da493c6a4068f43303c570f0b564b6281986e5fd623b315d1c2df2771725052e8a73ba2a4ad37a5ef127cfde1bc6e1a79969e1a75bd66ac3065fcd66fa0cbaf5
║  6635d9e67e1a0ff8e8754febf9b544fb10a63e99ace229442b4485905c4883826dce5b8428123a6c29409c7b210f19714a1c4b9ed2d9f25a15eea158a7f84784
║  73375e97df6475272a9c52fd469c86c5972ab8602d2041f7066a80ec9939a8955366ea4cf7a3c5551e6316f52c09d81d2bc86bf1d936c9c726533444a033ad1a
║  76aaf82f5a17efaec12fa2b67dc226287ff7fae6c9e05bc8a9ab7ad26bd7889293902ad3d4e3a327c0fc543c13dc220cc6d3daad460d9734433b4ae5b72a11db
║  4b7a607386336a34e88740423a5bc9bbbd77773a0f2e36b9a8bd95ef908477b79707d9afa42d10ecf13075f368ae2046c5fc4cd6f4c488b42c2ad22ae75a77bf
║  cfff0bbda78070bac7b4776c29428fb47e158555382848f0b95b8f4a2e18ddc5d90d7a3f67f733a8caf90f700a172427da6a8ba418d90b2214cbd6ac1819f99f
║  10215486c8cbfc0523476e7391c54356587e94d8f0fb061b3c48495f8cb6bddcf0163d718f0c0d588bbdd7dbdfee1179a6eceff418222a4954679db0b8df0000
║  0000000000000000000000070e1621252e343e
╚═══ 1 ═══╝
*)
