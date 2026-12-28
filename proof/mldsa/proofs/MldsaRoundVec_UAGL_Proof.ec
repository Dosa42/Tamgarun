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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a120efd16a29d3d9f394ab6ee900d845f3cfe6c8eac612d81681f1c6ad55801af5533a89ab938584ce28434f32d9dfb38c39e4490391b2e138874a13a287aa0e
║
║  bc921d9fefb916b2eda8b08110d2758095d8193ad4a83e63d8b847fb24cdfbd5ef441db4489d850ad9c3a24c32543beda885bee8e4a80503a8283e3a2c558c47
║  cd3c9b24d94a14cea2861b0545cb4905cd0247e7349abf3d3285e4acf357e8fee560342200f45fd0d5c456e34d3787e903fb6a26fcafcd6f489eab1eb67882c1
║  d456884f3beb0e98299a853cc67bbf9b8b0f6709533ab21ed65cbda1f3c1d02a94a12e97389201730462f161032c402c9baacaa68ea1f5468030ba8f6b896374
║  10722960558485e2f79225b7fabfc8d5b91d37bb2f787dcce0ccc73b9af3b3e8d2f85af801865066c424f80049f033207cd1d9c6554d7562923d62270c6eb8bb
║  c69ee9de7e2bb9cc57614272c15f15a749a54e91f4bd4e0c27a593817e8fd0f7b18678ba90afe15242ce1977325c43b266b67f14773af2a3bc7ba7c91c18f9d7
║  468774072af57b6cd7ee4bb0273a48f65cbb6b36cd462ad610e0afcff82ff3ecdf18827f18bcc375a2b2b78a1e222b5fb423e545e6c6e9eada23cd394ad08fd2
║  2f91c512f816880fc6d22a360668233495809f20a447771c93575c9bfc46533fa56da9b663553da432f7db5d7d2c2c8b78e8951c1d8506c36b09bc5f5fe7f508
║  d37bf1f649ccfd6287d3ee8ac564dcc1cd34c1aad39d7994f88a49d7de9f47d0e0c798ece8e0086e4251249415f32be520b140f068b2ebd81f1a6a61304ae5a7
║  fb11d211fdb81e32b305fcf0f1eb93f83c063e9c0bbae9a5d3438273a0b260aa2d27c610262f9cafdc34d0de3a3bbb7203905bdbda450d560bed00c69d6ad251
║  5967359a14c49df9d098df4bd333d40c0d75caf2fae7ac57c8f1fc3ddc1c2b86871d42b641ecc5f750efeef1c71e925a2bcbfc90d622e22abe0decd866efa55c
║  df8a9c05ebda89c2009084f9cd13eb5dc71e52bf4679700c2dd0a35e18f4b366193ea1799829e96105f4dfe81eecd731cfab3cdb16fd71a962f4b0382d49e414
║  b86d33a1608fc516af218297d4609501b942ed512ba06a55864b63a46817b7940d1d435f8123feb43b77ad89698760c459b80db57d37ff2010cc6738c98234ac
║  1a2aaa738ed66bbf203d4db6693143b072e012050413574440f5d7fcee5622161b67baf1a1cf22124699fd0f5b30e4f0317d2aca8c864b137feb530ceffdd85f
║  cbd216957c4d443cbedaff6478f95f312a20bea7fd9b3c393e4c0c1bf2f19abc6ef65e612829299ce651e25e56bdcd5267d1340cb38d72c66e86da2e67c0c6b6
║  da5ba55186b751b15abad8b4edda591b178c262e2d2befba0be50b2124ec3d2e83ea63724f1f29406e221f70bb306cc43302f7d003b0bb5bc37a4197664013c2
║  0fc8e7b59ab461ceb4c3bac869701e76d15b62a77ed0c8bc09eb4a808dcb34b403e56ad8e3990a962898c2510b7f175166e26773bb1784e790fc213fc049d593
║  3a1c5754c1a16ff9afc5a769279949defeda533bef9df33e62eb46374696a1d3411957be5c4cf640f7b46d8b812b85b5c034fee244c9a9c3c1832bb27227dfd3
║  3d249ad0d6a994cd96a0c4140a0fa01b8a57ee1f77cb6c7dbba4e9f9988e4c9f7015ddb7e1e74b10933e2df3445dbd8f7678b2eb7a812dbd806eceaf31ed6551
║  d1f512b4e6c6a886d2aafecd37916643efd2106005809953a66668992c1365f3dce25b77dc5643aafcb2f2dc96c6c41db31e576f9e9b7f0c45454188890cdc20
║  d9d66e41aaa741fffa5be67776bf61e8844963d38b26c618f48b85f25e3b0cf1603324f1e4a35318410b11ee3dff928e3b3b704f05dbed62ae2bb025b4036fa8
║  e5a862da05d728f0e29cfa6279f751c7581c87b64ba92958eefb51f4189f52622d42cd798bc962350adcdcb1ba990686eb1c2d14eaecc70ecd0292b0c1d43494
║  62f3f753473f5d71ec88ddc9b2380131116563f3131f08a40ed4a7c202aadc95dedfe01a11efd34051065a2ec339b166d64c1bdfdfcf8f1af2a665a3597554b1
║  b2b6fe75e9928754a9fff46f1bacf523ac51e555f1de98ca200070fe24f4551b4c5fbb2d451688388727bdc1c06c2a21ebd8736b9c66d19de1e601201d84c7e4
║  f3001c419f649fcd675e02cc0b2873ceb088152c565d35be9616b3cb620e344ba721911837c3e94b9ebe5f6da5fee869ac0ea36a3315fbe1f861afbd75f15d99
║  86b0d697d1a6fb615b92c6bd971da013a1eb1b852b80a163c65659381cc9b072cfa46a9dc1a7c1f6d50d5ec53abbd6dfb06ec38c6f642d132267b443b46ae8ea
║  77dac0d8407b8f24c7c9e8f32c084b7df0c65acc8aa7bd8ebcbfe963dd03d95a690068738ecd1ab1864840e893557597b57a9988abae0461fe1f182ced75bf8d
║  177b61252430ada928d72418331f7270e2828a80ce8c94d0943cb108da12091297c3d166c0993ed590780724523b075cbec3a435c0036110140afd46fcb4a994
║  af6e5959a773ddb8273ad1e7660c585739a463a3622d01bcec4f51eed9b2112bce2ed1cfaec2a91fb7825b4c67b925dcec454de1433fadcbd1c78e5aa17d0c6d
║  c48435a9a11b974ca7a5547005a912809ad4ae834d1c1111a1120271be956f8d6d48f1c9019abdbbe863f7b3964aeeeae6fb6625fb920622c21adf2b50478bda
║  8e21f6febba0d6dfdc26def1bff3e68571db648a54c66ee253c2b9aee8b2bc69e80e42645857cb89f49aee717c36f53a1fc0d10fb602f9179c788fb88b2c4285
║  7860f1c5abf739f968ddabcf490ab2aa23f456f7bd6df55fb6fa7f8a6a5a40aaf2318d7ce6fc9e221c0cb82a088e613a2be0430af9a2a400cc1b51d19e1db49b
║  b272ad6c54394a0846f52c74431e6c136dd25a2ce5bd06c71d06bc9f917e8b72ff6b1d68746f8cf9156cd4b7e31e4478e095ac9fa3a32283b9ec0c5b8b08c9b9
║  058cce1357575c0e27497c3c5d4e19ea0b5f133106488c617e2e9b9e2bc1fa250b03511c99e61649dd600e546afeb4eb56b5ccc2c355cd4db8b6abe39dc5a770
║  c0b653a3f14a4e06f3977950c4df26a0eb2be8683a89b21ee81c8e7be8c0b920f0230b1259ca83104285e68ae375b227ab82b5d42f6b7161af589234a7d95931
║  2f4aefffa11795e2c8031d1598f7e369a2f63ad04727d05e6c71fa0ff289312a53855a5c0cb1bbbfb19be6d0eef3dcce5e3e14a1f772da354bb9ff71b358f2dc
║  92887c0d322221b801700611be68b994e4f9be411ae4eb991cbfd2eb19087fb3905598e4b34dc13c684f66d8560079d85a072ea0ced6031ca47d7806579f2610
║  ba6b82a9919167d9b8e3a900bb314924ae56212eeee02b8cd75b1a7f047086dd3695d0f97928b52009ca65a65558854f1a51c8af9a6f5cc8f34fcc6f7870cf83
║  35d69c377979527232b1070a5133bb1a20c306634daeaa4e12a86ebb483c79924329607507c537955d62d239c75fce2dc143e1d6e0c8a31866aa0f918e60aff2
║  ead879a7ced9eca5dc88a2fb3677c8be2380620dfb2298905c6c2b36c28a3c825c78a3f530ef804dc24be9335678e5301498c73da6fa3142f5f4d902300505fc
║  755838e7e35b415cdb0c528e0c09754d85bcdd5b4d8d77d3d35d9b8e4b1019feb5561a7173863c36ba43e18e08ba91bb179ec51d0a7ea5a8dd69c85d8e9482bb
║  9a9900d397babb06e93f69b8c26e630f1a8b3595dde39920120ffbf49d250d0d78308cfb424464b9786ad599679a09a06ae276ca9399b239f3978dc20391b143
║  dfca89dd0368004d00b70b1e67409d040275c6550b98da914648e5697e63bd69e3b3e00f96d839fdd3c0c6ff3fdafe8dc953e94e327e520fb88cb6e203abc1a2
║  63aa74894844f342b2507b1496521194a07fd9a30e959052e7d77264c3bbd9c4f013b8d73dac6ab5e86560532591569860bbf43ad4da3af6ce9c8ef2c7598b20
║  587473a36c5ee52feac285b213464aa538474e9bebb3feea5a1204aa26f429edc6e83645b3bafad8ca73138b260297cbff93602dc74f065f63967e2e94336f48
║  b9d6a51a525deeef562f19ca3ed988724372101d8469c4685ba8998e24bd1b8ba069f109b5c45a6b1458f201f0e433250ec2f63ef6ee456009fbb0c1be0f31c6
║  40b92960c980a4d01dfa99a606ca007feba1bed0bc50f5b6b0510e60b1625565e0039e61c8385abf51134ed848e9d43c0137cfeb2708aa6fc181ab423e0f0f72
║  35585d2de77ba74d13bc922669d75c64ef272d5baf4375cc5cada47329f09ce23b9e220dc1565e1d525539f244dfacd4eb255ef3bce322a97fc46908e50650cd
║  4f86cef9a44c50e7ed8753e98bba3bf8058739e2d6151bb824ef10a0487826575dd77bd38fab83b25b269377d0ef47351def331d89d392d907f1bd4dc12ca4fa
║  ec009f239e18415ba9f8fd7fdcc09fb0d76b8bf9dae12d7e958b65a98054fecd717915f069e9474c8e471af0cbc631c7d828529ff35a8e9b588f8e0f1c00d25a
║  157f4235c97dcb4ab1594790b2e9e6df23bd5ab2757df6465b58069597b3e263a17b911c8603e27efe6b3b5847c0566ca0eacb00d9927af9da8f4d50d925bba1
║  a762ed6f0466b8020f07d22ce6f1b0460cf864600e5a7591cca5caf2499db1b54aca452b3279b6564912604f6e640533d51afaba18785ed271c17186b3e05341
║  6dabf6c39d54e793bea20f7c391ff65be36d6d75d400f21533dfa54bede83dc628eec180bcedf952492f4dc7135f7783ec8bc647f591852dd434b6da85806941
║  5da584760d39bf6b2ca57ff548d049376448111eda696784dd0493ad064363a5ce39bd6a8d329708fbe05fc95e3a547fba872c5a76a0cb9d268e6c88698ba8c6
║  1d45dcc705901cb68a37eb65d2980e31a7e0f23824df7e85d3df5ea484a95abec5ea470a4d3fb533f69c704f3ba1815fe718a0e8f27d6628133b32745a979bac
║  83bfdcac149b305da26817d070cdeb21cd5182c49c473c4b2aac6d5f9dbb20a9192784580ff096042220a64c2125e492a4e171a87eae7de70205640edb2d8869
║  149e053f03884f40f7d89c066ac9fc1c4e366c84051ebde055af1653cce723065555483a125c5bc63490e2761e8101ec12fa727e93058029151073ebf1f7e694
║  5d5d97fb069dd90b12effa8aa73aa0ac484d3f412e75d7a69c919c056e346117b0794b878270958c948395b7a36ce3664eeb5154b45bc519787eece46bb81dd4
║  5f91ef259a7e5b7885e33a2cf08ea89fa98cb2b7acdc6919ce5ab73a3ade3dcd1a82fe167008163e8b2a2750505e68ad579298a2d7b5979a292c793b36eb545e
║  9ccb9d448f18d5a6f6484074d9476f6f65e4c9090997e6ba96acf3fba03c6b1be596055d6a0a01d22ea9c6c22817fc1523c91a84004cddb5438a2e0466c00dcf
║  98abc724b62badfe8dbb768f8ea9ce0dd535c01a67c638398c153f54d6d79e31f67d0556eb7fcb5a1bcab335dbc75a22fc766d93f54a7b10484bc39a87a525ec
║  a5e008f8a795877f7a5018962588f5a9adb7c54672ccff846c53bb4833ac9633c4530e423f253c3e9be990435f6c6793cda7dd67d89a3e55c8e18b49ffde92bb
║  dff3c6efa3529ea6ffcb9bca08d4da421a8646b1f226b6c3ed3166f88e1fddae71d88b12b9af12f23cefef7b3980da923789a9c9f030df14e8af30d63a5b9d27
║  fac2ad6f0d54253c48a6af450ea70b40c1268341f2863d61e5a4c16c30b829ab26e2fb318d784cdfbc1505687c4c73a61a7fccc34ab52b4af82defb7ed14539c
║  90b66f136bc609869839f647a03744a4483ea1f737b5136b99810d5e03d18bde685ea123754496b9957be0fc95af6621536254b0195f7735458acb734c17583d
║  f7f6f0c2226708186e90ce385b33ee52330a1908b76f1fce234128820332403d147219b75be4b972680b0af45794f38e2abd29b7df653b9eac0e8a506d6dcf3a
║  87ebe8a1b116fc40268bdb0a7b6e8d5170ec7f009c617cd1bba20202715d91e35355beccf46fbf767262043df3264b1dd62dad67218b6a0a55f9a87fcf65d47f
║  df8594854525939b077a38274560853553cebd41216194ced4a9755eda0b98974361a1a9d6665e0e97ef9a67d13b609662a3c706d7c59f857e4e6723e2f77126
║  5d1366a9f1d7b5d54b5e61130b8bd2e4e1e4e5582eb26a62dcdcaa95721d1d602965bffbb414a670d24973bcff48bc056d3a20ce725df117aa45051a8e5f082b
║  f2630f75f240f5434f63766833429a505ea0adb98c8ff1761e32a7bde73a93bdb0c1290ca6d74f33003078d6592748a0fbaa9d38fcb425f438e3d2e5ab6818d2
║  d48a1b0b87c598dd954221b2dc97a6572e19b729f6bd20d508323588ec5aa74f7c17d24e8a7dcc1d179002071b02e4ecbcb738751ec12260e5e0f3a4e72ee843
║  242a0c9e6582c78a1e2422ce890290fb8bcbe4ad2b25a591117a44c0625bab2fb340e4b086e6add6a36e9fa33eb0fa3c29fda85d2c14a1f24285226e3ef0914e
║  283c64b3dde4363b4b5d7e87dce9fe1b232487cf0f16273e8e9fadafc2cacbd4d930383f869bb4eafb06090d8a8c9eac03137ecc2c4977b3e4fc000000000000
║  0000000000000000000000060f14212930343a
╚═══ 1 ═══╝
*)
