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
