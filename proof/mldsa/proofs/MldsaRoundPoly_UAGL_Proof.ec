(*
UAGL ─ MldsaRoundPoly_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* poly_power2round, poly_decompose, poly_make_hint, poly_use_hint and
   poly_chknorm of ML-DSA-87 and ML-DSA-65.

   arr           loop invariant for an output array: coefficients 0..n-1 are
                 written, the memory outside a region R is unchanged
   inv2, inv1    invariants of the loops with two and with one output array;
                 every procedure is one instance of them
   reps          an array represents a polynomial over Z_q within given bounds
   poly_*_87, poly_*_65   the results in the operators of FIPS 204, with memory
                 frame, array bounds and termination                          *)
require import AllCore IntDiv List StdOrder StdBigop.
(*---*) import IntOrder Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof.
require import MldsaPoly_UAGL_Proof MldsaRound_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* An output array inside a region R                                          *)

op outN (p n x : int) = p <= x < p + n.

op [opaque] arr (R : int -> bool) (r : int) (F : int -> W32.t) (m0 m : global_mem_t) (n : int) =
     (forall x, outN r 1024 x => R x)
  /\ (forall x, !R x => m.[x] = m0.[x])
  /\ (forall j, 0 <= j < n => cf m r j = F j)
  /\ (forall j, n <= j < 256 => cf m r j = cf m0 r j).

(* m' differs from m only in S                                                *)
op chg (S : int -> bool) (m m' : global_mem_t) = forall x, !S x => m'.[x] = m.[x].

lemma cf_chg S m m' a j :
  chg S m m' => 0 <= j < 256 => (forall x, outN a 1024 x => !S x) => cf m' a j = cf m a j.
proof.
move=> h hj hd; rewrite /cf; apply W4u8.wordP => i hi.
by rewrite !loadW32_bits8 // /loadW8 h //; apply hd; rewrite /outN /#.
qed.

lemma arr0 R r F m0 : (forall x, outN r 1024 x => R x) => arr R r F m0 m0 0.
proof. by rewrite /arr => h; do! split => // /#. qed.

lemma arr_rd R r F m0 m n a :
  arr R r F m0 m n => 0 <= n < 256 => (a = r \/ forall x, outN a 1024 x => !R x) =>
  cf m a n = cf m0 a n.
proof.
rewrite /arr => [#] _ hf _ h3 hn [->> | hd]; first by apply h3; smt().
by apply (cf_chg R).
qed.

lemma arr_chg R r F m0 m m' n S :
  arr R r F m0 m n => 0 <= n <= 256 => chg S m m' =>
  (forall x, S x => R x) => (forall x, outN r 1024 x => !S x) => arr R r F m0 m' n.
proof.
rewrite /arr => [#] h0 hf h1 h2 hn hc hS hd; do! split => //.
+ by move=> x hx; rewrite hc 1:/# hf.
+ by move=> j hj; rewrite (cf_chg S m) // 1:/# h1.
by move=> j hj; rewrite (cf_chg S m) // 1:/# h2.
qed.

lemma arrS R r F m0 m n :
  arr R r F m0 m n => 0 <= n < 256 => arr R r F m0 (storeW32 m (r + 4 * n) (F n)) (n + 1).
proof.
rewrite /arr => [#] h0 hf h1 h2 hn; do! split => //.
+ move=> x hx; rewrite get_storeW32E hf //; have := h0 x; rewrite /outN; smt().
+ move=> j hj; rewrite (cf_store _ r r 1 n j) 1..3:/# /=.
  by case: (j = n) => [->> // | hne]; apply h1; smt().
move=> j hj; rewrite (cf_store _ r r 1 n j) 1..3:/# /=.
by rewrite ifF 1:/# h2 /#.
qed.

lemma arr_end R r F m0 m n :
  arr R r F m0 m n => 256 <= n => coefs_at m r = Array256.init F /\ chg R m0 m.
proof.
rewrite /arr => [#] h0 hf h1 _ hn; split; last by exact hf.
apply Array256.tP => j hj; rewrite /coefs_at !Array256.initiE //= -/(cf m r j).
by apply h1; smt().
qed.

lemma chg_store m a w : chg (outN a 4) m (storeW32 m a w).
proof. by move=> x hx; rewrite get_storeW32E ifF //; move: hx; rewrite /outN /#. qed.

lemma chg_frameN m m' p n : frameN m m' p n => chg (outN p n) m m'.
proof. by move=> h x hx; apply h. qed.

(* ------------------------------------------------------------------------- *)
(* poly_power2round                                                           *)

op hi2 (w : W32.t) : W32.t = W32.of_int (p2hi (W32.to_sint w)).
op lo2 (w : W32.t) : W32.t = W32.of_int (p2lo (W32.to_sint w)).

(* coefficients in [0, q)                                                     *)
op crng (A : wpoly) = forall i, 0 <= i < 256 => 0 <= W32.to_sint A.[i] < q.

(* two output arrays and the frame of n bytes below sp                        *)
op rg2 (a1 a0 s n x : int) = outN a1 1024 x \/ outN a0 1024 x \/ outN (s - n) n x.

(* an input that is the output r1 or r0, or shares no byte with the region    *)
op inp2 (a r1 r0 s n : int) =
  a = r1 \/ a = r0 \/ (disjN r1 1024 a 1024 /\ disjN r0 1024 a 1024 /\ disjN (s - n) n a 1024).

op out2 (r1 r0 s n : int) =
  disjN r1 1024 r0 1024 /\ disjN (s - n) n r1 1024 /\ disjN (s - n) n r0 1024.

lemma map_cf (f : W32.t -> W32.t) m a :
  Array256.init (fun j => f (cf m a j)) = Array256.map f (coefs_at m a).
proof. by apply Array256.tP => j hj; rewrite initiE // mapiE //= cf_coefs. qed.

lemma trunc_sext (w : W32.t) : u_trunc32 (u_sext32 w) = w.
proof. by rewrite /u_sext32 trunc_of sintK32. qed.

(* one pass of a loop that calls f(&t0, &t1, ...) with t1, t0 at p1, p0 in the
   frame and then stores t1 and t0 in the two output arrays                   *)
lemma step2 (r1 r0 s : int) (F1 F0 : int -> W32.t) m0 m n (p1 p0 : W64.t) v1 v0 :
  out2 r1 r0 s 64 => 0 <= n < 256 => to_uint p1 = s - 32 => to_uint p0 = s - 24 =>
  arr (rg2 r1 r0 s 64) r1 F1 m0 m n => arr (rg2 r1 r0 s 64) r0 F0 m0 m n =>
  F1 n = W32.of_int v1 => F0 n = W32.of_int v0 =>
  let M  = st2 m p1 p0 v1 v0 in
  let M1 = storeW32 M (r1 + 4 * n) (u_trunc32 (u_sext32 (loadW32 M (to_uint p1)))) in
  let M2 = storeW32 M1 (r0 + 4 * n) (u_trunc32 (u_sext32 (loadW32 M1 (to_uint p0)))) in
  arr (rg2 r1 r0 s 64) r1 F1 m0 M2 (n + 1) /\ arr (rg2 r1 r0 s 64) r0 F0 m0 M2 (n + 1).
proof.
rewrite /out2 => [#] d1 d2 d3 hn e1 e0 h1 h0 f1 f0 /=.
rewrite !trunc_sext (store_load32_neq (st2 m p1 p0 v1 v0) (r1 + 4 * n)) 1:/#.
rewrite st2_1 1:/# st2_0 -f1 -f0.
have hc: chg (outN (s - 64) 64) m (st2 m p1 p0 v1 v0).
+ by apply chg_frameN; apply st2_fr; smt().
have h1' := arr_chg _ _ _ _ _ _ _ _ h1 _ hc _ _; 1..3: smt().
have h0' := arr_chg _ _ _ _ _ _ _ _ h0 _ hc _ _; 1..3: smt().
have h1s := arrS _ _ _ _ _ _ h1' hn.
have hc1 := chg_store (st2 m p1 p0 v1 v0) (r1 + 4 * n) (F1 n).
have h0s := arr_chg _ _ _ _ _ _ _ _ h0' _ hc1 _ _; 1..3: smt().
have h0t := arrS _ _ _ _ _ _ h0s hn.
split; last by exact h0t.
have hc0 := chg_store (storeW32 (st2 m p1 p0 v1 v0) (r1 + 4 * n) (F1 n)) (r0 + 4 * n) (F0 n).
by apply (arr_chg _ _ _ _ _ _ _ _ h1s _ hc0 _ _); smt().
qed.

(* reading coefficient n of the input                                         *)
lemma inp2_rd a r1 r0 s k F1 F0 m0 m n :
  inp2 a r1 r0 s k => 0 <= n < 256 =>
  arr (rg2 r1 r0 s k) r1 F1 m0 m n => arr (rg2 r1 r0 s k) r0 F0 m0 m n =>
  loadW32 m (a + 4 * n) = cf m0 a n.
proof.
move=> hi hn h1 h0; rewrite -/(cf m a n).
move: hi; rewrite /inp2 => -[-> | [-> | hd]].
+ by apply (arr_rd _ _ _ _ _ _ _ h1).
+ by apply (arr_rd _ _ _ _ _ _ _ h0).
by apply (arr_rd _ _ _ _ _ _ _ h1) => //; right => x; smt().
qed.

(* the frame at entry: two zeroed slots                                       *)
lemma init2 r1 r0 s (F1 F0 : int -> W32.t) m0 x y w :
  64 <= s => s - 64 <= x => x + 8 <= s => s - 64 <= y => y + 8 <= s => out2 r1 r0 s 64 =>
  arr (rg2 r1 r0 s 64) r1 F1 m0 (storeW64 (storeW64 m0 x w) y w) 0 /\
  arr (rg2 r1 r0 s 64) r0 F0 m0 (storeW64 (storeW64 m0 x w) y w) 0.
proof.
move=> hs hx1 hx2 hy1 hy2; rewrite /out2 => [#] d1 d2 d3.
have h: chg (outN (s - 64) 64) m0 (storeW64 (storeW64 m0 x w) y w).
+ by apply chg_frameN; do 2!(apply frame_storeN64; 2,3: smt()).
by split; apply (arr_chg _ _ _ _ m0 _ _ (outN (s - 64) 64)) => //; 1,4: apply arr0; smt().
qed.

op [opaque] pre2 (a1 a0 a s : W64.t) (m : global_mem_t) =
     okp a1 /\ okp a0 /\ okp a /\ 64 <= to_uint s
  /\ out2 (to_uint a1) (to_uint a0) (to_uint s) 64
  /\ inp2 (to_uint a) (to_uint a1) (to_uint a0) (to_uint s) 64
  /\ crng (coefs_at m (to_uint a)).

op [opaque] inv2 (f1 f0 : W32.t -> W32.t) (a1 a0 a s : W64.t) (m0 m : global_mem_t) (i : W64.t) =
     pre2 a1 a0 a s m0 /\ 0 <= to_uint i <= 256
  /\ arr (rg2 (to_uint a1) (to_uint a0) (to_uint s) 64) (to_uint a1)
         (fun j => f1 (cf m0 (to_uint a) j)) m0 m (to_uint i)
  /\ arr (rg2 (to_uint a1) (to_uint a0) (to_uint s) 64) (to_uint a0)
         (fun j => f0 (cf m0 (to_uint a) j)) m0 m (to_uint i).

lemma inv2_0 f1 f0 a1 a0 a s m0 :
  pre2 a1 a0 a s m0 =>
  inv2 f1 f0 a1 a0 a s m0
    (storeW64 (storeW64 m0 (to_uint (u_frame (u_sub s (W64.of_int 64)) 32)) W64.zero)
       (to_uint (u_frame (u_sub s (W64.of_int 64)) 40)) W64.zero) W64.zero.
proof.
rewrite /inv2 => hp; split; first by exact hp.
move: hp; rewrite /pre2 => [#] h1 h0 ha hsp d hi hA /=.
have e1 := frame_o s 64 32 hsp _ => //; have e0 := frame_o s 64 40 hsp _ => //.
by apply (init2 (to_uint a1) (to_uint a0) (to_uint s)); smt().
qed.

lemma inv2_rd f1 f0 a1 a0 a s m0 m i :
  inv2 f1 f0 a1 a0 a s m0 m i => u_lt i (W64.of_int 256) =>
     0 <= to_uint i < 256
  /\ loadW32 m (u_addr32 a i) = cf m0 (to_uint a) (to_uint i)
  /\ 0 <= W32.to_sint (cf m0 (to_uint a) (to_uint i)) < q.
proof.
rewrite /inv2 /pre2 => [#] h1 h0 ha hsp d hi hA hi0 hi1 hv1 hv0 hlt.
have [_ [rlt [_ ra]]] := cnt i _; 1: smt().
move: hlt; rewrite rlt => hn; rewrite ra // (inp2_rd _ _ _ _ _ _ _ _ _ _ hi _ hv1 hv0) 1:/#.
have := hA (to_uint i) _; 1: smt().
by rewrite -cf_coefs 1:/# /#.
qed.

lemma inv2_S f1 f0 a1 a0 a s m0 m i v1 v0 :
  inv2 f1 f0 a1 a0 a s m0 m i => u_lt i (W64.of_int 256) =>
  f1 (cf m0 (to_uint a) (to_uint i)) = W32.of_int v1 =>
  f0 (cf m0 (to_uint a) (to_uint i)) = W32.of_int v0 =>
  let p1 = u_frame (u_sub s (W64.of_int 64)) 32 in
  let p0 = u_frame (u_sub s (W64.of_int 64)) 40 in
  let M  = st2 m p1 p0 v1 v0 in
  let M1 = storeW32 M (u_addr32 a1 i) (u_trunc32 (u_sext32 (loadW32 M (to_uint p1)))) in
  let M2 = storeW32 M1 (u_addr32 a0 i) (u_trunc32 (u_sext32 (loadW32 M1 (to_uint p0)))) in
  inv2 f1 f0 a1 a0 a s m0 M2 (u_add i W64.one).
proof.
rewrite /inv2 => [#] hp hi0 hi1 hv1 hv0 hlt e1 e0 /=; rewrite hp /=.
move: hp; rewrite /pre2 => [#] h1 h0 ha hsp d hi hA.
have [_ [rlt [rs ra]]] := cnt i _; 1: smt().
move: hlt; rewrite rlt => hn; rewrite rs !ra //; split; first by smt().
have o1 := frame_o s 64 32 hsp _ => //; have o0 := frame_o s 64 40 hsp _ => //.
by have := step2 _ _ (to_uint s) _ _ _ _ _ (u_frame (u_sub s (W64.of_int 64)) 32)
     (u_frame (u_sub s (W64.of_int 64)) 40) v1 v0 d _ _ _ hv1 hv0 e1 e0; smt().
qed.

lemma inv2_end f1 f0 a1 a0 a s m0 m i :
  inv2 f1 f0 a1 a0 a s m0 m i => !u_lt i (W64.of_int 256) =>
     coefs_at m (to_uint a1) = Array256.map f1 (coefs_at m0 (to_uint a))
  /\ coefs_at m (to_uint a0) = Array256.map f0 (coefs_at m0 (to_uint a))
  /\ chg (rg2 (to_uint a1) (to_uint a0) (to_uint s) 64) m0 m.
proof.
rewrite /inv2 => [#] _ hi0 hi1 hv1 hv0 hn; have [_ [rlt _]] := cnt i _; 1: smt().
have [-> hf] := arr_end _ _ _ _ _ _ hv1 _; 1: smt().
have [-> _] := arr_end _ _ _ _ _ _ hv0 _; 1: smt().
by rewrite !map_cf.
qed.

lemma sp_back (s : W64.t) (n : int) : u_add (u_sub s (W64.of_int n)) (W64.of_int n) = s.
proof. by rewrite /u_add /u_sub; ring. qed.

hoare poly_power2round_h (_a1 _a0 _a _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_power2round :
    v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    pre2 _a1 _a0 _a _sp _m /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _a1) = Array256.map hi2 (coefs_at _m (to_uint _a)) /\
    coefs_at Glob.mem (to_uint _a0) = Array256.map lo2 (coefs_at _m (to_uint _a)) /\
    chg (rg2 (to_uint _a1) (to_uint _a0) (to_uint _sp) 64) _m Glob.mem /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ v_fp = u_sub _sp (W64.of_int 64) /\ UGhost.safe /\
       inv2 hi2 lo2 _a1 _a0 _a _sp _m Glob.mem v_i).
- wp; ecall (power2round_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a v_i)))
                           (u_frame v_fp 40) (u_frame v_fp 32) Glob.mem).
  auto => /> &hr hs hinv hlt.
  have [hn [-> hw]] := inv2_rd _ _ _ _ _ _ _ _ _ hinv hlt.
  split; first by smt().
  move=> *; pose w := W32.to_sint (cf _m (to_uint _a) (to_uint v_i{hr})).
  by have /= := inv2_S _ _ _ _ _ _ _ _ _ (p2hi w) (p2lo w) hinv hlt _ _.
auto => /> &hr hp hs; split; first by apply inv2_0.
by move=> mem safe i hn _ hinv; have := inv2_end _ _ _ _ _ _ _ _ _ hinv hn; rewrite sp_back.
qed.

op hic (w : W32.t) : W32.t = W32.of_int (dhi (W32.to_sint w)).
op loc (w : W32.t) : W32.t = W32.of_int (dlo (W32.to_sint w)).

hoare poly_decompose_87_h (_a1 _a0 _a _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_decompose :
    v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    pre2 _a1 _a0 _a _sp _m /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _a1) = Array256.map hic (coefs_at _m (to_uint _a)) /\
    coefs_at Glob.mem (to_uint _a0) = Array256.map loc (coefs_at _m (to_uint _a)) /\
    chg (rg2 (to_uint _a1) (to_uint _a0) (to_uint _sp) 64) _m Glob.mem /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ v_fp = u_sub _sp (W64.of_int 64) /\ UGhost.safe /\
       inv2 hic loc _a1 _a0 _a _sp _m Glob.mem v_i).
- wp; ecall (decompose_87_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a v_i)))
                            (u_frame v_fp 40) (u_frame v_fp 32) Glob.mem).
  auto => /> &hr hs hinv hlt.
  have [hn [-> hw]] := inv2_rd _ _ _ _ _ _ _ _ _ hinv hlt.
  split; first by smt().
  move=> *; pose w := W32.to_sint (cf _m (to_uint _a) (to_uint v_i{hr})).
  by have /= := inv2_S _ _ _ _ _ _ _ _ _ (dhi w) (dlo w) hinv hlt _ _.
auto => /> &hr hp hs; split; first by apply inv2_0.
by move=> mem safe i hn _ hinv; have := inv2_end _ _ _ _ _ _ _ _ _ hinv hn; rewrite sp_back.
qed.

hoare poly_decompose_65_h (_a1 _a0 _a _sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_poly_decompose :
    v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    pre2 _a1 _a0 _a _sp _m /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _a1) = Array256.map hic (coefs_at _m (to_uint _a)) /\
    coefs_at Glob.mem (to_uint _a0) = Array256.map loc (coefs_at _m (to_uint _a)) /\
    chg (rg2 (to_uint _a1) (to_uint _a0) (to_uint _sp) 64) _m Glob.mem /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ v_fp = u_sub _sp (W64.of_int 64) /\ UGhost.safe /\
       inv2 hic loc _a1 _a0 _a _sp _m Glob.mem v_i).
- wp; ecall (decompose_65_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a v_i)))
                            (u_frame v_fp 40) (u_frame v_fp 32) Glob.mem).
  auto => /> &hr hs hinv hlt.
  have [hn [-> hw]] := inv2_rd _ _ _ _ _ _ _ _ _ hinv hlt.
  split; first by smt().
  move=> *; pose w := W32.to_sint (cf _m (to_uint _a) (to_uint v_i{hr})).
  by have /= := inv2_S _ _ _ _ _ _ _ _ _ (dhi w) (dlo w) hinv hlt _ _.
auto => /> &hr hp hs; split; first by apply inv2_0.
by move=> mem safe i hn _ hinv; have := inv2_end _ _ _ _ _ _ _ _ _ hinv hn; rewrite sp_back.
qed.

lemma poly_power2round_ll : islossless UMldsa87.f_poly_power2round.
proof.
proc; wp; while true (256 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
move=> z; wp; call power2round_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 256) // hs /#.
qed.

lemma poly_decompose_87_ll : islossless UMldsa87.f_poly_decompose.
proof.
proc; wp; while true (256 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
move=> z; wp; call decompose_87_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 256) // hs /#.
qed.

lemma poly_decompose_65_ll : islossless UMldsa65.f_mldsa65_poly_decompose.
proof.
proc; wp; while true (256 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
move=> z; wp; call decompose_65_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 256) // hs /#.
qed.

(* ------------------------------------------------------------------------- *)
(* One output array r, inputs a and b, k bytes of frame (caller and callee)   *)

op rg1 (r s k x : int) = outN r 1024 x \/ outN (s - k) k x.
op inp1 (a r s k : int) = a = r \/ (disjN r 1024 a 1024 /\ disjN (s - k) k a 1024).

op [opaque] pre1 (k : int) (r a b s : W64.t) =
     64 <= k /\ okp r /\ okp a /\ okp b /\ k <= to_uint s
  /\ disjN (to_uint s - k) k (to_uint r) 1024
  /\ inp1 (to_uint a) (to_uint r) (to_uint s) k /\ inp1 (to_uint b) (to_uint r) (to_uint s) k.

op [opaque] inv1 (F : int -> W32.t) (k : int) (r a b s : W64.t) (m0 m : global_mem_t) (i : W64.t) =
     pre1 k r a b s /\ 0 <= to_uint i <= 256
  /\ arr (rg1 (to_uint r) (to_uint s) k) (to_uint r) F m0 m (to_uint i).

lemma inv1_0 F k r a b s m0 : pre1 k r a b s => inv1 F k r a b s m0 m0 W64.zero.
proof. by rewrite /inv1 => hp /=; split => //; apply arr0; smt(). qed.

lemma inp1_rd a r s k F m0 m n :
  inp1 a r s k => 0 <= n < 256 => arr (rg1 r s k) r F m0 m n => loadW32 m (a + 4 * n) = cf m0 a n.
proof.
move=> hi hn h1; rewrite -/(cf m a n).
move: hi; rewrite /inp1 => -[-> | hd]; first by apply (arr_rd _ _ _ _ _ _ _ h1).
by apply (arr_rd _ _ _ _ _ _ _ h1) => //; right => x; smt().
qed.

lemma inv1_rd F k r a b s m0 m i :
  inv1 F k r a b s m0 m i => u_lt i (W64.of_int 256) =>
     0 <= to_uint i < 256 /\ to_uint (u_add i W64.one) = to_uint i + 1
  /\ loadW32 m (u_addr32 a i) = cf m0 (to_uint a) (to_uint i)
  /\ loadW32 m (u_addr32 b i) = cf m0 (to_uint b) (to_uint i).
proof.
rewrite /inv1 /pre1 => [#] hk hr ha hb hsp d ia ib hi0 hi1 hv hlt.
have [_ [rlt [rs ra]]] := cnt i _; 1: smt().
move: hlt; rewrite rlt => hn; rewrite !ra // rs.
by rewrite (inp1_rd _ _ _ _ _ _ _ _ ia _ hv) 1:/# (inp1_rd _ _ _ _ _ _ _ _ ib _ hv) /#.
qed.

(* one pass: the callee changes its own l bytes of frame below s - 64, then
   coefficient i is stored                                                    *)
lemma inv1_S F l r a b s m0 m m' i w :
  inv1 F (64 + l) r a b s m0 m i => 0 <= l => u_lt i (W64.of_int 256) =>
  frameN m m' (to_uint (u_sub s (W64.of_int 64)) - l) l => F (to_uint i) = w =>
  inv1 F (64 + l) r a b s m0 (storeW32 m' (u_addr32 r i) w) (u_add i W64.one).
proof.
rewrite /inv1 => [#] hp hi0 hi1 hv hl hlt hf <-; rewrite hp /=.
move: hp; rewrite /pre1 => [#] hk hr ha hb hsp d ia ib.
have [_ [rlt [rs ra]]] := cnt i _; 1: smt().
move: hlt hf; rewrite rlt => hn; rewrite subc 1:/# => hf; rewrite rs ra //; split; first by smt().
have h' := arr_chg _ _ _ _ _ _ _ _ hv _ (chg_frameN _ _ _ _ hf) _ _; 1..3: smt().
by apply arrS => //; smt().
qed.

lemma inv1_end F k r a b s m0 m i :
  inv1 F k r a b s m0 m i => !u_lt i (W64.of_int 256) =>
  to_uint i = 256 /\ coefs_at m (to_uint r) = Array256.init F /\
  chg (rg1 (to_uint r) (to_uint s) k) m0 m.
proof.
rewrite /inv1 => [#] _ hi0 hi1 hv hn; have [_ [rlt _]] := cnt i _; 1: smt().
have [-> hf] := arr_end _ _ _ _ _ _ hv _; 1: smt().
by split => // /#.
qed.

lemma inv1_i F k r a b s m0 m i : inv1 F k r a b s m0 m i => 0 <= to_uint i /\ k <= to_uint s /\ 64 <= k.
proof. by rewrite /inv1 /pre1 => /> /#. qed.

(* ------------------------------------------------------------------------- *)
(* poly_make_hint: h[j] = MakeHint(a0[j], a1[j]); the result counts the ones  *)

op mhb (z r : W32.t) : int = b2i (mhi (W32.to_sint z) (W32.to_sint r)).
op mhs (m : global_mem_t) (a0 a1 n : int) : int =
  BIA.bigi predT (fun j => mhb (cf m a0 j) (cf m a1 j)) 0 n.

op hrng (m : global_mem_t) (a0 a1 : int) = forall j, 0 <= j < 256 =>
     rngz (W32.to_sint (cf m a0 j)) /\ rngd (W32.to_sint (cf m a1 j))
  /\ rngd (W32.to_sint (cf m a1 j) + W32.to_sint (cf m a0 j)).

lemma mhsS m a0 a1 n : 0 <= n => mhs m a0 a1 (n + 1) = mhs m a0 a1 n + mhb (cf m a0 n) (cf m a1 n).
proof. by move=> h; rewrite /mhs BIA.big_int_recr. qed.

lemma mhs0 m a0 a1 : mhs m a0 a1 0 = 0.
proof. by rewrite /mhs BIA.big_geq. qed.

hoare poly_make_hint_87_h (_h _a0 _a1 _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_make_hint :
    v_h = _h /\ v_a0 = _a0 /\ v_a1 = _a1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    pre1 128 _h _a0 _a1 _sp /\ hrng _m (to_uint _a0) (to_uint _a1) /\ UGhost.safe
    ==>
    res = W64.of_int (mhs _m (to_uint _a0) (to_uint _a1) 256) /\
    coefs_at Glob.mem (to_uint _h)
      = Array256.init (fun j => W32.of_int (mhb (cf _m (to_uint _a0) j) (cf _m (to_uint _a1) j))) /\
    chg (rg1 (to_uint _h) (to_uint _sp) 128) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_h = _h /\ v_a0 = _a0 /\ v_a1 = _a1 /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\
       hrng _m (to_uint _a0) (to_uint _a1) /\ UGhost.safe /\
       v_cnt = W64.of_int (mhs _m (to_uint _a0) (to_uint _a1) (to_uint v_i)) /\
       inv1 (fun j => W32.of_int (mhb (cf _m (to_uint _a0) j) (cf _m (to_uint _a1) j)))
            128 _h _a0 _a1 _sp _m Glob.mem v_i).
- wp; ecall (make_hint_87_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a0 v_i)))
                            (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a1 v_i))) UStack.v_sp Glob.mem).
  auto => /> &hr hr hs hinv hlt.
  have [hn [rs [-> ->]]] := inv1_rd _ _ _ _ _ _ _ _ _ hinv hlt.
  have [_ [hsp _]] := inv1_i _ _ _ _ _ _ _ _ _ hinv.
  have [hz [h1 h2]] := hr (to_uint v_i{hr}) _; 1: smt().
  split; first by rewrite /u_sext32 subc 1:/#; smt().
  move=> _ _ _ _ _ _ _ _ _ _ _ mem safe hf _; rewrite rs mhsS 1:/# trunc_of; split.
  + by rewrite /u_add W64.of_intD.
  by apply (inv1_S _ 64 _ _ _ _ _ _ _ _ _ hinv _ hlt hf).
auto => /> &hr hp hr hs; split; first by rewrite mhs0 /=; apply inv1_0.
by move=> mem safe i hn _ hinv; have [-> [-> hc]] := inv1_end _ _ _ _ _ _ _ _ _ hinv hn; rewrite sp_back.
qed.

hoare poly_make_hint_65_h (_h _a0 _a1 _sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_poly_make_hint :
    v_h = _h /\ v_a0 = _a0 /\ v_a1 = _a1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    pre1 128 _h _a0 _a1 _sp /\ hrng _m (to_uint _a0) (to_uint _a1) /\ UGhost.safe
    ==>
    res = W64.of_int (mhs _m (to_uint _a0) (to_uint _a1) 256) /\
    coefs_at Glob.mem (to_uint _h)
      = Array256.init (fun j => W32.of_int (mhb (cf _m (to_uint _a0) j) (cf _m (to_uint _a1) j))) /\
    chg (rg1 (to_uint _h) (to_uint _sp) 128) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_h = _h /\ v_a0 = _a0 /\ v_a1 = _a1 /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\
       hrng _m (to_uint _a0) (to_uint _a1) /\ UGhost.safe /\
       v_cnt = W64.of_int (mhs _m (to_uint _a0) (to_uint _a1) (to_uint v_i)) /\
       inv1 (fun j => W32.of_int (mhb (cf _m (to_uint _a0) j) (cf _m (to_uint _a1) j)))
            128 _h _a0 _a1 _sp _m Glob.mem v_i).
- wp; ecall (make_hint_65_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a0 v_i)))
                            (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a1 v_i))) UStack.v_sp Glob.mem).
  auto => /> &hr hr hs hinv hlt.
  have [hn [rs [-> ->]]] := inv1_rd _ _ _ _ _ _ _ _ _ hinv hlt.
  have [_ [hsp _]] := inv1_i _ _ _ _ _ _ _ _ _ hinv.
  have [hz [h1 h2]] := hr (to_uint v_i{hr}) _; 1: smt().
  split; first by rewrite /u_sext32 subc 1:/#; smt().
  move=> _ _ _ _ _ _ _ _ _ _ _ mem safe hf _; rewrite rs mhsS 1:/# trunc_of; split.
  + by rewrite /u_add W64.of_intD.
  by apply (inv1_S _ 64 _ _ _ _ _ _ _ _ _ hinv _ hlt hf).
auto => /> &hr hp hr hs; split; first by rewrite mhs0 /=; apply inv1_0.
by move=> mem safe i hn _ hinv; have [-> [-> hc]] := inv1_end _ _ _ _ _ _ _ _ _ hinv hn; rewrite sp_back.
qed.

(* ------------------------------------------------------------------------- *)
(* poly_use_hint: b[j] = UseHint(h[j], a[j])                                  *)

op uhc (a h : W32.t) : W32.t = W32.of_int (uhi (W32.to_sint a) (W32.to_sint h)).

op crngm (m : global_mem_t) (a : int) = forall j, 0 <= j < 256 => 0 <= W32.to_sint (cf m a j) < q.

lemma uhi_sext (a : int) (h : W32.t) : uhi a (to_uint (u_sext32 h)) = uhi a (W32.to_sint h).
proof.
have [e hb] := sext_sint h; rewrite /uhi.
suff ->: (to_uint (u_sext32 h) = 0) = (W32.to_sint h = 0) by done.
rewrite eq_iff -e; split => h0; last by rewrite -(sintK (u_sext32 h)) h0.
by rewrite W64.to_sintE /W64.smod h0.
qed.

hoare poly_use_hint_87_h (_b _a _h _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_poly_use_hint :
    v_b = _b /\ v_a = _a /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    pre1 112 _b _a _h _sp /\ crngm _m (to_uint _a) /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _b)
      = Array256.init (fun j => uhc (cf _m (to_uint _a) j) (cf _m (to_uint _h) j)) /\
    chg (rg1 (to_uint _b) (to_uint _sp) 112) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_b = _b /\ v_a = _a /\ v_h = _h /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\
       crngm _m (to_uint _a) /\ UGhost.safe /\
       inv1 (fun j => uhc (cf _m (to_uint _a) j) (cf _m (to_uint _h) j))
            112 _b _a _h _sp _m Glob.mem v_i).
- wp; ecall (use_hint_87_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a v_i)))
                           (u_sext32 (loadW32 Glob.mem (u_addr32 v_h v_i))) UStack.v_sp Glob.mem).
  auto => /> &hr hr hs hinv hlt.
  have [hn [rs [-> ->]]] := inv1_rd _ _ _ _ _ _ _ _ _ hinv hlt.
  have [_ [hsp _]] := inv1_i _ _ _ _ _ _ _ _ _ hinv.
  have hz := hr (to_uint v_i{hr}) _; 1: smt().
  split; first by rewrite subc 1:/#; smt().
  move=> _ _ _ _ _ _ mem safe hf _; rewrite trunc_sext trunc_of uhi_sext.
  by apply (inv1_S _ 48 _ _ _ _ _ _ _ _ _ hinv _ hlt hf).
auto => /> &hr hp hr hs; split; first by apply inv1_0.
by move=> mem safe i hn _ hinv; have [_ [-> hc]] := inv1_end _ _ _ _ _ _ _ _ _ hinv hn; rewrite sp_back.
qed.

hoare poly_use_hint_65_h (_b _a _h _sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_poly_use_hint :
    v_b = _b /\ v_a = _a /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
    pre1 112 _b _a _h _sp /\ crngm _m (to_uint _a) /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _b)
      = Array256.init (fun j => uhc (cf _m (to_uint _a) j) (cf _m (to_uint _h) j)) /\
    chg (rg1 (to_uint _b) (to_uint _sp) 112) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_b = _b /\ v_a = _a /\ v_h = _h /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\
       crngm _m (to_uint _a) /\ UGhost.safe /\
       inv1 (fun j => uhc (cf _m (to_uint _a) j) (cf _m (to_uint _h) j))
            112 _b _a _h _sp _m Glob.mem v_i).
- wp; ecall (use_hint_65_h (W32.to_sint (loadW32 Glob.mem (u_addr32 v_a v_i)))
                           (u_sext32 (loadW32 Glob.mem (u_addr32 v_h v_i))) UStack.v_sp Glob.mem).
  auto => /> &hr hr hs hinv hlt.
  have [hn [rs [-> ->]]] := inv1_rd _ _ _ _ _ _ _ _ _ hinv hlt.
  have [_ [hsp _]] := inv1_i _ _ _ _ _ _ _ _ _ hinv.
  have hz := hr (to_uint v_i{hr}) _; 1: smt().
  split; first by rewrite subc 1:/#; smt().
  move=> _ _ _ _ _ _ mem safe hf _; rewrite trunc_sext trunc_of uhi_sext.
  by apply (inv1_S _ 48 _ _ _ _ _ _ _ _ _ hinv _ hlt hf).
auto => /> &hr hp hr hs; split; first by apply inv1_0.
by move=> mem safe i hn _ hinv; have [_ [-> hc]] := inv1_end _ _ _ _ _ _ _ _ _ hinv hn; rewrite sp_back.
qed.

lemma poly_make_hint_87_ll : islossless UMldsa87.f_poly_make_hint.
proof.
proc; wp; while true (256 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
move=> z; wp; call make_hint_87_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 256) // hs /#.
qed.

lemma poly_make_hint_65_ll : islossless UMldsa65.f_mldsa65_poly_make_hint.
proof.
proc; wp; while true (256 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
move=> z; wp; call make_hint_65_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 256) // hs /#.
qed.

lemma poly_use_hint_87_ll : islossless UMldsa87.f_poly_use_hint.
proof.
proc; wp; while true (256 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
move=> z; wp; call use_hint_87_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 256) // hs /#.
qed.

lemma poly_use_hint_65_ll : islossless UMldsa65.f_mldsa65_poly_use_hint.
proof.
proc; wp; while true (256 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 256) // /#.
move=> z; wp; call use_hint_65_ll; auto => /> &hr h; have hs := sadd1 _ _ h.
by move: h; rewrite /u_lt (sint_small 256) // hs /#.
qed.

(* ------------------------------------------------------------------------- *)
(* poly_chknorm: 1 if B > (q - 1)/8 or some |a[j]| >= B, else 0               *)

op big1 (m : global_mem_t) (a b j : int) = b <= `|W32.to_sint (cf m a j)|.
op nrm (m : global_mem_t) (a b : int) : bool = 1047552 < b \/ exists j, 0 <= j < 256 /\ big1 m a b j.

(* t = v >> 31; v - (t & 2 v) = |v|                                           *)
lemma abs_w (w : W32.t) : -2147483647 <= W32.to_sint w =>
  let v = u_ldrsw (u_sext32 w) in
  u_ldrsw (u_sub v (u_and (u_ldrsw (u_sar v (W64.of_int 31))) (u_mul (W64.of_int 2) v)))
  = W64.of_int `|W32.to_sint w|.
proof.
move=> hw /=; have /= hb := W32.to_sint_cmp w; rewrite ldrsw_sext /u_sext32.
move: hw hb; move: (W32.to_sint w) => x hw hb.
rewrite sar_of //= 1:/# /u_and /u_mul /u_sub /=; case: (x < 0) => h.
+ have ->: x %/ 2147483648 = -1 by smt().
  rewrite (ldrsw_small (-1)) // W64.of_intN W64.minus_one W64.and1w /= ldrsw_small 1:/#.
  by congr; smt().
have ->: x %/ 2147483648 = 0 by smt().
by rewrite (ldrsw_small 0) // W64.and0w /= ldrsw_small 1:/#; congr; smt().
qed.

hoare poly_chknorm_h (_a : W64.t) (_b : int) (_m : global_mem_t) :
  UMldsa87.f_poly_chknorm :
    v_a = _a /\ v_B = W64.of_int _b /\ -2147483648 <= _b < 2147483648 /\ okp _a /\
    cbnd (coefs_at _m (to_uint _a)) 2147483647 /\ Glob.mem = _m /\ UGhost.safe
    ==> res = W64.of_int (b2i (nrm _m (to_uint _a) _b)) /\ Glob.mem = _m /\ UGhost.safe.
proof.
proc; sp; if.
+ auto => /> &hr h1 h2 h3 h4 hs; rewrite ldrsw_small // /u_gt !sint_small 1,2:/# => hb.
  by rewrite /nrm hb.
seq 1 : (Glob.mem = _m /\ UGhost.safe /\ _b <= 1047552 /\
         (b_done => v_ret = W64.one /\ exists j, 0 <= j < 256 /\ big1 _m (to_uint _a) _b j) /\
         (!b_done => forall j, 0 <= j < 256 => !big1 _m (to_uint _a) _b j)); last first.
+ auto => /> &hr hs hb h1 h2; case: (b_done{hr}) => hd.
  + have [-> [j [hj hj1]]] := h1 hd.
    by have ->: nrm _m (to_uint _a) _b by rewrite /nrm; right; exists j.
  have h := h2 hd.
  by have ->: !nrm _m (to_uint _a) _b by rewrite /nrm; smt().
while (v_a = _a /\ v_B = W64.of_int _b /\ -2147483648 <= _b <= 1047552 /\ okp _a /\
       cbnd (coefs_at _m (to_uint _a)) 2147483647 /\ Glob.mem = _m /\ UGhost.safe /\
       0 <= to_uint v_i <= 256 /\
       (b_done => v_ret = W64.one /\ exists j, 0 <= j < 256 /\ big1 _m (to_uint _a) _b j) /\
       (!b_done => forall j, 0 <= j < to_uint v_i => !big1 _m (to_uint _a) _b j)).
- auto => /> &hr h1 h2 h3 hA hs hi0 hi1 _ hlo hd; move: (hlo hd) => {hlo} hlo hlt.
  have [_ [rlt [rs ra]]] := cnt v_i{hr} _; 1: smt().
  move: hlt; rewrite rlt => hn; rewrite ra // -/(cf _m (to_uint _a) (to_uint v_i{hr})).
  have hc := hA (to_uint v_i{hr}) _; 1: smt().
  move: hc; rewrite -cf_coefs 1:/# => hc.
  have /= -> := abs_w (cf _m (to_uint _a) (to_uint v_i{hr})) _; 1: smt().
  rewrite (ldrsw_small _b) 1:/# /u_ge !sint_small 1,2:/# rs.
  split => hb; first by split; [smt() | exists (to_uint v_i{hr}); rewrite /big1 /#].
  split; first by smt().
  split; first by smt().
  by move=> j hj0 hj1; case: (j = to_uint v_i{hr}) => [-> | ne]; [rewrite /big1 | apply hlo; smt()].
auto => /> &hr h1 h2 h3 hA hs; rewrite ldrsw_small // /u_gt !sint_small 1,2:/# => hb.
split; first by smt().
move=> safe dn i r hn _ _ hi0 hi1 hd hnd hdn; have [_ [rlt _]] := cnt i _; 1: smt().
by move: hn; rewrite hdn rlt /= => hn j hj0 hj1; apply (hnd hdn); smt().
qed.

lemma poly_chknorm_ll : islossless UMldsa87.f_poly_chknorm.
proof.
proc; sp; if; first by auto.
wp; while true (256 - to_sint v_i + b2i (!b_done)); last first.
+ by auto => /> &hr _ d i; rewrite /u_lt (sint_small 256) // /#.
by move=> z; auto => /> &hr hd h; rewrite (sadd1 _ _ h); smt().
qed.

equiv poly_power2round_65 : UMldsa65.f_mldsa65_poly_power2round ~ UMldsa87.f_poly_power2round :
  ={arg, glob UGhost, Glob.mem, glob UStack} ==> ={res, glob UGhost, Glob.mem, glob UStack}.
proof.
proc; wp; while (={v_a1, v_a0, v_a, v_i, v_fp, UGhost.safe, Glob.mem}); last by auto.
by wp; call power2round_65; auto.
qed.

equiv poly_chknorm_65 : UMldsa65.f_mldsa65_poly_chknorm ~ UMldsa87.f_poly_chknorm :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
proc; sp; if => //; first by auto.
by wp; while (={v_a, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ (b_done{1} => ={v_ret})); auto => /> /#.
qed.

(* ------------------------------------------------------------------------- *)
(* The operators of FIPS 204                                                  *)

(* A represents p with coefficients in [lo, hi]                               *)
op reps (A : wpoly) (p : poly) (lo hi : int) =
  lifts_wpoly A = p /\ forall i, 0 <= i < 256 => lo <= W32.to_sint A.[i] <= hi.

lemma reps_map (f : W32.t -> W32.t) (g : int -> int) (h : coeff -> coeff) (A : wpoly) lo hi :
  crng A => -2147483648 <= lo => hi < 2147483648 =>
  (forall w, f w = W32.of_int (g (W32.to_sint w))) =>
  (forall x, 0 <= x < q => incoeff (g x) = h (incoeff x) /\ lo <= g x <= hi) =>
  reps (Array256.map f A) (Array256.init (fun i => h (lifts_wpoly A).[i])) lo hi.
proof.
move=> hA h1 h2 hf hg; have hs: forall i, 0 <= i < 256 =>
  W32.to_sint (Array256.map f A).[i] = g (W32.to_sint A.[i]) /\ lo <= g (W32.to_sint A.[i]) <= hi.
+ move=> i hi'; have [_ hb] := hg (W32.to_sint A.[i]) (hA i hi').
  by rewrite mapiE // hf W32.to_sintK_small //=; smt().
split; last by move=> i hi'; have [-> ?] := hs i hi'.
apply/Array256.ext_eq => i hi'; rewrite lifts_wpolyE // initiE //= lifts_wpolyE //.
by have [-> _] := hs i hi'; have [-> _] := hg (W32.to_sint A.[i]) (hA i hi').
qed.

lemma p2_lift (A : wpoly) : crng A =>
     reps (Array256.map hi2 A) (poly_Power2Round (lifts_wpoly A)).`1 0 1023
  /\ reps (Array256.map lo2 A) (poly_Power2Round (lifts_wpoly A)).`2 (-4095) 4096.
proof.
move=> hA; rewrite /poly_Power2Round /=; split.
+ apply (reps_map hi2 p2hi (fun c => (Power2Round c).`1)) => // x hx.
  by have [e hb] := p2_spec x hx; rewrite /= e /= /#.
apply (reps_map lo2 p2lo (fun c => (Power2Round c).`2)) => // x hx.
by have [e hb] := p2_spec x hx; rewrite /= e /= /#.
qed.

lemma dec_lift (A : wpoly) : crng A =>
     reps (Array256.map hic A) (MLDSA87.poly_HighBits (lifts_wpoly A)) 0 15
  /\ reps (Array256.map loc A) (MLDSA87.poly_LowBits (lifts_wpoly A)) (-261888) 261888.
proof.
move=> hA; rewrite /MLDSA87.poly_HighBits /MLDSA87.poly_LowBits; split.
+ apply (reps_map hic dhi (fun c => incoeff (MLDSA87.HighBits c))) => // x hx /=.
  by rewrite -dhi_spec 1:/#; smt(dhi_bnd).
apply (reps_map loc dlo (fun c => incoeff (MLDSA87.LowBits c))) => // x hx /=.
by rewrite -dlo_spec //; smt(dlo_bnd).
qed.

(* number of nonzero coefficients, as hint_weight in Spec/MLDSA.ec            *)
op weight (p : poly) : int = count (fun j => p.[j] <> Zq.zero) (iota_ 0 256).

lemma big_b2i (P : int -> bool) (n : int) : 0 <= n =>
  BIA.bigi predT (fun j => b2i (P j)) 0 n = count P (iota_ 0 n).
proof.
elim: n => [|n h0 ih]; first by rewrite BIA.big_geq // iota0.
by rewrite BIA.big_int_recr // ih iotaSr // -cats1 count_cat /=; smt().
qed.

lemma b2i_coeff (b : bool) : (incoeff (b2i b) <> Zq.zero) = b.
proof. by case: b => _ /=; rewrite /b2i /= -?incoeff1 -incoeff0 -eq_incoeff. qed.

(* the output arrays as functions of the input arrays                         *)
op mhp (A0 A1 : wpoly) : wpoly = Array256.init (fun t => W32.of_int (mhb A0.[t] A1.[t])).
op mhw (A0 A1 : wpoly) : int =
  count (fun t => mhi (W32.to_sint A0.[t]) (W32.to_sint A1.[t])) (iota_ 0 256).
op hrp (A0 A1 : wpoly) = forall j, 0 <= j < 256 =>
     rngz (W32.to_sint A0.[j]) /\ rngd (W32.to_sint A1.[j])
  /\ rngd (W32.to_sint A1.[j] + W32.to_sint A0.[j]).

lemma mhp_cf m a0 a1 :
  Array256.init (fun j => W32.of_int (mhb (cf m a0 j) (cf m a1 j))) = mhp (coefs_at m a0) (coefs_at m a1).
proof. by apply Array256.tP => j hj; rewrite /mhp !initiE //= !cf_coefs. qed.

lemma mhw_cf m a0 a1 : mhs m a0 a1 256 = mhw (coefs_at m a0) (coefs_at m a1).
proof.
rewrite /mhs /mhb big_b2i // /mhw; apply eq_in_count => j; rewrite mem_iota /= => hj.
by rewrite !cf_coefs /#.
qed.

lemma mhw_bnd A0 A1 : 0 <= mhw A0 A1 <= 256.
proof.
rewrite /mhw; split => [|_]; first by apply count_ge0.
by have := count_size (fun t => mhi (W32.to_sint A0.[t]) (W32.to_sint A1.[t])) (iota_ 0 256); rewrite size_iota.
qed.

lemma hrp_cf m a0 a1 : hrp (coefs_at m a0) (coefs_at m a1) => hrng m a0 a1.
proof. by move=> h j hj; have := h j hj; rewrite !cf_coefs. qed.

op uhp (A H : wpoly) : wpoly = Array256.init (fun t => uhc A.[t] H.[t]).

lemma uhp_cf m a h :
  Array256.init (fun j => uhc (cf m a j) (cf m h j)) = uhp (coefs_at m a) (coefs_at m h).
proof. by apply Array256.tP => j hj; rewrite /uhp !initiE //= !cf_coefs. qed.

lemma crng_cf m a : crng (coefs_at m a) => crngm m a.
proof. by move=> h j hj; have := h j hj; rewrite cf_coefs. qed.

lemma mhp_lift (A0 A1 : wpoly) : hrp A0 A1 =>
     reps (mhp A0 A1) (MLDSA87.poly_MakeHint (lifts_wpoly A0) (lifts_wpoly A1)) 0 1
  /\ mhw A0 A1 = weight (MLDSA87.poly_MakeHint (lifts_wpoly A0) (lifts_wpoly A1)).
proof.
move=> h; have hP: forall j, 0 <= j < 256 =>
  (MLDSA87.poly_MakeHint (lifts_wpoly A0) (lifts_wpoly A1)).[j] = incoeff (mhb A0.[j] A1.[j]).
+ move=> j hj; have [_ [h1 h2]] := h j hj.
  by rewrite /MLDSA87.poly_MakeHint initiE //= !lifts_wpolyE // -mhi_spec.
have hs: forall j, 0 <= j < 256 => W32.to_sint (mhp A0 A1).[j] = mhb A0.[j] A1.[j].
+ by move=> j hj; rewrite /mhp initiE //= W32.to_sintK_small /mhb /=; smt().
split; first split.
+ by apply/Array256.ext_eq => j hj; rewrite lifts_wpolyE // hs // hP.
+ by move=> j hj; rewrite hs // /mhb /#.
rewrite /mhw /weight; apply eq_in_count => j; rewrite mem_iota /= => hj.
by rewrite hP 1:/# /mhb b2i_coeff.
qed.

lemma uhp_lift (A H : wpoly) : crng A => cbnd H (q - 1) =>
  reps (uhp A H) (MLDSA87.poly_UseHint (lifts_wpoly H) (lifts_wpoly A)) 0 15.
proof.
move=> ha hh; have hs: forall j, 0 <= j < 256 =>
     W32.to_sint (uhp A H).[j] = uhi (W32.to_sint A.[j]) (W32.to_sint H.[j])
  /\ 0 <= uhi (W32.to_sint A.[j]) (W32.to_sint H.[j]) < 16.
+ move=> j hj; have [_ hb] := uhi_spec (W32.to_sint A.[j]) (W32.to_sint H.[j]) (ha j hj).
  by rewrite /uhp initiE //= /uhc W32.to_sintK_small /=; smt().
split; last by move=> j hj; have [-> ?] := hs j hj; smt().
apply/Array256.ext_eq => j hj; rewrite lifts_wpolyE //; have [-> _] := hs j hj.
rewrite /MLDSA87.poly_UseHint initiE //= !lifts_wpolyE //.
have [-> _] := uhi_spec (W32.to_sint A.[j]) (W32.to_sint H.[j]) (ha j hj).
by congr; have := hh j hj; rewrite -incoeff0 -eq_incoeff /=; smt().
qed.

lemma mkh_lift m a0 a1 : hrng m a0 a1 =>
  let P = MLDSA87.poly_MakeHint (lifts_wpoly (coefs_at m a0)) (lifts_wpoly (coefs_at m a1)) in
     reps (Array256.init (fun j => W32.of_int (mhb (cf m a0 j) (cf m a1 j)))) P 0 1
  /\ mhs m a0 a1 256 = weight P.
proof.
move=> h /=; rewrite mhp_cf mhw_cf; apply mhp_lift => j hj.
by have := h j hj; rewrite !cf_coefs.
qed.

lemma ush_lift m a h : crngm m a => cbnd (coefs_at m h) (q - 1) =>
  reps (Array256.init (fun j => uhc (cf m a j) (cf m h j)))
       (MLDSA87.poly_UseHint (lifts_wpoly (coefs_at m h)) (lifts_wpoly (coefs_at m a))) 0 15.
proof.
move=> ha hh; rewrite uhp_cf; apply uhp_lift => // j hj.
by have := ha j hj; rewrite cf_coefs.
qed.

(* |a[j]| <= 7332865 = q - (q - 1)/8 covers the outputs of reduce32 and caddq *)
lemma nrm_spec m a b : cbnd (coefs_at m a) 7332865 => b <= 1047552 =>
  nrm m a b = !infnorm_lt (lifts_wpoly (coefs_at m a)) b.
proof.
move=> hA hb; rewrite /nrm (_ : !(1047552 < b)) 1:/# /=.
have hj: forall j, 0 <= j < 256 => big1 m a b j <=> !(`|(lifts_wpoly (coefs_at m a)).[j]| < b).
+ move=> j hj; have := hA j hj; rewrite lifts_wpolyE // /big1 cf_coefs // => hc.
  move: hc; move: (W32.to_sint (coefs_at m a).[j]) => x hx.
  case: (`|x| <= 4190208) => hx2; first by rewrite abs_incoeff 1:/# /#.
  case: (0 < x) => hx3.
  + by rewrite (_ : x = (x - q) + q) 1:/# incoeffDq abs_incoeff /#.
  by rewrite -incoeffDq abs_incoeff /#.
have ->: infnorm_lt (lifts_wpoly (coefs_at m a)) b
         <=> forall j, 0 <= j < 256 => `|(lifts_wpoly (coefs_at m a)).[j]| < b.
+ by rewrite /infnorm_lt allP; split => h j hj'; apply h; move: hj'; rewrite mem_iota.
by rewrite eq_iff negb_forall /=; split => -[j h]; exists j; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Total correctness                                                          *)

(* gamma2 is the same in both sets                                            *)
lemma phb_65 p : MLDSA65.poly_HighBits p = MLDSA87.poly_HighBits p by done.
lemma plb_65 p : MLDSA65.poly_LowBits p = MLDSA87.poly_LowBits p by done.
lemma pmh_65 z r : MLDSA65.poly_MakeHint z r = MLDSA87.poly_MakeHint z r by done.
lemma puh_65 h r : MLDSA65.poly_UseHint h r = MLDSA87.poly_UseHint h r by done.

phoare poly_power2round_87 (_a1 _a0 _a _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_power2round :
      v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre2 _a1 _a0 _a _sp _m /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _a1)) (poly_Power2Round (lifts_wpoly (coefs_at _m (to_uint _a)))).`1 0 1023 /\
      reps (coefs_at Glob.mem (to_uint _a0)) (poly_Power2Round (lifts_wpoly (coefs_at _m (to_uint _a)))).`2 (-4095) 4096 /\
      chg (rg2 (to_uint _a1) (to_uint _a0) (to_uint _sp) 64) _m Glob.mem /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq poly_power2round_ll (poly_power2round_h _a1 _a0 _a _sp _m) => // &hr [#] _ _ _ _ _ hp _ mem safe s.
have hA: crng (coefs_at _m (to_uint _a)) by move: hp; rewrite /pre2 /#.
by have [h1 h0] := p2_lift _ hA; smt().
qed.

phoare poly_decompose_87 (_a1 _a0 _a _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_decompose :
      v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre2 _a1 _a0 _a _sp _m /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _a1)) (MLDSA87.poly_HighBits (lifts_wpoly (coefs_at _m (to_uint _a)))) 0 15 /\
      reps (coefs_at Glob.mem (to_uint _a0)) (MLDSA87.poly_LowBits (lifts_wpoly (coefs_at _m (to_uint _a)))) (-261888) 261888 /\
      chg (rg2 (to_uint _a1) (to_uint _a0) (to_uint _sp) 64) _m Glob.mem /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq poly_decompose_87_ll (poly_decompose_87_h _a1 _a0 _a _sp _m) => // &hr [#] _ _ _ _ _ hp _ mem safe s.
have hA: crng (coefs_at _m (to_uint _a)) by move: hp; rewrite /pre2 /#.
by have [h1 h0] := dec_lift _ hA; smt().
qed.

phoare poly_make_hint_87 (_h _a0 _a1 _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_make_hint :
      v_h = _h /\ v_a0 = _a0 /\ v_a1 = _a1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre1 128 _h _a0 _a1 _sp /\ hrng _m (to_uint _a0) (to_uint _a1) /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _h))
        (MLDSA87.poly_MakeHint (lifts_wpoly (coefs_at _m (to_uint _a0))) (lifts_wpoly (coefs_at _m (to_uint _a1)))) 0 1 /\
      res = W64.of_int (weight (MLDSA87.poly_MakeHint (lifts_wpoly (coefs_at _m (to_uint _a0))) (lifts_wpoly (coefs_at _m (to_uint _a1))))) /\
      chg (rg1 (to_uint _h) (to_uint _sp) 128) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq poly_make_hint_87_ll (poly_make_hint_87_h _h _a0 _a1 _sp _m) => // &hr [#] _ _ _ _ _ _ hr _ r mem safe s.
by have [h1 h0] := mkh_lift _ _ _ hr; smt().
qed.

phoare poly_use_hint_87 (_b _a _h _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_use_hint :
      v_b = _b /\ v_a = _a /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre1 112 _b _a _h _sp /\ crngm _m (to_uint _a) /\ cbnd (coefs_at _m (to_uint _h)) (q - 1) /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _b))
        (MLDSA87.poly_UseHint (lifts_wpoly (coefs_at _m (to_uint _h))) (lifts_wpoly (coefs_at _m (to_uint _a)))) 0 15 /\
      chg (rg1 (to_uint _b) (to_uint _sp) 112) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq poly_use_hint_87_ll (poly_use_hint_87_h _b _a _h _sp _m) => // &hr [#] _ _ _ _ _ _ ha hh _ mem safe s.
by have h1 := ush_lift _ _ _ ha hh; smt().
qed.

phoare poly_chknorm_87 (_a : W64.t) (_b : int) (_m : global_mem_t) :
  [ UMldsa87.f_poly_chknorm :
      v_a = _a /\ v_B = W64.of_int _b /\ -2147483648 <= _b <= 1047552 /\ okp _a /\
      cbnd (coefs_at _m (to_uint _a)) 7332865 /\ Glob.mem = _m /\ UGhost.safe
      ==>
      res = W64.of_int (b2i (!infnorm_lt (lifts_wpoly (coefs_at _m (to_uint _a))) _b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq poly_chknorm_ll (poly_chknorm_h _a _b _m) => //; 1: smt().
by move=> &hr [#] _ _ _ hb _ hA _ _ r safe; rewrite nrm_spec // /#.
qed.

phoare poly_power2round_65_ph (_a1 _a0 _a _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_power2round :
      v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre2 _a1 _a0 _a _sp _m /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _a1)) (poly_Power2Round (lifts_wpoly (coefs_at _m (to_uint _a)))).`1 0 1023 /\
      reps (coefs_at Glob.mem (to_uint _a0)) (poly_Power2Round (lifts_wpoly (coefs_at _m (to_uint _a)))).`2 (-4095) 4096 /\
      chg (rg2 (to_uint _a1) (to_uint _a0) (to_uint _sp) 64) _m Glob.mem /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq poly_power2round_65 (poly_power2round_87 _a1 _a0 _a _sp _m) => /#. qed.

phoare poly_decompose_65 (_a1 _a0 _a _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_decompose :
      v_a1 = _a1 /\ v_a0 = _a0 /\ v_a = _a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre2 _a1 _a0 _a _sp _m /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _a1)) (MLDSA65.poly_HighBits (lifts_wpoly (coefs_at _m (to_uint _a)))) 0 15 /\
      reps (coefs_at Glob.mem (to_uint _a0)) (MLDSA65.poly_LowBits (lifts_wpoly (coefs_at _m (to_uint _a)))) (-261888) 261888 /\
      chg (rg2 (to_uint _a1) (to_uint _a0) (to_uint _sp) 64) _m Glob.mem /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq poly_decompose_65_ll (poly_decompose_65_h _a1 _a0 _a _sp _m) => // &hr [#] _ _ _ _ _ hp _ mem safe s.
have hA: crng (coefs_at _m (to_uint _a)) by move: hp; rewrite /pre2 /#.
by have [h1 h0] := dec_lift _ hA; rewrite phb_65 plb_65; smt().
qed.

phoare poly_make_hint_65 (_h _a0 _a1 _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_make_hint :
      v_h = _h /\ v_a0 = _a0 /\ v_a1 = _a1 /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre1 128 _h _a0 _a1 _sp /\ hrng _m (to_uint _a0) (to_uint _a1) /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _h))
        (MLDSA65.poly_MakeHint (lifts_wpoly (coefs_at _m (to_uint _a0))) (lifts_wpoly (coefs_at _m (to_uint _a1)))) 0 1 /\
      res = W64.of_int (weight (MLDSA65.poly_MakeHint (lifts_wpoly (coefs_at _m (to_uint _a0))) (lifts_wpoly (coefs_at _m (to_uint _a1))))) /\
      chg (rg1 (to_uint _h) (to_uint _sp) 128) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq poly_make_hint_65_ll (poly_make_hint_65_h _h _a0 _a1 _sp _m) => // &hr [#] _ _ _ _ _ _ hr _ r mem safe s.
by have [h1 h0] := mkh_lift _ _ _ hr; rewrite pmh_65; smt().
qed.

phoare poly_use_hint_65 (_b _a _h _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_use_hint :
      v_b = _b /\ v_a = _a /\ v_h = _h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\
      pre1 112 _b _a _h _sp /\ crngm _m (to_uint _a) /\ cbnd (coefs_at _m (to_uint _h)) (q - 1) /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _b))
        (MLDSA65.poly_UseHint (lifts_wpoly (coefs_at _m (to_uint _h))) (lifts_wpoly (coefs_at _m (to_uint _a)))) 0 15 /\
      chg (rg1 (to_uint _b) (to_uint _sp) 112) _m Glob.mem /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq poly_use_hint_65_ll (poly_use_hint_65_h _b _a _h _sp _m) => // &hr [#] _ _ _ _ _ _ ha hh _ mem safe s.
by have h1 := ush_lift _ _ _ ha hh; rewrite puh_65; smt().
qed.

phoare poly_chknorm_65_ph (_a : W64.t) (_b : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_chknorm :
      v_a = _a /\ v_B = W64.of_int _b /\ -2147483648 <= _b <= 1047552 /\ okp _a /\
      cbnd (coefs_at _m (to_uint _a)) 7332865 /\ Glob.mem = _m /\ UGhost.safe
      ==>
      res = W64.of_int (b2i (!infnorm_lt (lifts_wpoly (coefs_at _m (to_uint _a))) _b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof. by conseq poly_chknorm_65 (poly_chknorm_87 _a _b _m) => /#. qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaRoundPoly_UAGL_Proof.ec ◇
║  kapsam ─ 48920 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d15a0d19d59b55a395761548a9ecbe3326d6c200e81daca37777eac7384b1f30830dfb5660dde3ca024478904c0232ffbdcc0016d8230833ee1931b4a518c601
║
║  21493fec06e7315d6995264a10b3532ce60ee7371e03f38001bd2dac6b135a9e42b834b9a205b0b1a49d94428d5fdccb0a1106ee4cc00a337491186c51b7b63c
║  e869fff3e57a63bd423e180bb30a8de9c0a55215e92eb1e261c132ed3bf5844e9633e5138a7cff908aaffb4512e86138ebabf25b9372011f7806c99f447e5403
║  89420a287a95752f8cc966341665cf74adcf96379218e36f8aea1c9a66925ed748b9d30adb4af60eff9ff30012ed9229ffe0168f58b18e2d7362dec1408edc89
║  f155fb79af447e9195456754bbb7552d4ce8f6bafdd54ee2e18bf6ae35062456f97ffab89e071a7445877138faa84b54452f839907167fc5481620d2a8ed94e8
║  70151acd59f46fae44f58af1dcf5f017c1d56bdb9751f22bd931ec0fc5c61bde17920a2b95ac1bf10b3c2598a81019d23a46b8201a64ae35e085902a64217e02
║  2181fd1824ec32f3e2eedb442a234e10be85f002cc73ceee39e761825a5f1f51b8bf244afd86c7341768d0815967bbea6d60ceb1f600e3ad29d4bcf19191ef1c
║  9608889855e88208b846cf5101ba65e168364193d5d1868c14d999b278ea6dddc3aa2b56bd828b110b66019c67541c232abd713baed4d4bd1d98b89f8df060f4
║  75de30a0974786532036b18bdf813322694e838e2e9c586f07060331609949cdf46e934b1613e589844462d514d963baabb263ec24bfc6ad821dd5b9694c9f8e
║  f9c5b0b6cb70bd96fc88a361408080be919573934ca6d92db631614efc609571d458b9d374734ee0b78b5f6400b136bf449cb2b8edad1d396eedb105d776c331
║  0ee1b7c8e00289885268d54d51babadc5457e2100c22d89ebdff6cf561e4f4ec213d677cb8cd2b51d7a98e97e1e644e9aaf511846ade0f009cc77abafadc02ed
║  ba789dfd59e65d62fb48624a289a05d60a0003a597e4438c00e4c622c7118f1062e43d3d6e7bb7e1e886c63799ad276ba285f2e96dbbe1c40aca2163c6f18aaf
║  8b96df176c2e1b3064d3c334861a86a515edaa63b55d35762f8e0d4ccdf22bac06be20cc713f531a8d5317e8f762a761ae0a8c93b64bcb27e565a88dc61ab920
║  37ca7f2a0322f7eca22e43c2fb19bc90b10a747f24296675e58c3006784c020c867bc1a5ca76546b6c41fef607772bfa14961e5dbefa84a3c37433b7bc9c9f31
║  1e5efe0a9f64561cd40405f6c85a3ed93dc52c57f1ddac3ecd1f1a0a9a6fe8ec49053224245376548d89f979abd56b1cb0b226ca1f76583aed1ab2883680ab07
║  5c727b861f5c7328e974519b727d2ee2c206a5efca5324d52a26959d2d6ca2425b709f6f37b305f1f34be6b663f45e4b491f1172dd7225a6641f906b6fd82563
║  275198011d6a524f1d636a404a24178afcd9202ced6474f9c7537d19f5b5076c1618ad6016313f9372d34a4d2a11e078a2e0c4e5161159c8c8a86d23c0af246e
║  429d080a0c6f0a456892d19ad5d78368e42babf7b61baef6cf67d82f45a059bde1a70c7b3fed518c2758b092c69de6942e1d4c8c6fb780c8f797d7777c794eff
║  1310b7709bc4020375f09e12a9a10c76f458d1f1d0dd6276460473e127f5773e917097c541ec92c2eb476315490fd45046a92553c76bd4a65ea8f19068190b6f
║  7008e62b44396a3219b4cdd845b5e053ba6a5fd2ebd4e87774613595d72173b834f7818234e56814b4d84df28e6564f66af0ac78ad976a0aa753d7945f9ae392
║  4cc8701f78dbfd29c47c6415f9f32493324edfa1837e27ebad449a1310ec5866c29cfb13163b713c76aa24def7c6ae386e54582ea9ddec77fafc313b579283de
║  4368fb029f10d66703ef8ed6192be4d4b064de7751474643a6dd9b85948294415c15a48022b6ef8264065f69e38056684c641d10790e701d071cfabfe3e5e18d
║  950b0eaf0fac76ef519afc689efb404af8a344d19ae15fb6b544ea928ab33e8ecc7841a26f4fe3d60a1d4b9e5496f18a4e6585349a4ee8c199253b57b11a0a82
║  d7f73a00e0360fb8fdc03bbcf9640e3f98425f3b194d363df9675c4d0d8b2b05d6f2c2af284ac16cbc64220e988bac8237c9ce21e03abed8264d3e9066063c83
║  c8effe3987f9ce516de78a479616b1179a171871a9dae8411955988c45986a3d8223b671db6b21b8beb0ce8c582992bc0f98c61cc93aac03bc46a6d63b8d82c0
║  066eca0d6870abdbcf40775bd24ab7be2e091282e7cc4e499108d54820a7666599b893e05e2897ae347429ffafc711093ee3156c5a7d15b638e2d94518a00abc
║  41ba162c54f0d2dceb602aeb7ae4f305c4b65dc1162e924bc03257e95ba3956ff9550ffc639695490c8fcf728a7a6820966ba28b3d901a2e1ee584eaf1a688a2
║  f4ea74c7cd90729107842f5f82e2f86e69f5e2d947b43cadb65cb9c0a41807475c630eb7008d4c07b3892da777dc6a914503d890234d01ffac4b1f4461dc0403
║  26e97d1b9e1e6a817e0260863da4aa9644ad98fbced2dea52504b14c1cc8b329f16e082376e68528e48273349170094779137735c1d39735c3317c79f7b88d4b
║  3445c080dff707dbfe4ea1cf4c4e7f7705a1feb556eaf58288cf8b00d6d179d9bd4314528461815a3919b20ae1d64392a653fadb468513898affdf86ba2d8e32
║  1bb1e6d7b9fb057e4e61c63562cf260f6e90bc9c72c28e5850714d320aa952106537fdf1126d2ee2f3334dc17fd1e80efae758f27f0fdda0ca6a8a54e05592cc
║  612db561938e3f79902520d08959e50d5bcea320933b40d23fa6f141e2f0ab05a8388da80fc8ecc1a9dc4fb2ebec4d72f12161a01d99b96c6764c0d24277f3d3
║  e56afae21c4da6f94d9c5d0fcf82cc2540d4644945570eac7c0253d19c9ad9ea52dd4703c2acd3b8146fe0379875a768e386c412d3a6ba060a453906536cb9fa
║  452ab7c1b0b280bc92e3d7e5fd81295b85683c591abcb05babc806f1d8ddfbf70df011117be2a60613bef577ffe1bac70ceafb2805b7a1ba704077c1bb916098
║  337737942180806c742493f9e238bc6bb60d15962969d71aa2b165cb7de548eca8464207ef8d00ac1d65331f564365e20c8bda7f1d9eca18f748725da8720c36
║  93ee55e09a1cee9c93b7eb4add61a370b7d1baed4c217d790ee9586741fe30d0a0ebed093d6b882099956bd6db1285f8adb79746d1ddb48507ae6f02a45dcfbe
║  caf77a2b92aac92b2c562f52b834822006bb66e53b3eafaffb9453a8ac969bed6981c824ffa46b328ab66c3d557c3b36a78c41b96717ac5895650b3dfb71f76f
║  7b8e8545ebbacd62358f9b324b639a1cd245f22d3fb25bf7d78481721508a813fa1754f388277f4eb2768cf4ef744e95be78ad8ae78a608f7a1a6418b9d5bfa3
║  f94dbefff5f468c05ae4950d86c58fbb26650d1b898efc3c4dc6ac7b6a592e8f032cb184bf6f5554e690d412308a5b6553c9fdd15c7e4336f70bf485f28b8e0a
║  6b02ce3efdd26f4c8d1c4a910ec097814056d2397c140cb48b135cc4697a148ea86259e629b0c39027a35c18fc4ea6ad6cb6a9375d96cabbc53e367fae4ffd16
║  8fff9040ada406965c3eecdfa7438c115c9629f9dd1676e907f14b594654d4184cce450cc31cbf21a706628d2086949d1acfd53b8b723cd3270d7595241daa8c
║  b777e7fbb3ec59c63835cb7242947cd073157f2a50fbeb30d808e066edd040ea9401b40d2a4ccefd7dd6a4b80faa2a0b8b359771a1dedf39a07088b4c02dda4b
║  8fe29a4949dbf1fa00044c0a0391e1c2142583c68deaf264525b1e7e479b3e40105ea7b8128391046883c8afd7efef238c4c6a890515f408ccc168646210bc4d
║  e6f6904e538a48fe37f4da32cf366550893500303a8350bb4dbc954214a61a79bc9bf3e02eb8e8f60b36e7deac28518f4390dc1481b8992e109a781df7d32d5c
║  4d53f274373ac88c0f79a4a0aca92862fb264e5f66bd63e95a77c046e34b15eb11ba45cb671888fa82ad588b3b3135d07ddae35bfb710827d495eb33eba2ee3a
║  8310d5ccd6a477a6c410f9ae971d3691f7ca1a8a062b33e23727cc313bdb76c789b02ae8b24e7d87fc853ec798a61a973fe95eac4b9981f36fd024b46066c62a
║  26d7234cc5d575319bd053a55017780e98f84ae32ce2115236dc0e892b21bdaeb6dc19c2e666609939861a3f008b64caa3e5d6aeecaa08bb0287cf43d31c8824
║  44331b65ccb4f703c887885f9588c8cdfa02e865f8f0203cddbebe4ff88dd5828dfbdc9c767e7b658c187b3cef059b1f5e7b8e567a6ebfc79d414b702fa887b1
║  184fdaae3eba76b1568a56009d0a44ebc2feb7b227c28a29a3216c5d23b3c2a0b92fbec0453742f2e561dc62da1a61eb29f38c562fdc3ea39b4777b6b1181640
║  b2614e1517541848a66101454e7e1d9db38f03725229567fb9f7f3402af332adeb460ef9d862c1c6341d8e03341340b1cffd72f7ba90dd55ab8ebd600779669e
║  6a9519bc7ceb9b2a2d645f1efedfcfb2c3061e62d3edd30dd8f158f44f1da6cc0d5f2e4886d3135af865d335ac1e761a552299a796a3c26e18919416c93d265e
║  a1ceebc0663f85183b0b24255e63f5cf75dd1310ea25163da645085c37e2e698e842f2b79f422c0a843fdacd7f03f9889c8931b1f672eee8dc5a1060c739b3e1
║  5df7ffb5a8c3fa27711ad760b09901e58fb6156bc3ba9f9507aa623eab7b0d3556ad614a26568213db069f72e783a49a8afe532c34b74d418ec293c6948199b2
║  194ab9d20dca0822144771de00054531e4fc00f0f87fb346ba4511da9931a2ecaacfc64b9dfe9223eb1eacd277a4ced262981a700bbb4fe0ce4ed0d0f618b9a4
║  d599e721823737ed0d07373329ec19be684b1bf66c41df982bffba16b1912aadfc066383fa231ed9c9ae929e7ed24c1e6c9518863f2ea02f5f7212762a303ce9
║  7390539dffc6696ada7809006fb9cb1af484d53c3a4fa1fc52f093912d25a602e7766a017066f5f8f978932980df05b16ddc98c21e512fb500b4326aaf903b05
║  735f81b1c2dad2c6a0d469d8e89e8afa5c5a6ece64dc56099569491dd3df60447874b2363a5eb5edc167261d3d7170e0f02b530c9ec2296e6b36f6d5d2eb0d0e
║  6437d4a04c4f9024066dd046abba268928451419df347c473585fecc27815be5233bdb2f27b42a01bfd455f929b6d38ce543150a06117019a75951849937ae53
║  67fdc778191e556f74a83688f743d38aa817327e72e5f7ee625a2c28348253d37b13b71e372669bd474b34582981a42d7e58afb310caac1fd3e5248ad8606367
║  94112546ea75766cb42cc2e80d8660a32f9eda0eadbe6c424502039a05cde79cabb4eeb803bbfc464778afd35c502c81e8f4a513f7ff670cecd755386f24a309
║  6292c7092a85fb558bdb84feb68e9a9462276f46cf4e5c58978434c18dc169cdbcd19d8fe5af8706cbc49d5a620dd2956f527a4a6dd163bb8bf256588e03ed49
║  2c2269a332be01bb4a42a4e50728b74a372d97a8280d1765a481a7b8e46818310d83412cd630bbada2a134b89e0902091df2e46016978e02a538032d79e56add
║  f6784b1e25adf031bac17c60c613d6c8c67157ca4a4f0f69e31bb4c9d0de9c9d82096b77eeaf16aace976d01b1eb26aa884e13401b51b8370cdc430b633741cf
║  4efe3d082b058d0fe7d6f01442ec9f667a3e22c68e68d9518dfcdfe5e5b10e5ff263a37702319fd0b42f2e1d4daada1580376b32ac0f86cdb7e39e46537e260a
║  59d8801369ebf85359ea8513cbb5b8896a50e0e5d4b3122671a6be4fb4b829fb60d6f61d6912e02d62dd6c189f275fc5d580167726b35923da6bb4e4b29b6b0c
║  4e18b0a3ecc2f3472681f0c0b378997c5b742dcb91d8ec71eaeca916c0e9a619adca8eaf51d16bc8badbcf907425e92a07d9eacaa9330227a64de7907827ca67
║  90c4fa9d990c30bd4ec1e3387e1c57f82b6f60e0130baafab90f5af158caec517c4c3c1d523205f8c6d75986c90b4d356a06ca1c60e5eb885fe62e189315922f
║  cbfdac0517077ed72aa0bb3977504e9c8d77187963c22ebf3579859e51b28de7b613c76041085b8ea758a5d7b732897ac03d771f11e490c68fc33cb72a6710dd
║  f06d9e94af197f1016362ab262b583f687ab360619f0ee3461f89036eb97a69d24c92964b78449f0b5f334c2661dacf7e5cf6f275b76272dfc1e9ec39946a5b5
║  dfac79a489b6fe062b2d99dcea842994d83b5b0286c38bc68d49d7fa817c0d0ccbe1126f761b9105f6d11ce97a6c7f8d243cd7e710211e1cc197fb1d929213f1
║  0d7529a63214b2e4da3589bf06d127b5b2ea82f144dfe7f4cb41f93c04f464d62fc4473559bf0bd6f8bc3de47690711d3ae59bad4782cdf34c414f8a078cc08f
║  81d4a99587de018c386cd0811f83cc5f824c51cf813c7e3101121bbd0637406645671783f942bf08c73b1b11ef1d17bb7352ec36c7b1d0c55096d8bed0634a84
║  0b586575b4c3d2e9f9073b40525b6f73afbac6c8f609393bafbdf004166498f621233b4b747895dde9fd07181923355373a4b8bcf30efd08171b326da3bdc9d0
║  000000000000000000000009151b202a353740
╚═══ 1 ═══╝
*)
