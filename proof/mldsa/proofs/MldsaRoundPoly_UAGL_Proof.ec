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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8cf4157b6123c365a07e98371d83e712866a7448aca54f2249637cc1969a57c17a874a7d7b15578c3542d3937cc59c5e9efcfc2f246162d53974e6c081f9a70a
║
║  16b748643663e806b1bdc9ef2da889a1ba3630eb79305c1903cba4cb568fe7f9102394f916ac099af477ddada98648e3aadc0e7d966006770821ffa674fd62dd
║  af7ba0cce2d508ec72266e966ab8fe9ffbc8900ffaecbe35d54c8638adde6961a80c33d0c48a65efec32ba2ed4431f6e4c917b5930438abdd3e1aba5fa37f726
║  8b374ada5e33ba0b0fad9292d5bd42c274b7efe099a58eee6d1eb9245015257ddfa94e9ae96a6b5013ec0df1f62bda0b83f5d9a783926dcb025810a902a64016
║  deadfab93f1d32b91d69f99dbd0c68c321c17094d5ae7826c3d47982a478c5f799d80467dca0c1cbc716e48daf43362eb05d6c8cc0b2bd5d362f70a5154b89ae
║  1b550d42d13359bfdf8e6ceb806eb480ef3a4236c9be6565a6aa24582dc1f4100327ea9fef081a00395ea0fc23e81d34ab96e9c0696b66c09e11a2aeafd2aa37
║  25a48dabc5148696ca8e7c65c669d654e4b84ee29eab5c38056e646afb75b1e0ab64fd6677ca54c8e5696371aafcb8817815fedb796225bdedd9a1956f94e38d
║  c0f3d187c0e513bfb6160463e7d66304a9efffc8b7e99e84cacd1e76634930505202c32be4b02355f9d1a561b5f7ae9c8e432884c4af1745e9ea507e8e0ee6d8
║  f4841447a6e7ca1f3820ca6808bb5117616a63eec14c779e20026c4621c705242e797f7094de0ad4040e21217a6f8bf45cd556c2448fe6ab4309a0ca331911ad
║  2f0e9d2b5494c31f25c11280fdd7fc8889f1e27969dd33617bf9f0c078b5233adf8bf9d64920f9e237ad25cd3df9358f641f77dd038e84ac71fab03b68f70079
║  b85e0670e1e16a58d45a9398bd1b22be9bb2e7e6c9346e551cb66503c707f09989b79f38231bf7ec0a7c333f46d5eabd8dbc9b34f43d6a51a61a507f08300c3a
║  f872c7df1f31168c54dba7f7a764c8ab024d6f79cf9994a0ac7f44c6d87b272695ead5f2941aede4111c761a82aadcf5943b56973a0be8dbee22ca3868876d77
║  2fd80674ba87953f68a2594df35e4d05e90a1d39e31dcb4ac65137c01d577737619ac841a28ed2c49cbad18df87c635b7de9598c3b3ae43c755044a5d69a1ee0
║  679cca7bdfadf335f5a2dadc67559e2a0b30fedaa8fed5dba267b2d72ea9d0a576b4fc49d3128ad85fb961c81dc63c5dc9963a09e4319293d9ade43991ba730a
║  0cc764dd7d231eec6fc49d783cb39c2eaefeb717878d831b63a70125726cbcbfcb7bf6f34f64b941e981ef6078aa44ce0249fbcd20cd1f399a2ea3f80d249e88
║  0c81192f9928f1e3a8d8384d4be504c39da4a4abec074d6bac40861e8b6639bf86dd2fe16790dc5a96c6e0e44d92f304ff1342acb6e7e39f71431e7b220f4aa1
║  ee894792f62192e781a2064886514984f5d6f76ca4fa0a19f4ce9bd9fa590938b44b257dde762e6e42bead0a8d0c92081ccdef038ce226a06f68a0d3a1f9e733
║  f4dcbabc81e3377a298693a5cae02e600b3a684404602ca0858323b64d535a9002457150f21f5af93da30a2ea6dad91060bc601a1eb99e7bde04fa0d08e40e50
║  285be1a644fc0b1a7d97c863e1a3a32bd6aeee441dc6bd330dabf061c85e187a7b3797356f2525b6bf64f3519e12af7f44d3a462b9359cf6f78bc4f36f573cfb
║  831e15d730d70dbac5be0d3abe0897115dd06e5b2d3e3110b6a39a9740051178d0dd70cf5df94f1a77f7ad329abcf1157013a943dd63511df46b10a48adbbf8a
║  841fd570fc60e1b910571a447bf889ee728ce2d581cd66325d17e640b6573515a8fe04f04eefac4ee39bc2dd0737bd39bfd2c7111b11680935c46a15318cd275
║  df18a5071bfea9820a692ed6907f882d01806319aca63f8750d61fb48f43929cf7566512590a9677a38dc979aee550566ed4e2dc7de6a5e5e396e17520b49829
║  c5ef8dade5ae9ba1e9215624dfb2ad2245231a8741607796614f668c312085210a3319ce5a16061e135657f73a8318024b2252b660c37f5ac2a426db2f19ff6d
║  c47800287092705c841d73ed190fa07cdd6c7c64f720343413a835d0696fde0c1675bce608e07ff79430327725112db80008715a0255b47e7d8a3b5f586aa774
║  9304c6964179dca51ae22799319df5143c4c864c995d88bcbf4a35a0ff56c3ccfc48eaef44e5f2e4e1b63cc6c4e854815ff2d84f8c723af0ef28e27599581d9d
║  7b0852a314766b8f6786f2c52db988404858feb62da121c738dfa569ba7f7cbb2dcb88296a1b274d14968ee9cd517d3d94d761371d808980078812c6a83a5233
║  9cd33878006365da7a1bed5dc8e9955d0955543da06d5fbfe66c36dc827b7a734aa81e4a3a98d34e80f9531d770b684a3eb87d38b7ce14e6eeb70534848cd1a4
║  7b7a1f14639bf190ee7f5f3d33e0ae41dc610d02a6d7eafa1b1fae6600fc423c26336431c0ad61da3fc6b1b65361af51ea7d6000ee4e374b92dc94a2ecaa57c6
║  c93fdb9ffff3221a61949de62ddcf72819fe8b8c43059d1a74e5ff2ffd1d234a0128c7a395e9a1f75e42372e2bdc27104e694ee1588064b963295f531c05a2b8
║  74b86fbd16bee817dc4d1313810fdf7693567c02df9f862b58aabc881ddd22f0afaf4f7ba26187165c5049ad502f852afac496b990f056eb9c3a01d9ed7f7890
║  047c0ce39ca1e7d305a4f390bdcca505ab95dbbfc739d673e78019a9e9418faebebdb8416335e6d6a8c51ff49bf18d7626402d3396339cfadc1ab6b92540e8e9
║  3f26ca6270d0f2fafa8bed9b82c80afd88f8560318a611d820fead8cb6c93cc9e72b942eafd407cfbc568c113ee1ca30ef81c1bd74cd3dfc84c7e6c9a3a84773
║  5f6342e7872ba6412bcb04e3f01dc567028699c21a83c61e9b801dad0fced0246979c3f3d479b7d4c009a95739cfe488b2733899afe9cf370f9a64d35230ecc6
║  eacdfe39e30685419f94dedd6b00206eeb81076ffcb040921ed2be66349316533cf78388dc2e9f47161aff390668c1afc18eab155b26f1cf6aeb459f778a46db
║  73b0c463388942029adeb34f1963b16bfdddc39a21d83223ee9d5d45265f322dec3108a7fecda098e241cc62c4f29c83d00dcb0de4a003dccb582b1c9e98632f
║  0a3e261746eb4ae5d948412c006ee4aa4f12ce3756419e1ac30f323543896c04b45fb6ea392c4cb9a5108ef8cc559b8fa84c4fb0b32410de9cb2ccbedb535bda
║  1d4eb1104b5438a6dfb6d9cff9725575cda857825469e4e2aea56ec2ca735efcec5e83f8e073f064159d8893d5d0f4cf27844d83c7f949f36b028188d8358865
║  8bac74428da19ac757085ec0a58d4f59225631fb27c3490d5f0e30266a990afd92960d77dedbe93cf5e1bf4f98201433466015c4080d2368c8a1a04367d57d1d
║  b15cb166f7f65f3611a8650736abc404708119bcc8aa41d4ba87f0eda9fb4598cf02d3fa27977f2e39210bb7421ea63d94fc174e0db45b1658a24b7d572e719b
║  a3e6bb90f53ebacd0c3d191edd28ded9982a56bbb5f8db17d1a273e64a22aae3eec3cf91e9d371106c7056fed35bbfca3aceb8e60391139cb23a439e9ab6c6d1
║  5c6d9c86a3b66f1c5ab78d63b102410e69f70fc157764d0b74d5d0a96e46f1022cd7bdcc4cb87c94555f5dc716205337a9ece3e5740a20ca55d94c6e7293db91
║  02f057c8c7343a72655c3992840c95ccabd14240eb574be498f1c81fe4185feec58575130d63e2cf6c1cce8f27bd1f868b236410801b671596951fbc346565bb
║  9af06978250b8c0e55230dd5c0064a7cedb18ec0cbc474c7917ebd9fc758bb549953167c0fe4e58410b2f68779a48e2c065e6f7bf8b080239859191e1ceae04e
║  68877854974bee0f1a10dd9456b995c80695f35085afeb2128afed1518f83c2d0b37f332e5128ac207cea2941012e7de87dff0e66f290dffa03ccc8c7d00f80b
║  7b8c0eaa797bac7681a68dfda962a874ba3f51af566c4681dccf04d74b25d82299da1334ebdc8945132ac7224f41a11817f487097f73f7bf69049f2a615d3ae2
║  0af9cb0878c2b791ae1339597a134e5a8c56c18c0f364f531626b7f4548736390b86fb9c9298ec3cbc55f25d89cc08c793a42821a899b58cd78f0317d0219da7
║  6d1c995e897767fcbe5cc67b6c38fdf9a5f2030fa51cba2f6ecf94b3e0bfa49847b859e1cb9a0f4aca91e87c2b938d2599ff2f4535bc7890ff59361468a4ef21
║  a3588f7411e61701c70b196da97dd5d0de01659bf34746b86b8457b42492f2b15dc3c024666f1230a1655c6085b31187983a8371dc0274f8985d4f06970d908a
║  2f068876e4c529220d9142aada6a0f9827890aa2a81385e128adcd4a2b33c26ffdc5cb9be4404b4b2f3a061f2bb7ef638823ad1959b8b833a9883fe025ef104c
║  f63a59eb14e8647c6c486fa2aa63b8e581d4da6cd4b70b9c9fda7b5242b8bbf652234da4898822d166cb50d4585684b5555b702d0d6ba44f43edec2dedce3e61
║  eaa2b8e7fb6e9da2a5462208ed1df7125f00babcf67bb55d13c85b01adc6df9f89d00ad09df4f09947da98366fa2d46e11ce9aaf9508cc9dd1bb171ccf08e5ea
║  bbbf097c693b5ced397a181efa93bf99932d71ed3bdabcd4b2eccf0d9d97600f4b8677e717e7407dca3a15a3a75ccc2f2c8dc894d59ee7b424d4239a1f8cb2b3
║  b7ced63cf9be4da2be15ff30723094d81dfae6442ba79570f87da814d187d5aeef52371993fda9c1174d98779146d67af17192e6252aa6ed709805d1bd078221
║  1ee49055ff2bcadae74cf48c12eaa8fb77a0ab7e294f6536b50921001a8e1e8a68e9c49c0cc682fb054499d3d69235c360f3a7ea23e1d1b6bf040797a1c16465
║  a0a9c364bc4fa0cd55af6ba50f3a8d2dcbcbf972f49dbfe4608df4f78c2d33811a819b7619b8198750a1c43ecd1401826a8991d521142b71af58561ba90cad7f
║  527be58e25ac0912e79f8cbb53726f76a484b87791ed9395ae6f0da71e134c2cff1ad569b2421cde5119344d3e79465b47aa1b463896027016ee37a630216ed2
║  848d4030a13daa080751893503cf52f51bdb758f9d4e12912d7277e32be437d2cb3b374eb4340bcb1e7a3fb1475affacd6f55749f88f6a87e86b53de8ade6d92
║  649a7c65ca0a2d6b0830ba80b2a5b41bc85c2fd9457e8fcc061bf0cf7a5be1cbf879a5a6181f52a0f0c377c5e684fe71eb343e54048e0a372b9c15fea670427e
║  66878a677aff12d10613c2fc2669944328787abdefd893f7a24447d203a8885d0f0bc2fabecbf5c7ebb534fb7794b8d43d301f478ebe922471802946f60449ee
║  6350ae7363fcccdb10ab1ae9a38abdeda4385425a6f276763a6f14ef8e8eefd385fb2ed40dbc8e86ba88d39a5ef045faa78e77da02b0e274d290a97736fddcaa
║  78f08a84ae092d873c97ea4712703f5b0447491907f8175fb1f574201681c84ca198eda3a08f3236b84c54f9325c091db1fe537239571adeb2d48f8c5f519d19
║  c4ad1ce7be0c0de9dbaaeb0480df86487a2b7d231ffcff8ec8798b89badd58985cffe838c8405740c5f30f8f73b8f22af0031da191a00d7edb9bc7bea3e2a42b
║  26f4a23e32b1ad3d296862951e59738a79d19e74604727b9097042428550748709c56a8a97205036d81b2545b4d2b50dcfc15f1307e5c1755729e1b5e67a3565
║  3cff56027af59ea7f7fd7359f06e7fd32d70740aaea78a422346243d2c7cf7097b796f6897948a23d9631a5883c51445f6b347554356200a31471faf281f352b
║  ae6c55ea939d29b488bc776e1b225597872a5f2d226d4601cc8659a26782406f3d371c69d005e5eafc8fbaa221f860ef247376458bc6d1c1504ba9bcd6de5332
║  af879c83a4f191a7669f65cc33a7deccb3931e8c14e62961ea6acdfe8a3bf92e49a6463e5a88a7e3767f4fae7583122344a93aa2e9bee3dc7d9f964c7765023b
║  6b558c518f3bb9eca9e5dd1e39c07e7e866fe1f01050239885cd7a911ce6c9063b19bf915c651da204791fc1054af2db18f83ccc0f7a2bad0e20fbe583410714
║  c89bb0132dc0019969ce378301b1d2474c62b3ffcf9f427d8cb2dd4077775edc413bfb5773104a1082adc08d0afa9235df7347231407d49fe5ece03e0c904cf2
║  498e02ab4fd99cd6c6e7d062b919df866583bc7e9f586ab2baf5082522f0b1904a0d44f204eb6e090ee463cf2cd92ed3598e92bc44df018df9641cffb6aaf5d0
║  90c93fadea596d91b94d2cddd2a75e3567e089ee92d8cf58bc10effbb5798c630bf28b800aff864c6e3269641dcfbbaa60e48531ba3aa32aeeadc41900d561b4
║  9723db04cc8980a86b5a59188c8625e918ed89c8317554cb0c01c5a8ecbebb5df106a5389309296fd83216fb9831795409f854f9ce893adda29eeceb419e9c5a
║  7e3d3e91f371a12acae66761c48ab665c2a5d8272d7932ab40e11091a2f2c81d8f04958c2982ffaf489ba53958c5fcb0bcbba54c48038f8594c4817c1f81d99b
║  000d1d79b0c1d3d8e6f22e444e5397a9cd9b141c2878799c9e11155d90a30c1a52666f8998a7b3fdff148ba8aff0414e71ced4dc000000000000000000000000
║  00000000000000000000000a1112191e292e34
╚═══ 1 ═══╝
*)
