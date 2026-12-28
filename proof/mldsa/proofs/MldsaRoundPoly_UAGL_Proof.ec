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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8496e1a286dabc5a9917c659f1883c44c5dd7d20e7c9b158db05ec893471ca517d7a93e810ba1055a1fc80fc891c84dcefa2a0e31db2e444e08bf1a70ea4b600
║
║  c89c0135502ee0f7b4dc255339ab76368ab82a7e4255298288735c20119fc6150bfc687cad23a4b395b0ea14b143614f9e892486dac4454a6c76d697d4ee2c4f
║  660d2a3395cac359d04386631b9b683cc7baa19b31bde9bd736a9285ebf8f35593b04c5bf55a2e0afb82efc3b8bffa0285aa5cb30e48591f33b9301f1e8353d7
║  64fa58319159f5f87ec77dcfd0035edd14e472ec6dff44b828080bde103d66fd7b843a531ab0576ba642437ffc66cdc30e3738479c5e6fdd1f35f4de778f19d2
║  5d216151fdfb00b077cb5baf222f6a708254f3147e4f5e7f1fefe7fbaac2b8c455434f8e4ddd396ce6df0bb1086e2f6217f220458eb434739c2f6e4bf423214d
║  28ac4bfc7cd01eb074d7f2489edf4061b1a86ab561645e1c152952b551102515dc4d9b02cd0b02506c95e7c3a24f1d2e480568d722c5c9132c279d18170c4e3a
║  fbd13301d9c22f92a89072d0d7591a017ad2bc1c2fda3f2e7a41c708b663b6fc9f365bf0b89b150c83ef86dbe876a299eb608d43089a6154d33cc63b4ed15b00
║  67af0474741f9b766ba083ae53edee7d81d92d1997beeb2aaa2a01174a160acea4b5dd4c4b79fd72fb108349eb7b1372a7159f5a5cbad07b0be329e15766f4f7
║  7f8219bf662618de91efc814f24ea2d7eda1ccb36788f942f60d74a9c59c11be0e8f6819922ee4dbbe478ee0e19a9be9e1b76d55fe3a04d681e386a79f3d5f36
║  07236eeaa23196221108ce582d1f7f2b4fe4c4a21527ad256686a4bd1576ef94ab8478ff2808a1d4897a6b79f0fb4e476df89f92fefa32b7090348c1917e7d60
║  e990c003d8854b7cbb2db952c22684b7574514ff4d14db626e1f172221e8901765b8cfff8a43d6eb48c2b90cf6fb1758673cd81c8b7bb9ff2b27731cd4765cfa
║  b6189f8d0d969160d85221ebea7826d91ce8881fcd85557456588fbaaab1433d5e66cf23dca94a0a6f3aa5007fab96853a032c4011caab874c6963eada870882
║  9ba81d1391833ad929de42a5ecbb0530f5225c3c6d760a9c0c851550cbe9f850cb31b00df4dd604f6f2812f886b5c74838ad63e638684c64157b256f111f1d37
║  b8575f921440c5ffc733a2b3b2c3cfc6431fe8d4568f968b3ea8690cf6c96a6b5efe99e47b3555086b755bcccace4773ba274a4388c4e818210b9779e4637f4d
║  bbac4620b22d00a40db29f9ea3552c123435298dc3f9419fb7e8140366f66c2adf8cc41678768d17f840f47710b9ad5f786dc60a9bbe6cc1a8a71db85629d005
║  46989f232d86ec6941bdbd0d768ad3d29f18eea61c1f9a6d601fb13e30c678135210e97e54763bac97c5a6220aa729500051be94c0e20027bbe2ac45fd80b46c
║  c56231f11f393c689141adfd0bd302f065ae5d7c60ff7fecb43a50c1399f2355a4ccceff21a97c626ecea2dd0c2e563a0a99ecef810ebc9ee0c35b954bbc091f
║  722240a6a5b231edb0122dd905b6b424277c3e4018f0c661e375c0508616f5a9ae22f0bb556f18a4593c56ca4d614f015553e31c712813a059fad49b2dca2a8a
║  38b426f12ae9db9e7474acf236a6655a358c64b4adf3a35b82c25854be085138c4bd32e88ada2159a8d9f0b553e6cdeceb23facfe6b0c965718166404fa2b8ce
║  9ccaeda9f0daf98438d26ce09842bb8b597cdfd7ec42162e15e25d4c2b2b3c1b99bcbdfb05371bc9aa3f92e651ef3edea2c6a2f9bb9e27ca48915214044d5783
║  f7a0193c4b42e9bcfba303d0ab9b32e3e72d7536aee1118856337eb7b106acd546ff6c1badc84cca84cf3021fdd5330d2ceaa983d52c426331b288f987e2a71a
║  1ade3fab9bf10c43124c2b3ba9098177aa3d4388d8f56352656915ae38dfb87271f283cd0056ae00644b314ab8ff047a0dfff7c2b4fd64024c22c17764bc9852
║  b0665a36ea514d8c6054a944c3b4078833c6e273ff101f1907b1cdc1a4ac0d142a446f1600dedc237dd4842bcf70dc20b52ef09fd032e32ad10c71f64d7d23e4
║  0752e3fa17c5e158db3134eb4f92283b42125ff91bf6732d9d3d27c510ea4202c7c17e5a5e80e6f6fac5cc6cff65af4594f9bac9aa28b93f044fc3c8e63c1d2b
║  c03c7effd60e9810368be2a8fe6ba9b0e08616f6d5dfa3d173792c1de33451c796579137ffe5758f1fbfeed9690c0fc975bf0a6ec7b20b57195676cd470e14b6
║  1a291a3145f9eb5a9d99f6b7e37d4f25fe871634dc45c7867c52fe041a564d1f6b98dd24cbefeea33bc0544c2b406870ac31d8d5a7db2c44366f9a37e975d89f
║  f9ba8f56d53bd5eaa8e75bf6205ae645534e4a8998375dcf780636b3334aa85a10d4a22cf093fbb80de52956d763df329518c273414660acc1db2e2a68e68597
║  0a6cb4eea1e0050cf17532c06fe7d3166c550c638f0ad7b223543bb2324949786f7b1f3fddc9caf86d56ead6760c9c534dc4f036a6ef97346589726a5d978308
║  30a96c9e01a42a863eaf49c81a2f368cf286632a87292b4f93580950c23b60728d9f904aba0b9431d94a7fe5be7bbf9a4532657e5bfe4bcd066ceeacd4b68f2f
║  6138b058383437e47a54955997a380d4f1782f3d0eff2489779183aa9e2d3af0bbb51227924c955ef6735dd9e485fd9c1ababa264fc1dae3dbece17d3f7e0c65
║  07b89d3910d5f05c35699f6d058c487b2569f8bb52bfbcd6ab200fd5fa951e3632290f04808c2fc337d29171e3066208a71bf220bedb87f5c650b6f40c1d589c
║  35d5725637e0d5d4560a19c6e4c5c1858da0c98fd245e809a0a4586807413bac2b70b355970b8f75834266a1198e0f67b240eea311b98d590968b62dc5605789
║  099fe93163610dbcc7bbde43161ed73bc820c6841f6194710f03a372024f20ad8b7d3464ee5f7cbdad2bcf8972e2f51a37b8fbb6ac1bee14895d286998150ed5
║  563829fd597a59ccdfbd4b11d48ff3625a4b21e0775475668eee7f52cf0ebe8956e540c3854d4be27a96d55a3e05e4aa07dd345b04cda95dd6d194c729c875da
║  7b0cc58d793d7d7ec207e3b37086f4a83888ac176aa17145167bf58b33ee74e7fb6954673efbef0015fc45962b5bf071f00645d77afdd861102c3647eba72cbc
║  1b715e9e5073baf43b3479188a0bfdb917a397cf35195902089f01de82fca5ec25ed7addd1e8614f40f94c6f7d44aed8060d5425a5b0d95e54b39106c93d6ae2
║  afedd206c28685d74dfa5787916b790029bd313f516742a41a6574cb9daacf150cfe3200b4334d672a14bbe4b65fb0db80201b8d080329a7317396fd115b5ec1
║  274f167a8eb77fc13d0c71f2d6407950a72467a344000d37fc8a456a8c37d4026ac7a35d44265ea58a094ea2e8c38dc45b96541d58704d745598e9dc72ddb122
║  798c6ed2c2ec8ba6808f86db694472d9c7aabc90ecf798237afe64703d3c77629a612ab49915c6b716edb9265854c9b74935faaebe0a34c9f1bd3ac2b417d728
║  68dc0d081c92e5dd0e2dcfbb27dd600a3220fa7b492770a9f6195175f41f2ba40ccdf6bb13ad02145e3f9fafe7cb445711fb1d0860b53f21a71d60b9258cb87a
║  ae55e9521e2f00a3fba9e46f5a31c8f13cac50784bd4349cdbefaa99ade4482c1e787ee2cdb015b7b0c6de712756efd3c95935165225535f113c9850b012dc1f
║  bc859e3f24c26ceeaad6d699ff9297e62e8ce9e64f3c5d4ddec650213b7e857d3ecf8954eedaca989f5b16108e40942213507f221ff4996341a08d1bb00f3298
║  5996e5f776a1695c426248aeda6f24f0a6c8f389ffcbedcf9601b24fbc2a696c5ef1b230988b9d2e559f4f188c612642515e228a782b6fccae9417d3b11530c6
║  1291ae7ae82da01a8e9c8276f7ba7bd3c30b18cd6417c33c825edefc55098a9a24c7022d40e7c978dd6cfed247dffd45df717429cffbbaa2dea5e116038790f7
║  8dee92f1b71a5670c65bcdcbdc4c8e5cd2baa1c621834b152c5d51bfd649c131e36aca212d90b2b45b7e95e0b152a2acade1f09f862f3de15fedaf41f853d10a
║  3a56a21182cdccc3eab5110d80d30c808bcaa3a4deef62934c197c3412efd300995f05368723b43d69e937e7fd6616c85c143922bc87096ed8495eade6ff9e90
║  de545d4197afc3ff8ace5af89b317894677eaa9b14b715560c055a23ca6b43d69b455cfaf10e6aeb61d57a4a186678b2893fbb8ead5352f8f7a7768526f85b5c
║  61cedf942329cc29e2a5958046b77bb183b23179c712093c95ba02e5dfe35e1e090b0bdfcebbee46a90bcf38059da0e14ed1ae41e76c5dc231cf82743c7914a6
║  3aad734bd68ec001086bb06f8f73b19ccee04c77bb4cff7c6d91e00048221bb936ef0d7260c52876189b6359408f1a5f01f2a73332110dc227ba06948d3d0745
║  fd8511d5b8328cd0a140132f6451509b3ff9a93284d5b951749609aa976a8f6999a36d8bba007af2bf208ecb7aa65977c4de190474f149a5ed08fab835655cc6
║  fa02dbd9320977cc9d63adebbdbde9652544874efd83d80b61b9ba5de685c81ac0aa5cd1f44cb624e3d9880c79d5a0d2d4a24b5fa6e55febd5d6606de15295cd
║  1a547b3b193ac9cb243556525eec629ba23cccbff22b9d7ef2335b6249136f929da34509caa28d590517f832e33d7846c87887108be2e759d47fd6c6559cfdf9
║  b1de7fe0a98ad26d11a28c6c7d6c59110d6bfbc82d1b541a9af2037e5c6c71da96fa2efb06642aca371796d75218c8b777a55b1eabbc9a80fa336dee389307e1
║  05aa62c8cd2d9ce66174221aac86e69d8d4267a2766f11ce8390978370440af130c657868c731aad52e88baa4541b297eac8c2fc43cf9d2b9f6e2689ed838023
║  683948ba64d9cc3d73dcf9bc063845f5b71d8964a3e727f1995bb4823405ee7b8ea79b93eaaa4b2251d04bc771fcde4d01b53641986c629f96f743cf3356270f
║  b0afcdbe5e8bb432eeb518828a8af162ff80a0e9af22c09d1e0c5febba63a2efe462d35b24ae2e74df36f300f42b7eace9df749054670c4b6d4ad899fa9891a0
║  91cd6f93edbf669e5d57272e1e83e449aa0e3216a0619f1c2a0f85891382a8345370cca93bba94abf482fc12b504c86b184223dfe12a4fa27e1fe1a1996727a6
║  74ae2a554ef8cd48a9d95a620ed50953eaddc66d7ed486b0d3640eec1beff9ca474b0dc181451b8073418407b7424a7221fc19ed719c55eb25d5a4ecda6472fa
║  af3e7ae36ef2ef9570dfe1627383add509727fd9a9119ac711fbe7d88eb52f14f4d580ff0ac9dbe51ba268a11adab83bc4a1ca67f924eac5e4d657cf8caadac5
║  91e54dab2d144bb4d9ddc5049da7b71f8c11e833c82402a8383fde4d35d2e8e86614da63619ef24806853ed58111ed257c892e44a833b19b36507b6ad004259b
║  a99c4a790b9ad4d678ce39b643b2721c5b8eab9715e6ec5dcee1f088d0d2f19c369f4d639004c6ef40b63d744d47078987b2133dc6dda8c619303dd54ad412e4
║  8f59484cbc2ef93cdaa0578d04b0996574c51a96ccde90b8fa79b2dcb3c4e39c4f318ab58d5c498b591301ee093bc6e77d3db2f73828f84812ea42a295bb81fe
║  b0191ae03664c7fc0ca41c622c8157d4c9437dde5dfd8e949132b108c74003b4d36752b3877f1858fc5ad0c8341c84ae0fa204e07480e2e7a94e8ebb791bbcb2
║  42589e41806ab399562b5561a9520693438038822d0f185530cf03c3811bc43b3e5d7c0bcc056f6eace5c3a67729775682b8ab1807940a0701e3bc8d4b98f707
║  8a1ac96fc902e270edbc144f34975ad1ea12f9f692ffbc15c7cb62f51ee0dddf9233dbe6fcb5cfe97d74720de2471d3650eecbb959e83e75869ef55aaeb37c3f
║  a432e8d93b7f64ec9b48a6d63068b16ceb17c659d0a45841e5655054e38233105e9131cfe70aaf794153168ddc886e6471def767cbe62d77eb753783f6e32ac3
║  8f1b8d789d867a3ece38147e38b59e90fc8e4401c86217be706577536dfa0350110e472a71a2958ebb46daa831a85b62f41371798e5297b320e6e3894ce0e4ec
║  874f6c1042241cb8298633199d954d554e01397cf2e3b611eabd39d0decac27dca044481b89de0ea1ecc58331b21c35885a45d2447713b5d4a419fa04c45fec8
║  02b0616a94c1bed9a7db48c2bfa9e4d07cffd24424146fd2fec63d7754ca1ee5193a8074024053cfceaefe17fb63020f17cc6c9ef0878d1d973d94fea9664c91
║  9bc1abef24c35b69ef951efebb8a7517f9bcd6062e9e6e8e8388a322730a1a8681c4ccec71636e96d0574dca836de3fabb7cd73420586a42091dd15f216fb8a5
║  04449228087b28f9effcbc60d1561902cfc5e72c3b85cb72686e73d03c2ec13182c4b9acfe5399db7015e42cc7f335f6807339955a63df74e0433e4892297c28
║  2fc74fa70f30deda9cb722ae0e890f575890002584ab7f6eef42dab0f173e2d4f202803d596b99241ab720b941090b28f15e6d0e35d9292126dc5e16ad0e58a7
║  324d669dcdfc304a5b676e8cc5393a4fb3c2cdd5f7162553557678afd06d7cbdf81b365768748aa2f4072d466d96d0e2fafd28373840426792979bb9bcc5de00
║  0000000000000000000000060d151d2129323f
╚═══ 1 ═══╝
*)
