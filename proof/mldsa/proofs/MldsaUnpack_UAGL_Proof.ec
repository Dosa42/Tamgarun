(*
UAGL ─ MldsaUnpack_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Bit unpacking of polynomials in ML-DSA-87 and ML-DSA-65: the loops of
   polyt1_unpack, polyt0_unpack, polyeta_unpack and polyz_unpack.

   bat m a      the byte sequence at address a
   uval f d i   value i of d bits in the byte sequence f
   un1 .. un3   the coefficient expressions of the source, one to three bytes
   *_unpack_h   r[i] = uval (bat m a) d i, or B - uval (bat m a) d i;
                memory outside r unchanged; indices inside the arrays         *)
require import AllCore IntDiv List StdOrder BitEncoding.
(*---*) import IntOrder BS2Int.
from Jasmin require import JWord JMemory JUtils.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPack_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Accumulators over a byte sequence                                          *)

lemma acb_b f j : acb (bbit f) (u_zext8 (f j)) (8 * j) 8.
proof.
move=> b; have [-> hb] := zext8_of (f j).
case: (0 <= b < 64) => hb64; last by rewrite W64.get_out 1:/# /#.
rewrite (of_int_bit (to_uint (f j)) 8) //.
case: (b < 8) => hb8 /=; last by smt().
rewrite /bbit; have -> : (8 * j + b) %/ 8 = j by smt().
have -> : (8 * j + b) %% 8 = b by smt().
by rewrite W8.get_to_uint /ibit /#.
qed.

lemma acb_bn f acc (J : W64.t) p n j :
  acb (bbit f) acc p n => 0 <= n <= 32 => p + n = 8 * j => to_uint J = n =>
  acb (bbit f) (u_or acc (u_shl (u_zext8 (f j)) J)) p (n + 8).
proof.
move=> h hn hp hJ; have [-> hb] := zext8_of (f j).
apply acb_or => //; 1..3: smt().
move=> b hb'; rewrite hp /bbit.
have ->: (8 * j + b) %/ 8 = j by smt().
have ->: (8 * j + b) %% 8 = b by smt().
by rewrite W8.get_to_uint /ibit hb'.
qed.

lemma uval_rng f d i : 0 <= d => 0 <= uval f d i < 2 ^ d.
proof.
move=> hd; rewrite /uval; have h0 := bs2int_ge0 (mkseq (fun j => bbit f (d * i + j)) d).
by have := bs2int_le2Xs (mkseq (fun j => bbit f (d * i + j)) d); rewrite size_mkseq /#.
qed.

lemma uvE f d i acc p n msk :
  acb (bbit f) acc p n => p = d * i => 0 < d <= n => d <= 32 => msk = 2 ^ d - 1 =>
  u_and acc (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> h hp hd hd2 ->; have /= h0 := W64.to_uint_cmp acc.
have := and_of (to_uint acc) d _ _; 1,2: smt().
by rewrite W64.to_uintK => ->; rewrite (acb_val _ _ _ _ d h) 1:/# /uval hp.
qed.

(* exactly d bits: no mask in the source                                      *)
lemma uvE0 f d i acc p : acb (bbit f) acc p d => p = d * i => 0 < d <= 32 =>
  acc = W64.of_int (uval f d i).
proof.
move=> h hp hd; rewrite -(uvE f d i acc p d (2 ^ d - 1) h hp) //; 1,2: smt().
have h32 := ler_weexpn2l 2 _ d 32 _ => //; 1: smt().
have h1 := exprn_ege1 d 2 _ _ => //; 1: smt().
apply W64.wordP => b hb; rewrite /u_and W64.andwE h.
rewrite (of_int_bit (2 ^ d - 1) d) //; 1,2: smt().
case: (b < d) => hbd; last by smt().
have ->: ibit (2 ^ d - 1) b; last by smt().
rewrite /ibit; have ->: 2 ^ d - 1 = (2 ^ (d - b) - 1) * 2 ^ b + (2 ^ b - 1).
+ have ->: 2 ^ d = 2 ^ (d - b) * 2 ^ b by rewrite -exprD_nneg /#.
  by ring.
have hb1 := expr_gt0 b 2 _ => //; rewrite divzMDl 1:/# (divz_small (2 ^ b - 1)) 1:/# /=.
have ->: 2 ^ (d - b) = 2 * 2 ^ (d - b - 1) by rewrite -exprS /#.
by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The coefficient expressions of the source                                  *)

lemma un1 f d i j x msk : 0 < d => 0 <= x => x + d <= 8 => msk = 2 ^ d - 1 => 8 * j + x = d * i =>
  u_and (u_shr (u_zext8 (f j)) (W64.of_int x)) (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hx hxd hm hi; have h := acb_b f j.
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by apply (uvE _ _ _ _ _ _ _ h1) => // /#.
qed.

lemma un2 f d i j j1 x y msk :
  0 < d => 0 <= x < 8 => y = 8 - x => d <= 8 + y => msk = 2 ^ d - 1 => j1 = j + 1 => 8 * j + x = d * i =>
  u_and (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
        (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hx -> hxd hm -> hi; have h := acb_b f j.
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h2 := acb_bn _ _ (W64.of_int (8 - x)) _ _ (j + 1) h1 _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by apply (uvE _ _ _ _ _ _ _ h2) => // /#.
qed.

lemma un3a f j j1 j2 x y z : 0 <= x < 8 => y = 8 - x => z = 16 - x => j1 = j + 1 => j2 = j + 2 =>
  acb (bbit f) (u_or (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
                     (u_shl (u_zext8 (f j2)) (W64.of_int z))) (8 * j + x) (24 - x).
proof.
move=> hx -> -> -> ->; have h := acb_b f j.
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h2 := acb_bn _ _ (W64.of_int (8 - x)) _ _ (j + 1) h1 _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h3 := acb_bn _ _ (W64.of_int (16 - x)) _ _ (j + 2) h2 _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by have ->: 24 - x = 8 - x + 8 + 8 by ring.
qed.

lemma un3 f d i j j1 j2 x y z msk :
  0 < d => 0 <= x < 8 => y = 8 - x => z = 16 - x => d <= 8 + z => msk = 2 ^ d - 1 =>
  j1 = j + 1 => j2 = j + 2 => 8 * j + x = d * i =>
  u_and (u_or (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
              (u_shl (u_zext8 (f j2)) (W64.of_int z)))
        (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hx hy hz hxd hm h1 h2 hi; have h := un3a f j j1 j2 x y z hx hy hz h1 h2.
by apply (uvE _ _ _ _ _ _ _ h) => // /#.
qed.

(* first bit of a coefficient at a byte boundary                              *)
lemma un2z f d i j j1 msk : 0 < d <= 16 => msk = 2 ^ d - 1 => j1 = j + 1 => 8 * j = d * i =>
  u_and (u_or (u_zext8 (f j)) (u_shl (u_zext8 (f j1)) (W64.of_int 8))) (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hm -> hi; have h := acb_b f j.
have h2 := acb_bn _ _ (W64.of_int 8) _ _ (j + 1) h _ _ _; 1..3: smt(W64.to_uint_small).
by apply (uvE _ _ _ _ _ _ _ h2) => // /#.
qed.

lemma un3z f d i j j1 j2 msk : 0 < d <= 24 => msk = 2 ^ d - 1 => j1 = j + 1 => j2 = j + 2 => 8 * j = d * i =>
  u_and (u_or (u_or (u_zext8 (f j)) (u_shl (u_zext8 (f j1)) (W64.of_int 8)))
              (u_shl (u_zext8 (f j2)) (W64.of_int 16))) (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hm -> -> hi; have h := acb_b f j.
have h2 := acb_bn _ _ (W64.of_int 8) _ _ (j + 1) h _ _ _; 1..3: smt(W64.to_uint_small).
have h3 := acb_bn _ _ (W64.of_int 16) _ _ (j + 2) h2 _ _ _; 1..3: smt(W64.to_uint_small).
by apply (uvE _ _ _ _ _ _ _ h3) => // /#.
qed.

(* without a mask                                                             *)
lemma un3n f d i j j1 j2 x y z :
  0 <= x < 8 => y = 8 - x => z = 16 - x => d = 8 + z => j1 = j + 1 => j2 = j + 2 => 8 * j + x = d * i =>
  u_or (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
       (u_shl (u_zext8 (f j2)) (W64.of_int z)) = W64.of_int (uval f d i).
proof.
move=> hx hy hz hd h1 h2 hi; have := un3a f j j1 j2 x y z hx hy hz h1 h2.
have ->: 24 - x = d by smt().
by move=> h; apply (uvE0 _ _ _ _ _ h) => // /#.
qed.

lemma un1n f d i j x : 0 <= x => 0 < d => x + d = 8 => 8 * j + x = d * i =>
  u_shr (u_zext8 (f j)) (W64.of_int x) = W64.of_int (uval f d i).
proof.
move=> hx hd hxd hi; have h := acb_b f j.
have := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have ->: 8 - x = d by smt().
by move=> h1; apply (uvE0 _ _ _ _ _ h1) => // /#.
qed.

lemma un1z f d i j msk : 0 < d <= 8 => msk = 2 ^ d - 1 => 8 * j = d * i =>
  u_and (u_zext8 (f j)) (W64.of_int msk) = W64.of_int (uval f d i).
proof. by move=> hd hm hi; have h := acb_b f j; apply (uvE _ _ _ _ _ _ _ h) => // /#. qed.

(* the stored INT32                                                           *)
lemma st_of x : -2147483648 <= x < 2147483648 => W32.to_sint (u_trunc32 (W64.of_int x)) = x.
proof. by move=> hx; rewrite trunc_of sint32_of /smod32 /#. qed.

lemma st_sub B d f i : 0 <= B <= 1048576 => 0 < d <= 20 =>
  W32.to_sint (u_trunc32 (u_sub (W64.of_int B) (W64.of_int (uval f d i)))) = bv B (uval f d) i.
proof.
move=> hB hd; rewrite /u_sub W64.of_intS' /bv; have h := uval_rng f d i _; 1: smt().
by have /= h20 := ler_weexpn2l 2 _ d 20 _ => //; [smt() | apply st_of; smt()].
qed.

lemma st_uval d f i : 0 < d <= 20 => W32.to_sint (u_trunc32 (W64.of_int (uval f d i))) = uval f d i.
proof.
move=> hd; have h := uval_rng f d i _; 1: smt().
by have /= h20 := ler_weexpn2l 2 _ d 20 _ => //; [smt() | apply st_of; smt()].
qed.

(* ------------------------------------------------------------------------- *)
(* Coefficients 0 .. n-1 written to r, the N source bytes at a unchanged      *)

op [opaque] upinv (w : int -> int) (r a N : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r 1024
  /\ (forall j, 0 <= j < N => bat m a j = bat m0 a j)
  /\ (forall k, 0 <= k < n => vc m r k = w k).

lemma upinv0 w r a N m0 : upinv w r a N m0 m0 0.
proof. by rewrite /upinv; do! split => // /#. qed.

lemma upinvS w r a N m0 m n n1 x :
  upinv w r a N m0 m n => n1 = n + 1 => disjN r 1024 a N => 0 <= n < 256 => W32.to_sint x = w n =>
  upinv w r a N m0 (storeW32 m (r + 4 * n) x) n1.
proof.
rewrite /upinv /disjN => -[hf [hb hw]] -> hd hn hx; do! split.
+ by move=> y hy; rewrite get_storeW32E hf //; smt().
+ by move=> j hj; rewrite -hb // /bat /loadW8 get_storeW32E /#.
move=> k hk; rewrite /vc (cf_store _ r r 1 n k) 1..3:/# /=.
by case: (k = n) => [->> // | ne]; apply hw; smt().
qed.

lemma upinv_end w r a N m0 m n : upinv w r a N m0 m n => 256 <= n =>
  (forall k, 0 <= k < 256 => vc m r k = w k) /\ frameN m0 m r 1024.
proof. by rewrite /upinv => -[hf [_ h]] hn; split => // k hk; apply h; smt(). qed.

(* the state at coefficient c * i + k: C iterations, b bytes and c            *)
(* coefficients each                                                          *)
op ust (w : int -> int) (N C c k : int) (_r _a : W64.t) (_m : global_mem_t)
       (r a i : W64.t) (m : global_mem_t) (s : bool) =
     r = _r /\ a = _a /\ okp _r /\ to_uint _a + N <= 18446744073709551616
  /\ disjN (to_uint _r) 1024 (to_uint _a) N /\ s /\ 0 <= to_uint i < C
  /\ upinv w (to_uint _r) (to_uint _a) N _m m (c * to_uint i + k).

lemma up_rd b w r (a i : W64.t) N m0 m n :
  upinv w r (to_uint a) N m0 m n => to_uint a + N <= 18446744073709551616 => N <= 1024 =>
  0 < b <= 13 => b * to_uint i + b <= N => forall t, 0 <= t < b =>
  loadW8 m (u_addr8 a (u_add (u_mul (W64.of_int b) i) (W64.of_int t))) = bat m0 (to_uint a) (b * to_uint i + t).
proof.
move=> h ha hN hb hL t ht; have h0 := W64.to_uint_cmp i.
rewrite (adr8i b a i N) //; move: h; rewrite /upinv => -[_ [h _]].
by rewrite -h /#.
qed.

lemma up_rd0 b w r (a i : W64.t) N m0 m n :
  upinv w r (to_uint a) N m0 m n => to_uint a + N <= 18446744073709551616 => N <= 1024 =>
  0 < b <= 13 => b * to_uint i + b <= N =>
  loadW8 m (u_addr8 a (u_mul (W64.of_int b) i)) = bat m0 (to_uint a) (b * to_uint i).
proof.
move=> h ha hN hb hL; have := up_rd b _ _ _ _ _ _ _ _ h ha hN hb hL 0 _; 1: smt().
by rewrite /u_add /=.
qed.

lemma up_rd1 w r (a i : W64.t) N m0 m n :
  upinv w r (to_uint a) N m0 m n => to_uint a + N <= 18446744073709551616 => N <= 1024 =>
  to_uint i < N => loadW8 m (u_addr8 a i) = bat m0 (to_uint a) (to_uint i).
proof.
move=> h ha hN hi; have h0 := W64.to_uint_cmp i.
by rewrite (adr8 a i N (to_uint i)) 1..3:/#; move: h; rewrite /upinv => -[_ [h _]]; apply h; smt().
qed.

lemma adr32i0 n (a i : W64.t) : 0 < n <= 13 => n * to_uint i + n <= 256 => okp a =>
  u_addr32 a (u_mul (W64.of_int n) i) = to_uint a + 4 * (n * to_uint i).
proof.
move=> hn hL ha; have := adr32i n a i hn hL ha 0 _; 1: smt().
by rewrite /u_add /=.
qed.

hoare polyt1_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt1_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (uval (bat _m (to_uint _a)) 10) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 320 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe /\ 0 <= to_uint v_i <= 64 /\
       upinv (uval (bat _m (to_uint _a)) 10) (to_uint _r) (to_uint _a) 320 _m Glob.mem (4 * to_uint v_i)).
- seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 1 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 0) (5 * to_uint v_i{hr} + 0) (5 * to_uint v_i{hr} + 1) 0 8 1023); 1..7: (done || smt()). split; first by smt().
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 0)); 1,2,4: smt(); 2: rewrite st_uval.
  seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 2 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 2) 2 6 1023); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 1)); 1,2,4: smt(); 2: rewrite st_uval.
  seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 3 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 2) (5 * to_uint v_i{hr} + 2) (5 * to_uint v_i{hr} + 3) 4 4 1023); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 2)); 1,2,4: smt(); 2: rewrite st_uval.
  seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 4 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 3) (5 * to_uint v_i{hr} + 3) (5 * to_uint v_i{hr} + 4) 6 2 1023); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 3)); 1,2,4: smt(); 2: rewrite st_uval.
  rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  by have ->: 4 * (to_uint v_i{hr} + 1) = 4 * to_uint v_i{hr} + 4 by ring.
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyeta_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 96 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 2 (uval (bat _m (to_uint _a)) 3)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 96 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 96 /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       upinv (bv 2 (uval (bat _m (to_uint _a)) 3)) (to_uint _r) (to_uint _a) 96 _m Glob.mem (8 * to_uint v_i)).
- seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 1 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 0) (3 * to_uint v_i{hr} + 0) 0 7); 1..5: (done || smt()). split; first by smt().
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 0)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 2 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 1) (3 * to_uint v_i{hr} + 0) 3 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 1)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 4 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 3 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 2) (3 * to_uint v_i{hr} + 0) (3 * to_uint v_i{hr} + 1) 6 2 7); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 2)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 4 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 3) (3 * to_uint v_i{hr} + 1) 1 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 3)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 5 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 4) (3 * to_uint v_i{hr} + 1) 4 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 4)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 4 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 6 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 5) (3 * to_uint v_i{hr} + 1) (3 * to_uint v_i{hr} + 2) 7 1 7); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 5)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 7 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 6) (3 * to_uint v_i{hr} + 2) 2 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 6)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 8 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 7) (3 * to_uint v_i{hr} + 2) 5 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 7)); 1,2,4: smt(); 2: rewrite st_sub.
  rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  by have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + 8 by ring.
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyt0_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt0_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 4096 (uval (bat _m (to_uint _a)) 13)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 416 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       upinv (bv 4096 (uval (bat _m (to_uint _a)) 13)) (to_uint _r) (to_uint _a) 416 _m Glob.mem (8 * to_uint v_i)).
- auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
  have hb: 13 * to_uint v_i{hr} + 13 <= 416 by smt().
  rewrite !(up_rd 13 _ _ _ _ _ _ _ _ h ha _ _ hb) // !(adr32i 8 _ _ _ hc hr) //.
  rewrite !(ixw 13 _ 416 _ hb) // !(ixw 8 _ 256 _ hc) //.
  rewrite (un2z (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 0) (13 * to_uint v_i{hr} + 0) (13 * to_uint v_i{hr} + 1) 8191); 1..4: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 1) (13 * to_uint v_i{hr} + 1) (13 * to_uint v_i{hr} + 2) (13 * to_uint v_i{hr} + 3) 5 3 11 8191); 1..9: (done || smt()).
  rewrite (un2 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 2) (13 * to_uint v_i{hr} + 3) (13 * to_uint v_i{hr} + 4) 2 6 8191); 1..7: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 3) (13 * to_uint v_i{hr} + 4) (13 * to_uint v_i{hr} + 5) (13 * to_uint v_i{hr} + 6) 7 1 9 8191); 1..9: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 4) (13 * to_uint v_i{hr} + 6) (13 * to_uint v_i{hr} + 7) (13 * to_uint v_i{hr} + 8) 4 4 12 8191); 1..9: (done || smt()).
  rewrite (un2 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 5) (13 * to_uint v_i{hr} + 8) (13 * to_uint v_i{hr} + 9) 1 7 8191); 1..7: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 6) (13 * to_uint v_i{hr} + 9) (13 * to_uint v_i{hr} + 10) (13 * to_uint v_i{hr} + 11) 6 2 10 8191); 1..9: (done || smt()).
  rewrite (un2 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 7) (13 * to_uint v_i{hr} + 11) (13 * to_uint v_i{hr} + 12) 3 5 8191); 1..7: (done || smt()).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 7)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 6)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 5)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 4)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 3)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 2)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 1)); 2..5: smt(st_sub).
  by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 0)); 2..5: smt(st_sub).
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyz_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyz_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 640 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 524288 (uval (bat _m (to_uint _a)) 20)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 640 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 640 /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       upinv (bv 524288 (uval (bat _m (to_uint _a)) 20)) (to_uint _r) (to_uint _a) 640 _m Glob.mem (2 * to_uint v_i)).
- auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  have hb: 5 * to_uint v_i{hr} + 5 <= 640 by smt().
  rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (up_rd0 5 _ _ _ _ _ _ _ _ h ha _ _ hb) //.
  rewrite (adr32i 2 _ _ _ hc hr) // (adr32i0 2 _ _ _ hc hr) //.
  rewrite !(ixw 5 _ 640 _ hb) // !(ixw 2 _ 256 _ hc) // !mulc 1..6:/#.
  rewrite (un3z (bat _m (to_uint _a)) 20 (2 * to_uint v_i{hr}) (5 * to_uint v_i{hr}) (5 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 2) 1048575); 1..5: (done || smt()).
  rewrite (un3n (bat _m (to_uint _a)) 20 (2 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 2) (5 * to_uint v_i{hr} + 3) (5 * to_uint v_i{hr} + 4) 4 4 12); 1..7: (done || smt()).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr} + 1)); 2..5: smt(st_sub).
  by apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr})); 2..5: smt(st_sub).
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyeta_unpack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 128 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 4 (uval (bat _m (to_uint _a)) 4)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 128 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 128 /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       upinv (bv 4 (uval (bat _m (to_uint _a)) 4)) (to_uint _r) (to_uint _a) 128 _m Glob.mem (2 * to_uint v_i)).
- seq 3 : (ust (bv 4 (uval (bat _m (to_uint _a)) 4)) 128 128 2 1 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
    have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
    rewrite (up_rd1 _ _ _ _ _ _ _ _ h ha _ hn) // (adr32i0 2 _ _ _ hc hr) // mulc 1..3:/#.
    split; first by smt().
    rewrite (un1z (bat _m (to_uint _a)) 4 (2 * to_uint v_i{hr}) (to_uint v_i{hr}) 15); 1..3: (done || smt()). split; first by smt().
    by apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr})); 1,2,4: smt(); 2: rewrite st_sub.
  rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  rewrite (up_rd1 _ _ _ _ _ _ _ _ h ha _ hi1) // (adr32i 2 _ _ _ hc hr) // !(ixw 2 _ 256 _ hc) //.
  rewrite (un1n (bat _m (to_uint _a)) 4 (2 * to_uint v_i{hr} + 1) (to_uint v_i{hr}) 4); 1..4: (done || smt()).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  by apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr} + 1)); 1,2,4: smt(); 2: rewrite st_sub.
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaUnpack_UAGL_Proof.ec ◇
║  kapsam ─ 29871 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  736cbb50aed583e4bc0140797389d0c540ce89c334b858a3eda1eb360aa815649f38d89e2b5a8ddb5b0f3bd8110625438bc979ee91b778600a48d05303886b04
║
║  485c0e8094a495c05ecaacbf83e4236736247b276cd43d9b648db137da28987d8d2410664d4d9b8fd36bdc7d09fba6a6d1d2ec3db6a5257f1307486d5e14b624
║  0faaa33dbf5f37a072aeabb23e361302479d2acf5634c21aaa0ce4d3c0da9a3d00110d60f705ade87486a4a954ae87ea9ef3c5799f9252a24baf4a99f3aa1ad2
║  809bd8af67518fc4f314f16dc94215c0c1ae4b3966a71c5ef16f8b64b1f7f08aca8289c4ec1e52dc179ea1017245d8232bee98f2ae1a470695233956c15697fa
║  b8132e1f1b455b3cc1753393c1aec7ae60756f5a991f6b3a02e2e051fa58ef321af9ea0d3f17605524691ceda9fc9984a6894ce6ee21087c2ab2a0183b6ef813
║  9d2e2136e43eb1b58174637ed0ec332ea4633fc5c1e4ddd6b5066b2ac90c3e88ef21cde3866a60c7b449e36b37bf51586625bea5360d3bafe3659b40b7e471a1
║  0203b3a343b2877d5a9b7e213caf0a9c5c135870c2adf3054a072480b8d94698bab82a9097373addf70db79583cceea60e0bd8cdb415a85b0ca6019c5715bf9c
║  c13a452f003ff17d12c3f0a11b33c22f3a769025b6bdca6f3fca5bf42fead86fcde345c784af40386e60191788f7cf53d8c2b376363c35cc7834794264db359f
║  3fa0cf07891aed239b28e740bd79a970bc6f4147fd7285172439b489e05f6b3101faf65ec45100b2159e50679e615c4b4ba85f1b190d333550f6b5edf92f2702
║  b4576a676441b24aac9fe2a846fc93b5a511188c908381593498fc8330d47c3e8d56871a11b8c4b72a82c9c086a10d3a5f66a229507bc83d9a9fdf3fe3446a18
║  10272784dbb683927ba173d1e6e904f93f1324810a52bd88809239d516be848bb27d2d45bbc3884d9f97c23171498d68514722e45ca2b94a071e7e0f0be7d925
║  500eb3c2337c3c5ab5d4a492e7aedb338562940c17b647dadf7f6ff9ba7739a7ec92ef4abe03ce2040869c9cb75d6255425716c11445e71dea6028d225fca386
║  ed2665724168299be25c62076ebb7dd9bd73d7961956afbf38761600807ad8d751a7b1c3981229b33091da215c7081e45823e60343314e4720ff0daf546d37bb
║  b148ffc43eeb9e86b8b69e421050be138fc0d88d4481c745f8ee60356d6b093dd1e5cf2913fb0f545f5a1104cb0af4cd67db008dfaaeed96eb5ca2cb7b52fb32
║  1300b4b5f1d08d07c105ee6bb2db8f57dbdb4d977268119c9ec08f23a9feb76a92d27994c8d2b8ce1f40362e70e0b0e19c611da32535004a38d4a59f1149c3aa
║  904248f463b64814d7b31caea836ef49b74896502c3b605cf90b5ac20218d1bb3578f2728ef763c8597e850b22ad312a5c685f83afd13ca6b6779c6f801a2a57
║  b6aff416b81f1f73edbd72a1fcd70ead57041f88729bd7d8002b1a5a260f3962062d1aa44268d55e899615112ec17b6df8a2e6caf040464ad79fdadbdffdea91
║  208d7e917db9cc94ce9f15ec60da83c287c5e1c823b0e001ab29ba2e4a4af02b460864d3b011bcb6a576e58adda313fb18c808194417689696b6fedacb32d628
║  665008020ae0c7b8968bc0bc13b1f1f7247ccd93125a7b3eaaa58fbb714f4998caf6c51efa3a2c2f6bf5b539a0e81df490be3275841a39dabf8c254aed4a1ba5
║  f1ad135c53caba6ee2f89d83ecef6204a333bf0d88bec2a616b454af089c18c5b782d2c8c0646cc2a1b817fbc533a4ae6a1b6bfd0e6d6bffb189c4602ddf919a
║  699b46a2544853a6499668e3244cd111fb1b247da361108833f32dd104b1cce491150bb99264f040b28edc9a450c8c79764339fa729701e3ca50889df5f26156
║  f10263c3ca8dbbd3882ee2178364785ee9ec560f749c3cfcb26322ec00f1a9d695bb5284a0e8cd93aaa16df666725a7660ae652f7cb020cbbbdf4616980669a9
║  f7c5caec588d91083a3c3c22f085beb38f89ef5ea229e66d869d2f543e9e9ceb8f3e16e01f30ff42f84f49b7ca16b3d1bd0c9c01767fd09aec79bd60892b99ef
║  70d99b2f51608eee5d616e50e0bc95a36203832df1cd2087eb8031e1259af440456d3b0d30c5f0e7637d084098d948cc6e5762ca6386c2d71de5df1e3aa039dd
║  31812ebe8c546bee769bfbd1643450e35f8c9ec83583a3724688889682def759f49cff54a50c52d2bbd32183d5879b660a094dbf88e8a92800f2af2c1e0b045a
║  41cc82166658785d0448f1d8f9b68415b12dae7cc9740074b8e9c2519bb4c44b2f3b99905fc7d5a4362012ae4370e2ea686877c247a4035aaca48060a7d3d9fe
║  dc094ed91a70a4af562d820b236aa66012acafd1a63a7237676321eec8512a967d2a5275dc17b493d58b77988c7873a30b0627c42a33f6843aea486134c71832
║  44916e982a8bef2c16459e16da0884d9b1d7ad263fb608421c7aef1cd81004557f4230109bd5b64f7e0f923150c7faefd9748aec649914fa3c52253270f3a8b5
║  1250c12f49e9e080e1ff8d088f056497c743fd5e12be91d73e440a211a65a90de321cabc094563997971dafc29ebec50dff72af44d2d3907943e290da55aa7ec
║  07fb9a6b46900af553118b7ca1779ff20698baf0c3b72091db15bec8f03448a22c79b8a16fccab29f7ad431398980266d4163f3fbe04c97b97a8836c4ec1c417
║  219936e489f34f25a60283aeb45df548f69ce122af7eaf0a5148a613bcdaf3b295031a003005825dddd204d986cc35c5fcc429e5e29bd53ea5286b81c12b51a3
║  b36499c0b7e39883dd81bd2b789cfe206f551e17f8e7c83519d057c8a6eb4a8f50d6679a17406bc553768d59cbfa7ec9ac926ab183917311d3bba475c773af2e
║  19e90a443490c0557e6e398eee96b6ed4a2f26fd0532e9ceee8191a3e7d4fdc998a43a222a0ed42a75256db3a6502f330a3f6ba99a6b327d2ba7cb3891d4b297
║  2b46ddb49ab274d95dadc11d4e9a4c88d57dbde708e08c3e9b36b40aff92780291f56b6f49e7aef6632f5bff3da86b91dfee434a96e5768b1f71e4fc6fe97d67
║  f4608fc9b1a4c21066687271b440e3072de8448a699e9bd7c74f221f32d9beeaa5634f546487f65a6895b6154d11dc9bfbdf434c13b734dc90cd6b07228cf91e
║  9ea903179060f5d2f52dc406e75bfd5bef3030084aa7c5f877d65f3a2866f6e0bfab9eed7e19cd032e3de27b7393b77784e1f8f7b4ca4ffbc4914b039a5bd85b
║  8c9917b7835de0304bb69367ef253a16151445761f210712e769346529d20201bd50e2abcd4f183fbb3a7fb5b2165ef26b95c271f8eb5a4db0e0fd55ae5b036b
║  7812c982d6ee77972d9b3ab656ff846cdd356da94262d026a6e3de99dc3c9087ea0642a00fe3dd0e428e84fc856a2cc8ac2f4c28095d10c69115bd2b93fd8e23
║  e18ef9c54ee1cf99b44698caeb4c3948c46ee2006fc1d027e172462d45c4a7bee5be19dd5e24c500847900c9ffd1eef7bc155112b0405916e3cd59941de79d77
║  173ab3b72f320077fbb7c24b39c4061c0b1927f182fa4846edde7f44c21f30d64d607dc33bcb1b22f11fbf581153b36a83f950a9e1a1bf3a0e34f64fed25f877
║  0b91bb5d9636cd77ae1bd697fa6a45de95d6a95b5277f81dd2e55fa903e228573a8367390e1af8bc3736979bd64637dca0bb234f51e925b1f4ce123e6bb6996c
║  4e06406a41c69e6b5a656e608aa4b7d832ed683cb66a49b60afb7087aaa95012dd99737c326aea1b7a6753a0be77fbb4c2e6a98da14e9c781e6fcdfba4e96e8b
║  16b678799d7c89ed0fa6c7ed00587b7bf309b94f16f522db87794d940ea7797d776660d7c0196b29c7f47aaa82eb4bf01b66b1913a19d5d9278cdc05ddde6f5d
║  1ee5a5b27caf6a7de2e734341e9ef520b6340d49ca7752aa80fb3179521ac31a50f12cb2ffdba9eaecae174aca6184d8119ee4dd85e296d4641393bea23550d2
║  64c706ec8a40d1a849adcaf1404c059e3c42ecd91cae8c7648e92b5245a4a6f6d937bab4f64cd6f28ff99d6e4b7e48c4c6dd7d809dbd73e2b279c9639007f157
║  d6336311ee5465ef6eda78d250a233610f5715f32b9964d0ed4055eb574acd6d1e4c00e55f82e7d7ba3703f813cd1e30d52c88012b06706c7be09d427c33db1e
║  3702db581e811a70e0cd260ee93379173c7d6c15af475325dd888a2ed486c3c0cfc1434c38e1a35add9ec39dc3c85c1e04ab309db6a3287623a816e09ca6acbd
║  b875dced69add5d3b07e71b78f3b24a651078f34b73571ec3dffb314da3ae99a5af9779efd6ed6f160d712e1a177fde87c225dd26958a58f66227f21aef95e0a
║  70bb62c8646a9222b56599946a75acb2b3e6a9001df872e98c2530e5b29596bbde9187b7b105a67fd86e296b31853c3be9cc2346221d54ed85388f3b83de7f1b
║  71b70844dbd910db487e8246d6dfe8020c6866e75153ee8b78a0280ac5203601955aeca92be35a14bde9076838739a7fd95d1ad127d735729f63b406daddc368
║  33be7ad3f6df71e2246e519d583036b62f043c0b3d907be8199159c5db786ba40a4afbb5788d7cf1b9cc0ebea1e7249ba82b2876251b9171107af234f123e63e
║  df05205e61411934fae5fe1fc4748b38785a94d4ec818df20d8a4531b0fdf09fc9e994c234b9ba76f1507df0c140ee610ff3f63da8ac85a5da9b44d21817b9df
║  4f1cf734335c617058814a9a64a3a5d22648624c6a8e7681aac058007a633d085fd30aa315d0590e71ea8a644457c5ff283cb4cca4ea7c36d060ac9450749af1
║  b0a08626f7db1419ae4bd617f4c9389f3385270b80ae31f833e4ad9781dcff5102a69a1394995fd9e806c67396562415120c7c5d54a357ca7b7ea58623a156ff
║  f3270b8497d4960d7945ae310d4cdedf3c570ede601fbd3e39091331b039867e79b0af2fd99c9c44633c6733d755b369a7fd733bec995bfa978d8b252a851cec
║  650aa91cb45d27ddab4f69551dbf06b07813ad83e5b55fbfe6a5bb7f905e945d52d5367b427ab104d83767449fd140ad80f4319b8fc458098ed22b18a4865c63
║  58295cf2235ca20add5c8b8c268d9b7d8e4aeeec62d542abe140d70f89bbc22eee681ec1d0081f7761fa3b7c8196f2185b5ac5a1a9aaa35cbba299b83be4d9c3
║  6a1d72b02386252da897690cb3211f6841f8d7a588a6816ed9eae2edf78dcee8774f5aae76c862c6c8c7381824aa282c1299ca278a4b58835935d7fe79db86ef
║  9b5983ad41b5f2bcd237bdb502f0db05e656c23831a42fce545f7fce0b1690b1a395060e63c14471060a2911f8b20bda005c8f3f17f0cb89c17c80e50290dde8
║  91ba46739fb7f83f6d7d678801fc88e64fd0525d1e74baf23fae71a1805b97834960517d33fd1417a8fb3b14bd135d43bca0c46cf50be6909b107e088cccb869
║  7346cd45b5db398de0615918827c4db0c16e5122a2e4cc95ce9c494810585161c448ce6e99fa9e5b874c85b92c9b261cf9285474fb2601483994db8615b52a78
║  40bac6461067603caefdf617651a6b2a08a363df314b0afb6c790d0d25e452ff3f45cf535e6e1be67a37be8e00169958f33b226208cb0d8577faa26a0eec3d95
║  ed2a9bad956050c29a533f6af243031cf744afad64373a6879cea0f502ce5d41ae46f85c5ba54bf60cb91cb02bcdee0a60a63791a283b5b44fa7030f7f6cae93
║  dd6aca5c6655f8be82b36cba947959e8d506a5c1982b3a9f90625adb7bb6e63bbd404a860c90f08f5f54f649236bf4bfefd399d00115bd4afd0e89c038d165bc
║  0a5c92876fc40d23c61affc1cdeefcd185251baf9ef11461b318dffdc4cd43395407c47febbe1fe62f74e23e7419ae6361a5963db48236692a6610d4d0435a0b
║  302f31fb1f673c61d6cf75aab8f888b109c911e28c36c2928f890210ac89dcd5c41783fbd3a4b07e3ba531cc149935214f4801edb6311631bef6911e2cb9cafb
║  c9522a7c0cd664ed191638bf3b2ef2784f99395ddf7b3d8ec6d2f7c5aba371b103356de5cff3026080d7f0e4738e073bb7872886a2c19f27575011c9b9438b68
║  0ac01cac8f7e5d42cd0e42c5eca587ec3b2f1c78f7894b31992ccce44a4930b54c86bc08e976e99a5e18f0b842f685b4154f1a0be327052d72a3073ac2334e50
║  606b307a9340967ef15a0aa40768f9d71b84ef736c806e0ffb1bf587193dadae2c46639054a252aaf0cdb5f559596c361d09283fd3408e1c77ba4cd958d0ec8a
║  cc057febf7d96a19d8ca4b09d20dd4678d14f2780406c1824bbe6a0de7458ca2e7894ea34657ffcad212298a0a7e79aacca22e1df449da7f15d3960402784211
║  80d5308eee23df33d1b32150b073468314bad0c46885ec7ae6f061aefd85ee89565ba98a8226b9fd2977d2f1cea867709c40435e116f01d75a5550234f99e8e0
║  07c6b390264b364c26b0c16aa0bac469f6d5a1ab5572dd0bc456586dc8009d6866732bba573c34f374f5d779ff5769bbea12b87c35a54ee371da1409c27e6a67
║  34548081cad5d7fe2931374c5672d8e8f8ff156189acd1e8f5f81a3e6994b7e7595f7795bfc3db4673bb1a33b1e5ef495254a9b5f80000000000000000000000
║  000000000000000000000008121a20272a2f35
╚═══ 1 ═══╝
*)
