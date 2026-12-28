(*
UAGL ─ MldsaPack_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Bit packing of polynomials in ML-DSA-87 and ML-DSA-65: the loops of
   polyt1_pack, polyt0_pack, polyeta_pack, polyz_pack and polyw1_pack.

   cst          the bit stream of the values v 0, v 1, ... with d bits each
   sby          byte j of a bit stream
   uval         value i of d bits in a byte sequence
   by0 .. by3   the byte expressions of the source, one to four coefficients
   pkinv        loop invariant: bytes 0..n-1 of r written, the rest of memory
                unchanged
   *_pack_h     r[0..32d-1] = sby (cst d v), v = the coefficients or B minus
                the coefficients; memory outside r unchanged; indices inside
                the arrays                                                    *)
require import AllCore IntDiv List StdOrder BitEncoding.
(*---*) import IntOrder BS2Int BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof.
require import MldsaPoly_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Streams                                                                    *)

op sby (s : int -> bool) (j : int) : W8.t = W8.init (fun b => s (8 * j + b)).
op cst (d : int) (v : int -> int) (j : int) : bool = ibit (v (j %/ d)) (j %% d).
op uval (f : int -> W8.t) (d i : int) : int = bs2int (mkseq (fun j => bbit f (d * i + j)) d).

op vrng (d : int) (v : int -> int) = forall k, 0 <= k < 256 => 0 <= v k < 2 ^ d.

lemma cstE d v k b : 0 < d => 0 <= b < d => cst d v (d * k + b) = ibit (v k) b.
proof.
move=> hd hb; rewrite /cst (mulzC d k) divzMDl 1:/# (divz_small b) 1:/#.
by rewrite modzMDl (modz_small b) /#.
qed.

(* coefficient k alone, and coefficient k appended to an accumulator          *)
lemma acb_c d v k : 0 < d <= 32 => vrng d v => 0 <= k < 256 =>
  acb (cst d v) (W64.of_int (v k)) (d * k) d.
proof.
move=> hd hv hk b; case: (0 <= b < 64) => hb; last by rewrite W64.get_out 1:/# /#.
rewrite (of_int_bit (v k) d) //; 1: smt(); 1: by apply hv.
case: (b < d) => hbd /=; [by rewrite cstE /# | smt()].
qed.

lemma acb_n d v acc p n k (J : W64.t) :
  0 < d <= 32 => vrng d v => 0 <= k < 256 => acb (cst d v) acc p n =>
  0 <= n <= 32 => p + n = d * k => to_uint J = n =>
  acb (cst d v) (u_or acc (u_shl (W64.of_int (v k)) J)) p (n + d).
proof.
move=> hd hv hk h hn hp hJ; apply acb_or => //; 1..4: smt().
+ by apply hv.
by move=> b hb; rewrite hp cstE /#.
qed.

lemma acb_t8 s acc p n : acb s acc p n => 8 <= n => u_trunc8 acc = W8.init (fun b => s (p + b)).
proof. by move=> h hn; apply W8.wordP => b hb; rewrite trunc8_bit // W8.initiE //= h /#. qed.

lemma sbyE s p j : p = 8 * j => W8.init (fun b => s (p + b)) = sby s j.
proof. by move=> ->. qed.

(* the byte expressions of the source                                         *)
lemma by0 d v k j : 8 <= d <= 32 => vrng d v => 0 <= k < 256 => d * k = 8 * j =>
  u_trunc8 (u_and (W64.of_int (v k)) (W64.of_int 255)) = sby (cst d v) j.
proof.
move=> hd hv hk hj; have h := acb_c d v k _ hv hk; 1: smt().
by rewrite (acb_byte _ _ _ _ h) 1:/#; apply (sbyE (cst d v) (d * k) j hj).
qed.

lemma byn d v acc p n j : acb (cst d v) acc p n => 8 <= n => p = 8 * j =>
  u_trunc8 (u_and acc (W64.of_int 255)) = sby (cst d v) j.
proof. by move=> h hn hj; rewrite (acb_byte _ _ _ _ h) //; apply (sbyE (cst d v) p j hj). qed.

lemma by1 d v k x j : 0 <= x < d => d <= 32 => 8 <= d - x => vrng d v => 0 <= k < 256 =>
  d * k + x = 8 * j =>
  u_trunc8 (u_and (u_shr (W64.of_int (v k)) (W64.of_int x)) (W64.of_int 255)) = sby (cst d v) j.
proof.
move=> hx hd hd8 hv hk hj; have h := acb_c d v k _ hv hk; 1: smt().
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by rewrite (acb_byte _ _ _ _ h1) 1:/#; apply (sbyE (cst d v) (d * k + x) j hj).
qed.

lemma by2 d v k k1 x y j : 0 <= x < d => d <= 32 => y = d - x => 8 <= y + d => vrng d v =>
  0 <= k => k1 = k + 1 => k1 < 256 => d * k + x = 8 * j =>
  u_trunc8 (u_and (u_or (u_shr (W64.of_int (v k)) (W64.of_int x))
                        (u_shl (W64.of_int (v k1)) (W64.of_int y))) (W64.of_int 255))
  = sby (cst d v) j.
proof.
move=> hx hd -> hd8 hv hk -> hk1 hj; have h := acb_c d v k _ hv _; 1,2: smt().
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h2 := acb_n d v _ _ _ (k + 1) (W64.of_int (d - x)) _ hv _ h1 _ _ _; 1..4: smt(); 1: by rewrite to_uint_small /#.
by rewrite (acb_byte _ _ _ _ h2) 1:/#; apply (sbyE (cst d v) (d * k + x) j hj).
qed.

lemma acb2 d v k k1 (J1 : W64.t) : 0 < d <= 8 => vrng d v => 0 <= k => k1 = k + 1 => k1 < 256 => to_uint J1 = d =>
  acb (cst d v) (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) J1)) (d * k) (d + d).
proof.
move=> hd hv hk -> hk1 h1; have h := acb_c d v k _ hv _; 1,2: smt().
by apply (acb_n d v _ _ _ (k + 1) J1 _ hv _ h); smt().
qed.

lemma by2w d v k k1 j : 4 <= d <= 8 => vrng d v => 0 <= k => k1 = k + 1 => k1 < 256 => d * k = 8 * j =>
  u_trunc8 (u_and (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) (W64.of_int d))) (W64.of_int 255))
  = sby (cst d v) j.
proof.
move=> hd hv hk hk1 hk2 hj; have h := acb2 d v k k1 (W64.of_int d) _ hv hk hk1 hk2 _; 1: smt(); 1: by rewrite to_uint_small /#.
by apply (byn _ _ _ _ _ _ h) => // /#.
qed.

(* four bits per coefficient, without the mask                                *)
lemma by2x v k k1 j : vrng 4 v => 0 <= k => k1 = k + 1 => k1 < 256 => 4 * k = 8 * j =>
  u_trunc8 (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) (W64.of_int 4))) = sby (cst 4 v) j.
proof.
move=> hv hk hk1 hk2 hj; have h := acb2 4 v k k1 (W64.of_int 4) _ hv hk hk1 hk2 _ => //.
by rewrite (acb_t8 _ _ _ _ h) //; apply (sbyE (cst 4 v) (4 * k) j hj).
qed.

(* the three bytes of eight 3-bit values                                      *)
lemma by3_0 v k k1 k2 j : vrng 3 v => 0 <= k => k1 = k + 1 => k2 = k + 2 => k2 < 256 => 3 * k = 8 * j =>
  u_trunc8 (u_and (u_or (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) (W64.of_int 3)))
                        (u_shl (W64.of_int (v k2)) (W64.of_int 6))) (W64.of_int 255)) = sby (cst 3 v) j.
proof.
move=> hv hk -> -> hk2 hj; have h := acb2 3 v k (k + 1) (W64.of_int 3) _ hv hk _ _ _ => //; 1: smt().
have h2 := acb_n 3 v _ _ _ (k + 2) (W64.of_int 6) _ hv _ h _ _ _ => //; 1,2: smt().
by apply (byn _ _ _ _ _ _ h2).
qed.

lemma by3_1 v k k1 k2 k3 j :
  vrng 3 v => 0 <= k => k1 = k + 1 => k2 = k + 2 => k3 = k + 3 => k3 < 256 => 3 * k + 2 = 8 * j =>
  u_trunc8 (u_and (u_or (u_or (u_or (u_shr (W64.of_int (v k)) (W64.of_int 2)) (u_shl (W64.of_int (v k1)) (W64.of_int 1)))
                              (u_shl (W64.of_int (v k2)) (W64.of_int 4)))
                        (u_shl (W64.of_int (v k3)) (W64.of_int 7))) (W64.of_int 255)) = sby (cst 3 v) j.
proof.
move=> hv hk -> -> -> hk3 hj; have h := acb_c 3 v k _ hv _; 1,2: smt().
have h0 := acb_shr _ _ (W64.of_int 2) _ _ 2 h _ _ _ => //.
have h1 := acb_n 3 v _ _ _ (k + 1) (W64.of_int 1) _ hv _ h0 _ _ _ => //; 1,2: smt().
have h2 := acb_n 3 v _ _ _ (k + 2) (W64.of_int 4) _ hv _ h1 _ _ _ => //; 1,2: smt().
have h3 := acb_n 3 v _ _ _ (k + 3) (W64.of_int 7) _ hv _ h2 _ _ _ => //; 1,2: smt().
by apply (byn _ _ _ _ _ _ h3).
qed.

lemma by3_2 v k k1 k2 j : vrng 3 v => 0 <= k => k1 = k + 1 => k2 = k + 2 => k2 < 256 => 3 * k + 1 = 8 * j =>
  u_trunc8 (u_and (u_or (u_or (u_shr (W64.of_int (v k)) (W64.of_int 1)) (u_shl (W64.of_int (v k1)) (W64.of_int 2)))
                        (u_shl (W64.of_int (v k2)) (W64.of_int 5))) (W64.of_int 255)) = sby (cst 3 v) j.
proof.
move=> hv hk -> -> hk2 hj; have h := acb_c 3 v k _ hv _; 1,2: smt().
have h0 := acb_shr _ _ (W64.of_int 1) _ _ 1 h _ _ _ => //.
have h1 := acb_n 3 v _ _ _ (k + 1) (W64.of_int 2) _ hv _ h0 _ _ _ => //; 1,2: smt().
have h2 := acb_n 3 v _ _ _ (k + 2) (W64.of_int 5) _ hv _ h1 _ _ _ => //; 1,2: smt().
by apply (byn _ _ _ _ _ _ h2).
qed.

(* ------------------------------------------------------------------------- *)
(* Output bytes in memory: r[0..n-1] written, the rest of memory unchanged    *)

op [opaque] pkinv (s : int -> bool) (N r : int) (m0 m : global_mem_t) (n : int) =
  frameN m0 m r N /\ forall j, 0 <= j < n => bat m r j = sby s j.

lemma pkinv0 s N r m0 : pkinv s N r m0 m0 0.
proof. by rewrite /pkinv; split => // /#. qed.

lemma pkinvS s N r m0 m n n1 w :
  n1 = n + 1 => 0 <= n < N => w = sby s n => pkinv s N r m0 m n =>
  pkinv s N r m0 (storeW8 m (r + n) w) n1.
proof.
rewrite /pkinv => -> hn -> -[hf h]; split; first by apply frameN_store8.
by move=> j hj; rewrite bat_store; case: (j = n) => [->> // | ne]; apply h; smt().
qed.

lemma pkinv_cf s N r m0 m n a j :
  pkinv s N r m0 m n => disjN r N a 1024 => 0 <= j < 256 => loadW32 m (a + 4 * j) = cf m0 a j.
proof. by rewrite /pkinv => -[hf _] hd hj; rewrite -/(cf m a j) !cf_coefs // (coefs_frameN _ _ _ _ _ hf). qed.

op bytes (m : global_mem_t) (p n : int) : W8.t list = mkseq (bat m p) n.

lemma pkinv_end s N r m0 m n : pkinv s N r m0 m n => N <= n =>
  bytes m r N = mkseq (sby s) N /\ frameN m0 m r N.
proof. by rewrite /pkinv => -[hf h] hn; split => //; apply eq_in_mkseq => j hj; apply h; smt(). qed.

(* the words n * i + t, 0 <= t < n, as indices and in addresses               *)
lemma ixw n (i : W64.t) L : 0 < n <= 13 => n * to_uint i + n <= L => L <= 1024 =>
  forall t, 0 <= t < n =>
  to_uint (u_add (u_mul (W64.of_int n) i) (W64.of_int t)) = n * to_uint i + t.
proof.
move=> hn hL hL2 t ht; have h0 := W64.to_uint_cmp i.
have e := mulc n i _ _ _; 1..3: smt().
by rewrite uaddc 1,2:/# e.
qed.

lemma adr8 (r x : W64.t) (n k : int) :
  to_uint r + n <= 18446744073709551616 => to_uint x = k => 0 <= k < n => u_addr8 r x = to_uint r + k.
proof. by move=> h <- hk; rewrite addr8 /#. qed.

lemma adr8i n (r i : W64.t) L : 0 < n <= 13 => n * to_uint i + n <= L => L <= 1024 =>
  to_uint r + L <= 18446744073709551616 => forall t, 0 <= t < n =>
  u_addr8 r (u_add (u_mul (W64.of_int n) i) (W64.of_int t)) = to_uint r + (n * to_uint i + t).
proof.
move=> hn hL hL2 hr t ht; have h0 := W64.to_uint_cmp i.
by have e := ixw n i L hn hL hL2 t ht; rewrite addr8 ?e // /#.
qed.

lemma adr32i n (a i : W64.t) : 0 < n <= 13 => n * to_uint i + n <= 256 => okp a =>
  forall t, 0 <= t < n =>
  u_addr32 a (u_add (u_mul (W64.of_int n) i) (W64.of_int t)) = to_uint a + 4 * (n * to_uint i + t).
proof.
rewrite /okp => hn hL ha t ht; have h0 := W64.to_uint_cmp i.
by have e := ixw n i 256 hn hL _ t ht => //; rewrite addr32 ?e // /#.
qed.

(* coefficient j as an integer, and its reads in the packing loops            *)
op vc (m : global_mem_t) (a j : int) : int = W32.to_sint (cf m a j).

lemma pk_rd n s N r m0 m k (a i : W64.t) :
  pkinv s N r m0 m k => disjN r N (to_uint a) 1024 => okp a =>
  0 < n <= 13 => n * to_uint i + n <= 256 => forall t, 0 <= t < n =>
  u_sext32 (loadW32 m (u_addr32 a (u_add (u_mul (W64.of_int n) i) (W64.of_int t))))
  = W64.of_int (vc m0 (to_uint a) (n * to_uint i + t)).
proof.
move=> h hd ha hn hL t ht; have h0 := W64.to_uint_cmp i.
by rewrite (adr32i n a i hn hL ha t ht) (pkinv_cf _ _ _ _ _ _ _ _ h hd) /#.
qed.

lemma pk_rd0 n s N r m0 m k (a i : W64.t) :
  pkinv s N r m0 m k => disjN r N (to_uint a) 1024 => okp a =>
  0 < n <= 13 => n * to_uint i + n <= 256 =>
  u_sext32 (loadW32 m (u_addr32 a (u_mul (W64.of_int n) i))) = W64.of_int (vc m0 (to_uint a) (n * to_uint i)).
proof.
move=> h hd ha hn hL; have := pk_rd n _ _ _ _ _ _ _ _ h hd ha hn hL 0 _; 1: smt().
by rewrite /u_add /=.
qed.

(* B - x, masked to d bits                                                    *)
op bv (B : int) (v : int -> int) (k : int) : int = B - v k.

lemma bvE d B msk v k : 0 < d <= 32 => msk = 2 ^ d - 1 => vrng d (bv B v) => 0 <= k < 256 =>
  u_and (u_sub (W64.of_int B) (W64.of_int (v k))) (W64.of_int msk) = W64.of_int (bv B v k).
proof.
move=> hd -> hv hk; have := hv k hk; rewrite /bv => hb.
have /= h32 := ler_weexpn2l 2 _ d 32 _ => //; 1: smt().
by rewrite /u_sub W64.of_intS' and_of 1,2:/# pmod_small.
qed.

lemma bvE0 B v k : u_sub (W64.of_int B) (W64.of_int (v k)) = W64.of_int (bv B v k).
proof. by rewrite /u_sub W64.of_intS'. qed.

hoare polyt1_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
    vrng 10 (vc _m (to_uint _a)) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 320 = mkseq (sby (cst 10 (vc _m (to_uint _a)))) 320 /\
        frameN _m Glob.mem (to_uint _r) 320 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
       vrng 10 (vc _m (to_uint _a)) /\ UGhost.safe /\ 0 <= to_uint v_i <= 64 /\
       pkinv (cst 10 (vc _m (to_uint _a))) 320 (to_uint _r) _m Glob.mem (5 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
  have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
  rewrite !(pk_rd 4 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 5 _ _ 320 _ hb _ hr) //.
  rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (vc _m (to_uint _a)) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (5 * i + 4)); 1,2: smt(); 1: by apply (by1 10 v (4 * i + 3) 2); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 3)); 1,2: smt(); 1: by apply (by2 10 v (4 * i + 2) (4 * i + 3) 4 6); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 2)); 1,2: smt(); 1: by apply (by2 10 v (4 * i + 1) (4 * i + 2) 6 4); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 1)); 1,2: smt(); 1: by apply (by2 10 v (4 * i + 0) (4 * i + 1) 8 2); smt().
  by apply (pkinvS _ _ _ _ _ (5 * i + 0)); 1,2: smt(); 1: by apply (by0 10 v (4 * i + 0)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyt0_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt0_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
    vrng 13 (bv 4096 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 416 = mkseq (sby (cst 13 (bv 4096 (vc _m (to_uint _a))))) 416 /\
        frameN _m Glob.mem (to_uint _r) 416 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
       vrng 13 (bv 4096 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       pkinv (cst 13 (bv 4096 (vc _m (to_uint _a)))) 416 (to_uint _r) _m Glob.mem (13 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
  have hb: 13 * to_uint v_i{hr} + 13 <= 416 by smt().
  rewrite !(pk_rd 8 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 13 _ _ 416 _ hb _ hr) //.
  rewrite !(ixw 13 _ 416 _ hb) // !(ixw 8 _ 256 _ hc) //.
  rewrite !(bvE 13 4096 8191 _ _ _ _ hv) // 1..8:/#.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 4096 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (13 * i + 12)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 7) 5); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 11)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 6) (8 * i + 7) 10 3); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 10)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 6) 2); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 9)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 5) (8 * i + 6) 7 6); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 8)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 4) (8 * i + 5) 12 1); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 7)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 4) 4); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 6)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 3) (8 * i + 4) 9 4); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 5)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 3) 1); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 4)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 2) (8 * i + 3) 6 7); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 3)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 1) (8 * i + 2) 11 2); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 2)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 1) 3); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 1)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 0) (8 * i + 1) 8 5); smt().
  by apply (pkinvS _ _ _ _ _ (13 * i + 0)); 1,2: smt(); 1: by apply (by0 13 v (8 * i + 0)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyz_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyz_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 640 (to_uint _a) 1024 /\
    vrng 20 (bv 524288 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 640 = mkseq (sby (cst 20 (bv 524288 (vc _m (to_uint _a))))) 640 /\
        frameN _m Glob.mem (to_uint _r) 640 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 640 (to_uint _a) 1024 /\
       vrng 20 (bv 524288 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       pkinv (cst 20 (bv 524288 (vc _m (to_uint _a)))) 640 (to_uint _r) _m Glob.mem (5 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  have hb: 5 * to_uint v_i{hr} + 5 <= 640 by smt().
  rewrite !(pk_rd 2 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 5 _ _ 640 _ hb _ hr) //.
  rewrite !(ixw 5 _ 640 _ hb) // !(ixw 2 _ 256 _ hc) //.
  rewrite !(bvE 20 524288 1048575 _ _ _ _ hv) // 1..2:/#.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 524288 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (5 * i + 4)); 1,2: smt(); 1: by apply (by1 20 v (2 * i + 1) 12); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 3)); 1,2: smt(); 1: by apply (by1 20 v (2 * i + 1) 4); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 2)); 1,2: smt(); 1: by apply (by2 20 v (2 * i + 0) (2 * i + 1) 16 4); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 1)); 1,2: smt(); 1: by apply (by1 20 v (2 * i + 0) 8); smt().
  by apply (pkinvS _ _ _ _ _ (5 * i + 0)); 1,2: smt(); 1: by apply (by0 20 v (2 * i + 0)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyeta_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyeta_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 96 (to_uint _a) 1024 /\
    vrng 3 (bv 2 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 96 = mkseq (sby (cst 3 (bv 2 (vc _m (to_uint _a))))) 96 /\
        frameN _m Glob.mem (to_uint _r) 96 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 96 (to_uint _a) 1024 /\
       vrng 3 (bv 2 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       pkinv (cst 3 (bv 2 (vc _m (to_uint _a)))) 96 (to_uint _r) _m Glob.mem (3 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
  have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
  rewrite !(pk_rd 8 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 3 _ _ 96 _ hb _ hr) //.
  rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
  rewrite !(bvE 3 2 7 _ _ _ _ hv) // 1..8:/#.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 2 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (3 * i + 2)); 1,2: smt(); 1: by apply (by3_2 v (8 * i + 5) (8 * i + 6) (8 * i + 7)); smt().
  apply (pkinvS _ _ _ _ _ (3 * i + 1)); 1,2: smt(); 1: by apply (by3_1 v (8 * i + 2) (8 * i + 3) (8 * i + 4) (8 * i + 5)); smt().
  by apply (pkinvS _ _ _ _ _ (3 * i + 0)); 1,2: smt(); 1: by apply (by3_0 v (8 * i + 0) (8 * i + 1) (8 * i + 2)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyeta_pack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyeta_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
    vrng 4 (bv 4 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 128 = mkseq (sby (cst 4 (bv 4 (vc _m (to_uint _a))))) 128 /\
        frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
       vrng 4 (bv 4 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       pkinv (cst 4 (bv 4 (vc _m (to_uint _a)))) 128 (to_uint _r) _m Glob.mem (to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  rewrite (pk_rd 2 _ _ _ _ _ _ _ _ h hd ha _ hc 1) // (pk_rd0 2 _ _ _ _ _ _ _ _ h hd ha _ hc) //.
  have e8: u_addr8 _r v_i{hr} = to_uint _r + to_uint v_i{hr} by apply (adr8 _ _ 128); smt().
  have e2: to_uint (u_mul (W64.of_int 2) v_i{hr}) = 2 * to_uint v_i{hr} by apply mulc; smt().
  rewrite e8 e2 (ixw 2 _ 256 _ hc _ 1) // !(bvE0 4 (vc _m (to_uint _a))).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 4 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  by apply (pkinvS _ _ _ _ _ i); 1,2: smt(); 1: by apply (by2x v (2 * i) (2 * i + 1)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyw1_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyw1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
    vrng 4 (vc _m (to_uint _a)) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 128 = mkseq (sby (cst 4 (vc _m (to_uint _a)))) 128 /\
        frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
       vrng 4 (vc _m (to_uint _a)) /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       pkinv (cst 4 (vc _m (to_uint _a))) 128 (to_uint _r) _m Glob.mem (to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  rewrite !(pk_rd 2 _ _ _ _ _ _ _ _ h hd ha _ hc) //.
  have e8: u_addr8 _r v_i{hr} = to_uint _r + to_uint v_i{hr} by apply (adr8 _ _ 128); smt().
  rewrite e8 !(ixw 2 _ 256 _ hc) //.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (vc _m (to_uint _a)) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  by apply (pkinvS _ _ _ _ _ i); 1,2: smt(); 1: by apply (by2w 4 v (2 * i + 0) (2 * i + 1)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPack_UAGL_Proof.ec ◇
║  kapsam ─ 24777 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b76680a8154a5fd99a938bafea20459f3ba687854631ebfe1a1d4fa5b16fd966bef7f84a22b28ee13eb1bbc31024970c6a94bd14a6e71ff75184119488604101
║
║  85b50d20a62b27d19a44f241643f1824a82911268e4277b0613486dd2b67f7e9eabd05e85d5badbeb4a46d5481bd01a0e871caed179ef4f2f09b3a9edc1bda99
║  cf0080f8565adc58954ebde801edb0ddc58145e346f3b7808fd7b85f2b3cb49f54e5ed0e3d0ffb4b3cbbd18e2e3b602f1974484af9254f3a6e0935d893507b65
║  83fc59bd7006641624bc303e036900a11cf3aaad61aa9efea4a0c211700e0a55b1e615a439074bb1116f6deaaf5aa764571e923e332e71b73e73cb7c90eb86f3
║  50a63e150beefa87b01fabd9e57945299fd885f79b4d729883510997ffb6ef438fd948d7de7583bf591c6ad57e4a197625881c2fcd0bf71129afea8da7817322
║  393d19656594a5e80f50635d2982aeb99eb62fc76ed331fc8b6f6743965045053ec202d8cdf1b078b9f997a81a27c38998f2a73f89120dca6b0e326354d087ea
║  37680ff1258a0b981b3c4c9f1c04ae5ba1e5b09949f6db286687a4a82d83675c5208e025f143ee3ffe980eef392cdbac4d36c38a8cba1e8484b493e0bd311176
║  4bff13d28654201d97203b417cd594249209e08d3aeaf09b91356b29b4912331a21ed22ad39fd324ae7a5666e25f599baaee4e72277defa091ecb557cd750b91
║  ee7d8523ae53496dbaf7ca1df0bfbd9e1b72e025452768aa3af9f1659e26c277a6ca7ed5aab192aea646175ab9afbce70cd609384d8072650d4ce3b2f13b6f5b
║  c14c7fa4fe6e4ab8aa9585e852245224141f1cc38064ac60cc9cd8d66bd07a7071a30e5fff7eeb83c36f73f85f89d2cc6d9e7871095cc63fa9d2f02b3ea8ad1b
║  8a919404ab421e9d812565a6128df72c3c47c3c77ff02021a5c6b10e565ed94825a01cb587eed562f8c1c4299a5c49b55ce5cff4564a01a3c8c1e4683b68a666
║  d7d3490640eebeb74a1f64b6b8778363e39396ab973ab275bf3e0e3d2b5646265cd3b1eadab43d1cc7615947511adf1cd5ed861ce3f704766e5597a31af38faa
║  a0c18313a89573d95feafa123f7e94324b55d3af1a1e7381ee6adae50d2635f27e134ca3d7a30a8ae830182781607ede1e5c4db2e09ede8d5c7e9de79352729d
║  657e1abc692e1042121e3727d31f78ab2b2a0f4da297abcebc987cf7c383e44897bdf94cff504568200417d82318c4491f77d804eae33d294535ac45c18c4504
║  77eec54accfce65e9424d527cc236284516418e78b68672fb305f95acab964acb45ce14b34c999fb132377f2cfd6122dab113b56e8d15c73eee74353bc591881
║  56e957b6fc9fa44b4fcc82c03b9b0314437a4d866f053325ac0869598610b79a9d8661b3093ae5c4eaaaa3447e86d77137840c6c9375c6b7500567c51609c37c
║  c6e2dbc959ed38b7b10f0ffd19f05efa638c6b8633be50cc58661424c82ef8d1a4eedd5b9932d411648a320f42b6787461fe6b16cee07c529f5d5418d2d84dd3
║  f721addeb2c6c44432c43af106946cc4cf4f2582d0ea56ba51e3773ae14f74a233a8d0c0a01ef8ca86f0562d02dd016856b770a699feedaec9eee3eea9e0adf4
║  1d89a6ed136ca31f72a76e364025055dc65394779b8fc9710a54d417edc5e85cca976a415e0c007cfaabe90ea0f3e5cc023a40d9cc8c67b35a7bdd931be2157a
║  07bbb9c265a956148b30af104e64fbfcb9378be8a98ff724c9a6afcb4ca2ae0a932ca7920de571169d70dbc063e67b0dafb8c9776d89e2752d18919a5be92bda
║  3dd308ddc9d51d3021814cb430d6ab0c00088937bbf58e6c9179df20693b869621898ba626d186c8d7128945b111c64e1953d8045e5f705f50ed939a7d87208f
║  bf4f3ea72d20ade6e2543ac7905b66c44781c3b29f354f9a09c579619c9db189f032d5d9488f61c2753d6a008c7ae377924d79ed49604e2bbd5f3f44dc5cbd35
║  5abc130cbad4347f7a94ce833b13c87f30c337af8716e60af94d6e7aeeb5028e84ba8eee8ff58b3b82351b3fcb54b480df0082163720b57a2a4128613ba21d73
║  59eadd64fec2a94c88494eb65fad35a067814736caf72727a6952781f98e7b59ce18a109db5de7121ae452b122d1dde3760726f0e16a3d196d48b8c23773a209
║  eb0a28eeea6c349c975c060ac56e4c9f16b8b00881af58225ed6a2ac933f211993101523d74bab7c519f9a3bfb1e322c3b246d3dd0d976655aa4dbabd5f23e65
║  62e4d3459bcace95cef566fa78a8f2d1314454267d457d20776ed9f95e8d6fcc81975deca62adf9eafb518f2f9d8ba7cacce46a8d30cc3d80751d9b49a99ae0c
║  cd5d3359e31778c47d77bcf350d83101b97aa075c8037b929677ec94c51240c5b251109926bbf0820a20260519d72624a811b98efefd2be635ba78aee3a2a202
║  bf5a98dff92abe081fcbdd18824848574bf6ce91537987487f8925d7a27e0102f8da11ec55c5c3b6a60a24dd62d84cdd6cf2c5e253db71b4056f37c67a9876ef
║  5817fda9a77aeffad8b271ae82546895f0ce71222ccc29e3e653d6a9ad2dc982f3c991264d7e30213e913a3464534a483ccb83d31dbfb0a813075bc701dcb432
║  548eae0eee1ceb8507fc180a49deffedb05ccfbf868dd75b67f4177ae500a88b5e703e021c292bed0b7686b645ed25db131a18f1c7826defdcdccf5760717f0f
║  c595f0723f0b870c50bcd1574ccc59b86396315a339e7a8340864baaeecd074e5f77dbb9bbcd4e3a6a5a70e60a08dd9c06a21922d5740ffaabfa96f6fe068f54
║  9fd85e21b173d4eeebab86293f7a56900e7d15155cc464e2202780c0cafa24e3431e6511d937e0fd38b3d25ff0f65e720ea689d279aadbefd8b75c65da219645
║  45e877b2449cbf19dff2d483ee49004135ac827ffe3c1b0ebfc2373e72252b77fa060b4a741d435269200eed4fd006d4ebe9dec69e14cc97fe0c03b82748539e
║  a2351e80b760d84762d51d13caa553ff0c2755d0f2fbe5a938e32e1341fb40f0e394ee9f3dec21d5dbc4d0fe9205f4682ad0a5eba2284a3863cb1c16bd61502c
║  b562225f60d9fbc7b8901dfa71144c09744947ecb861c89b3010385f784a0b24a3854759be1d2bd85957374f003228f8de87f61341a5d71b194b8ee886d6c1b0
║  f6107453a30d0bc4a8b852367eae3d57c23cf5e620fc20dab0b826163eb192054f15f019abd5f7f2776119bb46204615895cc5e3e86f8180ca2000dd0f598509
║  dc3e62e36203d4bc28b0e250037b931623b8267ddb503fddfce2310625b768d0686e84344ec93047baf32b2f288c6145273e9aa3a7be4b96eb97cf6ef1c85bbf
║  dafeb5e37d8ac49f5131fe7aab13a740f584c7cbe91509f63884fba6dbcfbfe5b6c64bd6ba67ca11a53c712df6d31b64685f16eea7e9f9ac99268d9665773d4a
║  6ca0b2afd5068b6c1c19b0b34ae550b52c8bd3c3d697af9e3a9faba68270d40e8e7a3cd80fbefa977e335514cc3c200336ba5d85c02b69599122d91a38d2510e
║  3b2f06095a9ba037ed18d5834a6ba9dc1232c950227d5e759b8ff0b3d3345a0ddb3f93dcdd81e8009fc350d237784d960028978ef4f9aa9f28568ec2bb8c5431
║  1443d7cd9d75f8febeed1cb0c1d621b9a9f41c093413a297c00f344d177416142a0957cedeba3287c91995aa6d60c0499fccfbf82f0e3a95f52934187177e936
║  f5d7d0e24bf683e2473cc92eca1fe6cc4a4ba2860d34be3d26f58beb4abe234e72ed45349efaee8755de4620eb11fa380a9d5fd29a8c0e732a5a52dab897e00b
║  4b315fa2c9eb7cfe0f565dd3f1b49967439853e6b8b9ce8ad0034a7c7eaed8307d4ada5a581a2eb951ea594ef850c6af43d547f96ef60066001b2c7340472fa5
║  a245d3608423d66fc8ab8b3a62d87d5101b4d06bcfcc837cfc1c042ca77fb3d3ca65d4ffa8280ac784e90c43efc41579c140ecf3f2ba2857dc8d49e6f0907679
║  9395f0de764ec80ed9bfddf9495616b8992afce13c948750b05d7b57b0e34fe33c76d27adf5354edeea10d1fedc5501a00e12bf131f6c2da480ebae541b0696c
║  c4ebe4a4eda668e74c8b9cf771bed98fa0e74b37d828f348411292275291799351698869cecfc0fdb29ab480195f20d10d5dd58d370c3d90f027a56064084f5f
║  2d2b7f84bd33fd6044e14cee691956cb90903d758f9c9a5bbceebc30c2dcf0f8d6aca96d6950f3026bf29a1805db8aed7e57f90b2c8a8048efbcbaca50660962
║  37395d0b77ccf13479e51c2904bf0eb750e2c1cd3a3d62d6c64928ae3684feff0ef50f36cd1eb01cb133033fa8f999eb15c33db6ab40284de87bab07c1e43cb5
║  cba15a7c820bcb6f3df4a64034aac988f103e0be29c6ad01162561e36fd943c77a2aaceeae538ce618fad73ed39e01e2c26041ccfb622eeb8439253b92bbcdfc
║  c3a0fc43c384de64e4a835f7c23b0e19719e862a59e046dd87cc8961f70c173c825e1a6c8c8b3c95d80429cf0c4ec806623656cd34674ebfc5a4da151a2eb97b
║  c824ed5e7cb5aa034e03a407b2be2db7d2ae4da9225ce460f0b67983935aabab01e401591d790d082a42535c719fac1dd7d0c4e78e1fc0f596d15146d30575b9
║  d619fc86b4715a8520001824b114a5bf4fea281815c5a3c6ac53a0b4384d7557de97f5fc6246b9b87c04376ec0a4e0608f04ea5242bca500f7b14a57c525c625
║  0f43165de2240291de05c39db39b972744d74a03adf3b790cfc5f289d380c62a65927e274f592bc42c2b0680bde0745d8a397d802a5ce4016dee525aa82f2ccc
║  a81cf95ca8836388f0e885c18dcbff35a838ca048bbb686dba1a75d73e21ec255101677292ed0aea7c8e8bbc6dfeec0aba4751ae0fc942693144e1c1ddf097ad
║  58ab1d1aaa10bbd9d2e2ec9af6abc43bba2565e75c7c8b4f3dde346875bb77b38c59cfe31fca33d14a0a1f7493a8ce207c3d71fb97ad058751b5abeb0dfbc95c
║  228ca8806d94b504f6f33ebfd373728c77c3412c1ee9833307b7a5697514ba0c8b51678a9cd9064b2aa6d71653b0c2dc1334b0d5260c9d54f6c99625c0324e7e
║  01dee151a450df4a91b38ce7b1242332265727165aad637a0bd5662bfa52724e283d141d0cdf9251d55efd4eae2a797d1d26b5629eba31e1d30b550b4570ca71
║  818e7fcc06007ca4151af08e1a4afabe373c1dee6c684ec75febaffecdd1f6c335e163490fb48fdc3346bb5188e4d2990cdb52f288809e726cc87d2911be7dcd
║  5de717c9b45f407fef9543cac74d9f1e5e668f14b72049c796d8f854a68c8bfdaccb3a27b2f05ef4cb30d3f76602a4e330bcf9c140ff97707fc7004ce8ce17e7
║  97b8326de386f25e2eb1bef2430c9819b7b1fd4256bd0c12897c1e8a85902cab8c38e70d9d510afa2859cf21f3fb1fc70d4b49cc3aa232e9c578f56b2ff6d998
║  e465339c428bd21baf5532128a1bd35e2f41d7fecf017e4fb7559227948f943271075aa6da15bd4b32452112494e5d5550733a667d2149a2b20756c14f4c0d42
║  49bb55b21f54eafa75636dbaa8d30f90888c10243a99008603c1a11b1db27628ea899646212a3039e1bc903d9361d175ef8595f4bcf08694eb0eaea1bf5b0bfc
║  e1006b25ea37ea16d17976f1b289b1f27e16218db639ded95c3cd40194a84e30c391328450e3a26ff076064c47c3d32d0a64d8cecf50f52a3e324fbbd8d65c88
║  2668a5e916aef50ac37d3bf2c6ef2d0ab58e86c72a6dfd41598e9c6157b860fbe86ebdfe14720919b743eb088f6bac92692f2ff259aa8a8559b5b7cbf7079850
║  62124cee889c64f7c8453be6a5d784021907149d7979ec318126d121e1ec216fed51618fb2431a82c9bce33c3198d292f7e60996ff0a5109073263e4b68bcdc9
║  4e595760fa42594f2fb385cb2c818d59655702fee2ac1966f19c5213d298bf9c9bc2d2e45472256283a5052afd71c50ae42d60f56edb80f714b3015d45ab2bef
║  cced80309dbd41ee67f36350d2ef36263a39eea25e0919076b44fd9a7f8abf78e260ac3e55fc7a21895b5f18b3b25ca82bca8f35be8db6880987c0eb73342e99
║  cf338a0fe5662effd29546d8cbd8fa7a5c5f102c7881dbd90d7d194a322c59c0788a5ee8da60fbf37a800780adcb7b6ad86bc7bb6a867a60f4f103e35abe86a3
║  f74d2be210eeab4999112447f079e4e3387366e54edf2d504b701e054e8baac8ebb3142154cb77f07ba468c4f3f8c9aa3d0a6d3a61ce2dbaf37fb4e4bc6a5e96
║  106397e9af38c32a0326c974c004c78e2611110ebc6f91ea98b5d807b7ba2cd928f5b925ff7ad20d50492dc8d8187e068dc1efc947cbb0c80b8b55077f5a1656
║  470b80c94756a597b25c446367340871975940ed2b9484461db7ff0d19078c61ad75e4c77b5b4685f619509817cc338f4b9b4ca716426fae49897fcaf4e97453
║  c0165a102614c3e9a9959200d64b4450bf0a3eedcf858470579e79aa5adcd99b9910c6261c56f587ddcb5722ab5e442d669f4b798e3e4cd66241c8cc8e610489
║  0448cb0f136364667391db2eb9c7dbdfe7f81f30395173b8d201123e9293a7aac4d3e3e6071016183a4db6d9094f5a78888998b5b7d64db3ebf6000000000000
║  0000000000000000000000030b1219242c363a
╚═══ 1 ═══╝
*)
