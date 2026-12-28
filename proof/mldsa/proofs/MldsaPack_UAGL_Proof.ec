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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fbcd053f301fd452e8f3e7252f365297fe899a2969f7e460047a44d492b8cda19c69e9cecf9a4e2231f692101e83201515035aaab8f9ae59ed4552f292f50c06
║
║  26df28a587e48d5c3f077aae3cad2fef9256444f15d3cfd90a281e939c243594326e18b8db1982669ec63b6f26616091c970866d5f1bfe099a558432db0ad2cf
║  9b67f869e4786e2e060dbfa9997fe6c183ce323c8c7622ec6c25a0c475c06feb8ce9e2ef776a1722475e7ab4bfdc8e73af8fad65c46e6b0a35599643e5cc3bda
║  2fc70746534edc44d5ea9430d2d409a65a752c8e4c59e94078614c044c1a84d2453ab1c3c7100655cfe2b5313b392d434bd153c4954a39a145c8e1897554e925
║  c444e1a7688455207b0da76e261b29f405b50bcc4132d7ec282216abcca3e0389215a512a1e3a7ade1c00f257b2a22257c7306a8ad346b608c7a3a4956b1a4aa
║  1a10f83c49efb94825364105908e3dde45363c901164ab038d670607f02e9b79e451023c2e85120d205e6eda6962760f4fd141fc95e4d7ec048ae635258c064b
║  525d447fbc7451650efe2866ad0502e5dc3c0c3c870f037138fa108d5a93f98bb15f7e5161a74c1b320deace3686c82f015996859bfb017eb2fe867cb85362f7
║  01cf86199357ea901bfcc0776ccccc66a1b0b560af73ba47086085373fd9f4d70f692c8672c6923930b4766b993e352a82278f02e27490a6605616e349d114d7
║  9d3b2ecf2164efee4d2c4ea1168d77b4d4c7641cc9ab043e69da1ec79fa41bf934f73e0a8ff2908092b8fe73ce1673f124f54b9843a551fd404a638c283acbde
║  00dfe4e02b9eecc7dc30f05ca8205303b8e323a0b78c5a95bbfa1d8b8e165f6f20b1aa973f91d262f3920d8c16d83465124b9d0553215ed4ee28fca906184fb0
║  6b43d1bc19174990a839d795541536d4e0087dd72bd41b767a4246f743b059519c2aa539bf3521374b3a92435f3003017ffaaf481f1dfabcefac1d203225c797
║  3e88aca31c0b99e09c9bf726c30bf0e0f826b3545704cdda692aa67711bd1006f06f66ae390330f9ae1c178af90d2ae0f4e6f656a3a814764fb973eb36220222
║  9a4a671fff4cdedfdab7595db76e7ed2a0813de16c86606631e80b25e5a6df70a1774cffceb8e15cd8bb6ba6f4ae7ab34ba92ba07f3bf4aa61998ebf426d78e3
║  a8c5437a65f40d95312b69623e35eda7cdff74e493903b2bcde53e1377e81fe73e29e2cbbd996cee4a568295571466bb1c50d7c1d21a84b91bb375f2a2b5660a
║  b79f7f8ea65bddb8cbb86044dd489d87a00bc4289c5c2260e899c69080ccf3ad0c2f8260df891e8e7e493b43b96c3167e5835d49f0277609d5c495b3e8465e24
║  a3b47bf8c133c4f2cbd240a30530191a976f9439d381ab0d0b2a26aeb88daecfad1eb341d64d1a199e3d169a737d72ad9c0c3bd79628ed235278d729598698a1
║  c6f7edea0de539f642088849c25e551425b0389d8d4f37b6611e0bf5e1bf993bd5804757006ea39dfefcbd428743762c01d55b78380cfb84367eaf5391fc52b4
║  62f516aebfcf97c1639a98fe769737ff15fa64327070c7fa5565c63866e945c7b2ba26883885c4a7e7ded5cece174f4a34fbf88654060ac80f83d8c6d106b00b
║  2c8c65f418906ba5e7b38240589a60a8aa3cb85f64b883100bff267f3ec77dc4e029b67b24daf755968687eedb2dba3440d65420adda9450cd469b954e3479a0
║  a3a46f3f7170f222d65fd2703068f8dff6b8f8121e529d5e324bc6693632859d993974c79910e12aa4242e4769c0c5ffe1018ed0bcf19f55301d608eaa8e46b7
║  1bf468bb7cadfeefd7b8461b371fb97b9ac75fad7018e1ce3a3de1ab0895ae6be7514b8f6992f45b96aefe2c2359cb81d472e13c5c6882bc7df4e3d7706cdd09
║  0978769ac3a28f313fde08868d306accdd62fece53d7584a1bb13f86ed2b54922a21821063ae33469a159a25271c2b308b9ef56cbf9c1767bdbc5b530d3bfad8
║  d843684517a46d4684291d17f2171cf393d59b7985c6be97c6ae857960802c5fac9777b63f06a97652b3bcbb0fd710ce39feb57cfade84ba546291659d703fe5
║  8afad4a13a7679e56fdbe9ce406c6d608bd2ea94b0f794390a3b35aade9439774efcb3b9df1e9d9670a63115e8b7254a42d28c11073ac95b821a5eb5354f93e8
║  538650282346c5fce39ec83349a955d5935b6ad2ea3c67b93d456a4b53159e8a048b7bd1798b4bc2f345465648c81807fec9ffbaf43ea7f0d11303ed1aa8672f
║  bc6ae4145e7e7f7c5f5551264be67cc318217deac57b44fe6986afd5170c121a4f3b7290b359b09b505a8a71cb6eba634ef4f0a9101ca9760346f65f8da625c4
║  005dd0523fdd9e38456ff635fe7dd7719290ca53c02f864fefb284bcbfad573b319f48444511567ce0380fd51b3ad9a892e45171e34f9910cd3d9a10d5745ce7
║  d4e8f5fd21341c469e7892fc6455f8ca28ac9c196cb3164c8dcf6b7e28a3e1381b433422325d836953fb854ed8feedb878c721ef33ab1942200018ca731a8512
║  a1aac84ddd52399a41e41f384623062f21390f47ebfadea0d23d058f4b1674913929b998e63e10a4afdab9135cb63207aea9ec7a99b2ca368ca5bc4f219db455
║  eaab63d30769074264e368ed7cd615506ca581ce9a6525489f78f3dbbfd4df32a5d23a0b520471ad3491f218f16abc8deca85fe97c3b1dc504474b49b8a0f02a
║  16a230d3a254ae03234abf1bd64e6907daba1cdb27ec24e5c062ba43c2aaa44686c20ec53b25a841fe62b04c8e61f7d0f9ef0e80c34c313997453de659c0b07e
║  1517d5a52424c6a4f499b6d2544ef3cc469641d962ee666c6ed84e4968df1223cc1390fbf094df9aaefb504c6edd7a80773451894f71fea3db5d49c89637a8af
║  cf460dfb7443f2214bbfd0fd83d81334df6dda8f463eeff33e95217f919775f838ca9a036976f97d5188664c364eef59318ac87a4f54a08156631be9605e87da
║  bc627f165dfd89cb1888d40d434829d870d74a115c531a8b6c4872527e6af5793e0a053f1a0882f43ecc194941b014d339c725928f0c379caa2968860fc75bcb
║  e66fb977f362b89bd00ccd7c93142836cc80ac9570c94414ff9f2796810911d69af824f23ffcad44be74935ec228146748d946f71af19ff93e76f7651d0ab59a
║  5eb34c60430431a4eb62cdb0f64bd180d094563d757059397e2f37b615a3763b48589a0d5510d4ce39e752b482e68389e1cc82cbc0af1dc3ad8d60e5688ed1ec
║  a1266f6783fc1cbfb0085b2a215ce91cf37fb3bc7aac2ef11a05c8dfa5a5545cd16ae767ac2653dacda47949ccd0c68c95d308a5959844c835462caff466645c
║  7bc3942879b9505f3f8ccd9ff1d3eddb27c2a802f8e54d3099665482f25fc2c12afcfcbedb99b81d058b036f469cb6ce6e913fca6dcbf6bbbf15390250f260c1
║  bd973037c2e61aec399a341d6659c5b1931f18116f7049c6987341e8ceca45d5e6a3b0ee804fd612579969b6887fadf9d6022a4095875f4cd80a366454b406d6
║  4854d152e36c075bb5c9d03b0a89e6ac8e9a49fce64ec2b2db0f336e0cb40bd206ce38f8f0c263bf3ea678bdb39e1d7f6eb9d4d0d60afa171af76d2fb7f3ca99
║  391bbc5e76db204efd57e1a520fe31c15275925e390f3f80ecc38a1ebc8cd1e965962b07b977bcc0c0732628f901778055a4d2053666cbb57520ed3cf3db6205
║  1e99aa21d079e0ccb5affa71f41412ac51fae1f3a72f78db0da62b244343d2a5010170084b3c6c8b23a748d49806e7f7d5338da544c6484026bb9a031e4eaafb
║  7f4752a7938a0893992403bff12d2c181f75d0e854c760d46ec2ed7fe7756f5251512a12fd8e91addf6445cc93b4ac944e303cc5e8eee193c4ec146e3db5da64
║  4337fb82c8e159a66625a03278f7b35857e446001c0ce7caee86ea75e477aac5ed98538a2888f585f45134452ec54a2235e1381e840551ea1e4fd818705a6805
║  bb07e9273a262afeabbcf2d1417312774953fda4182150252deb64b11d1fbeb14061eec232634976a463fd7af544e14b9b4dffae4c7b100b4a263d20a7d0795e
║  3e862c5a327870f1963c7dfaaf7daa2bb37212d1f0e10533898112afc919357b29876a443a0c78ecb5a7acf6cf5c68d9097a1f4c252d5a84a5a0befc9e459480
║  91ad04acccb644043482648969b3313c0ce6d7678558b707802d6297c71f214610b0c7aa34f90094dadab44dc92d3777e8a1492524a8a89d3eb191db098aeec7
║  63e98325b2429a7f72ca049c771fe1402a0986f8fe5c34134939e3031096d66126d743f9bdc50af5b899d66aca854617529c95e0ab98a20388c93bb2c49cc049
║  4274a0138fa98006bf1ed8280f5b278e8cd6f624a06e820c99ed92e3d9cebac52b4a9426dc89f9c5a7264bf6e406a8b91971d06c16adfc6b80f440a1a7e5fcf4
║  99cbe11ed14c55edb5aa8ac4994c3a05ea36ebefd84b242df46fdeeaffed2b5ef727d017cb35e3ebeda827bd0de7f08e9bafc6807cf8bd610e54489f54feb56d
║  b314a8d6125f4de2b401d5e24c1008d3e55ce0ff29d26f71b1a5afc2a7dbff863dd2a7020be733b32560463c5912261ab4c173d29f603245f4c2bc88dd21a1f0
║  74ce0b4861e84488485a2f308ad7a4c9fdac862bd9c92f0fd2ed51995e9a999250c2c36a832bd197fd07be069d6089a0fd3037e8d67266b4241627e1c7f052dc
║  881e92135d597e7f12f9890892bfe4599152ce781fa9e81e4137e9d384634c713b132df4e5024d2889b0c9db1f3d1b2530d67bd3527a0a94adb6ce6ec9d59e57
║  d19d026e60c1c46bb4eb5e8aa6b2d2537e5fcc500f92aaf1d5227d18fc1df05729c1eb3affcd8c9893edfb5be7d1c89822da92da268a08d9ffe8d735983d2fe6
║  35a25efce498d20f66b99111385023873cbd95e6c9f68d78f0073210d4d5dec85f1105f4ffc9b3eeb91c862ee7e79709e589bdc962d14dcf4c7a184105812d24
║  0197008b1dede579e4a6d1fcb0819ea3c22dd595e9f8157ea1a1f9f3a5de2193cadef45289d98d0a91c79c0d99581cd2401ee7b913e0faff381092379d477bdf
║  7ad716842e3799fe99486a91a28d93a729821f21fbf4645fa812bdbc1b23064d3f3ecef3facf022922d94263fc089bd16c4f8492ef0dfc249dafdd1b8193dbaa
║  3be455754d4ddf407b07e0935c0c7af9fda863b9e6e2138e99fee980726d31f2b125394bb1672b80ecdf86d4970787fef182570d601e338019535cff0a1573a0
║  5fb8cd6c6a7f12114db25e380bfb899e73a4cdff47c292f059d34a77169fbe3a35701bbbfc7f386b8f3ac22fca0007cf460cd9c6570086867477b6304eea6958
║  5c3630ab25e2fab4672f9e8ed7390cf966fa651f1ef5da2de3b0efdaf867816ad220c578d53a12e25732a91138c8d211fb612f04800619e07d054f5260a9dbfb
║  b86379a72672a560abe7eff2eb7b26ada294b49941bc7da396e9f086c84d4197bb6fa3c2e89ca8e7f991891d826fd9d77331842548041c4ae7b4a4db29ef55ae
║  c88723ae6bb40abe02ccc05c78377060361bcfe40785c52c937aaccec9256d0936bc0d9f8b83d3affd92e0a8c6fd6c7f767e71bb1098382a077e04e4ec8e6243
║  aa42ea126d09d10f3af1bfdc60350f6c970661d6fd08ad7a684c295c592c15524c6eb1ce8c6c9a1136a8e8bb8dd427064a93593ca86aa0cac6494ed437751f7c
║  259decf541209a950302eab902b6137f2aab67fbc342e3d5bc518fdf5e84b3851791fdc3c5716451ba098c99638f4781b6f6c1d0082f42f949eb947b46aeff87
║  acdbcde3114ca1b3175247504e433e1c2d4d95e4d264e925ad89ea7c4a584cc42dc2bd8468c7264f7988f815486652d91aeaa237a8cd5e2a4cc0b40f515555b3
║  e4c85d70d7be8ea018aac252d3f2743ba918c6445098c4d42247ef0b6d02acfe5b054ae72e24e81242c81b74c901b5f705b9ef32c0963a67b5cd1540d8904b70
║  4e5fb8e6dca190889fd641d93d58507d9f15cc647b44a34b585665d472258097c4b10f4e8cd16ad5d4247130cbe98b100115a393282cbcd9f598abef9ee5905b
║  f9effc1002e1b7a5c7fa8fcbc3848ce755284f6995722e0c4bef9b310ad752fe592d54d57c2ce790297d0bf28a46d70279d49d95e41eb1def51eaf980843f805
║  d493ae363c6c0c2ee504fe648078a726132c20cacfce339eb00fde5de2efd62cb4747fe2681ccc7c086a96e6cf89a5c821db6337ed2577f5be30dac0c4740a04
║  417eb04ee72e210dd339e0033763ea31438bb7791fb04d0602ebd6eb97475e22940e9811288853e3b14a6be7bb6311a948ae4cb3d5a1d07d995b51d157626d64
║  1f131a3b6caccc653077bc5afbfd5caf36eb1bf263543c339485b14cd88d6b04eeb2ecf243385418f1aceb164ba0a498e45a4ad8be21498f3a11dc84eefd8933
║  45eb8e9230d6a653862b38237991b66b6c02c8b57f70a31080f4a6cbbe248ad3e33007f108dba4a4d9ece70a723f50a189dee5f72c12be5e45be2793e20aa80e
║  0c1220e3e9f8545b628fa0c3dfe603364c739ca7f39ca6d7131b4d6c6e79abf568828fa4aae12938545c5f95a1a3bbc3ab000000000000000000000000000000
║  0000000000000000000000060e151820263031
╚═══ 1 ═══╝
*)
