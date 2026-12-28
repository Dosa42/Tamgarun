(*
UAGL ─ Sponge_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Keccak sponge, SHAKE128, SHAKE256, SHA3-256, SHA3-512 (model USponge)
   against the byte-level specification of FIPS 202 (CryptoSpecs/Keccak1600_Spec.ec). *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
require import BitEncoding.
(*---*) import BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array25 WArray200.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import EclibExtra JWordList.
require import UAGL_Sem UAGL_Lib Keccakf1600_UAGL Sponge_UAGL Keccakf1600_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* load64_le, store64_le                                                      *)

lemma load64_bit m p b :
  0 <= b < 64 => (loadW64 m p).[b] = bbit (bat m p) b.
proof.
move=> hb; rewrite /bbit /bat -loadW64_bits8 1:/# W8u8.bits8E W8.initiE 1:/# /=.
by congr; smt().
qed.

lemma acb_load64 m p (r : W64.t) : acb (bbit (bat m p)) r 0 64 => r = loadW64 m p.
proof. by move=> h; apply W64.wordP => b hb; rewrite load64_bit // h hb. qed.

hoare load64_le_h (_p : W64.t) (_m : global_mem_t) :
  USponge.f_load64_le :
    v_src = _p /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= W64.modulus
    ==>
    res = loadW64 _m (to_uint _p) /\ Glob.mem = _m /\ UGhost.safe.
proof.
proc.
while (v_src = _p /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= 18446744073709551616 /\
       to_uint v_i <= 8 /\ acb (bbit (bat _m (to_uint _p))) v_r 0 (8 * to_uint v_i)); last first.
+ auto => /> &hr hs hp; split; first by apply acb0.
  move=> safe i r hn _ hi h; have e: to_uint i = 8 by move: hn; rewrite ltc //; smt().
  by apply acb_load64; move: h; rewrite e.
auto => /> &hr hs hp hi h hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}.
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
have em: to_uint (u_mul v_i{hr} (W64.of_int 8)) = 8 * to_uint v_i{hr}.
+ by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
rewrite ei addr8 1:/#; split; first by smt().
split; first by smt().
have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + 8 by ring.
by apply (bb_push (bat _m (to_uint _p)) _ _ _ _ (to_uint v_i{hr})) => //; smt().
qed.

lemma byte_of (u : W64.t) (J : W64.t) (i : int) :
  0 <= i < 8 => to_uint J = 8 * i =>
  u_trunc8 (u_and (u_shr u J) (W64.of_int 255)) = u \bits8 i.
proof.
move=> hi hJ; have h: acb (fun b => u.[b]) u 0 64 by move=> b /=; smt(W64.get_out).
have h2 := acb_shr _ _ _ _ _ _ h _ _ hJ; 1,2: smt().
rewrite (acb_byte _ _ _ _ h2) 1:/# W8u8.bits8E; apply W8.init_ext => b hb /=.
by congr; ring.
qed.

hoare store64_le_h (_p _u : W64.t) (_m : global_mem_t) :
  USponge.f_store64_le :
    v_dst = _p /\ v_u = _u /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= W64.modulus
    ==>
    Glob.mem = storeW64 _m (to_uint _p) _u /\ UGhost.safe.
proof.
proc.
while (v_dst = _p /\ v_u = _u /\ UGhost.safe /\ to_uint _p + 8 <= 18446744073709551616 /\
       to_uint v_i <= 8 /\
       (forall x, Glob.mem.[x] = if to_uint _p <= x < to_uint _p + to_uint v_i
                                 then _u \bits8 (x - to_uint _p) else _m.[x])); last first.
+ auto => /> &hr hs hp; split; first by smt().
  move=> mem safe i hn _ hi h; have e: to_uint i = 8 by move: hn; rewrite ltc //; smt().
  by apply mem_eq_ext => x; rewrite h get_sto64 e.
auto => /> &hr hs hp hi h hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp _p.
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
have em: to_uint (u_mul v_i{hr} (W64.of_int 8)) = 8 * to_uint v_i{hr}.
+ by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
rewrite ei addr8 1:/# (byte_of _ _ (to_uint v_i{hr})) 1:/# 1:em //.
split; first by smt().
split; first by smt().
by move=> x; rewrite storeW8E get_setE h; smt().
qed.

lemma load64_le_ll : islossless USponge.f_load64_le.
proof.
proc; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

lemma store64_le_ll : islossless USponge.f_store64_le.
proof.
proc; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The state as 200 bytes                                                     *)

op stb (A : state) (i : int) : W8.t = (stbytes A).[i].

lemma stbE (A : state) i : 0 <= i < 200 => stb A i = A.[i %/ 8] \bits8 (i %% 8).
proof. by move=> hi; rewrite /stb WArray200.initiE. qed.

lemma stb_inj (A B : state) : (forall i, 0 <= i < 200 => stb A i = stb B i) => A = B.
proof. by move=> h; apply stbytes_inj; apply WArray200.tP => i hi; apply h. qed.

lemma lanes_byte m p i : 0 <= i < 200 => stb (lanes_at m p) i = m.[p + i].
proof.
move=> hi; rewrite stbE // /lanes_at Array25.initiE 1:/# /= loadW64_bits8 1:/# /loadW8.
by congr; smt().
qed.

lemma lanes_ext m m' p :
  (forall x, p <= x < p + 200 => m'.[x] = m.[x]) => lanes_at m' p = lanes_at m p.
proof. by move=> h; apply stb_inj => i hi; rewrite !lanes_byte // h /#. qed.

lemma stb_absorb (A : state) (l : W8.t list) i :
  0 <= i < 200 => stb (stateabsorb A l) i = stb A i `^` nth W8.zero l i.
proof.
move=> hi; rewrite /stb /stateabsorb stbytes_addstate WArray200.map2iE //; congr.
by rewrite -bytes2stbytesP stwordsK WArray200.get_of_list.
qed.

(* ------------------------------------------------------------------------- *)
(* One block                                                                  *)

op [opaque] rate_ok (r : int) = 0 < r <= 200 /\ r %% 8 = 0.

lemma rateP r : rate_ok r => 8 <= r <= 200 /\ r %% 8 = 0.
proof. by rewrite /rate_ok /#. qed.

lemma lane_count (r : int) :
  rate_ok r => to_uint (u_div (W64.of_int r) (W64.of_int 8)) = r %/ 8.
proof. by move=> h; have h' := rateP r h; rewrite /u_div !to_uint_small //; smt(). qed.

lemma idx8m (i : W64.t) :
  to_uint i <= 25 => to_uint (u_mul i (W64.of_int 8)) = 8 * to_uint i.
proof.
move=> h; have h0 := W64.to_uint_cmp i.
by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
qed.

lemma lea8 (p i : W64.t) :
  to_uint p + to_uint i < 18446744073709551616 => to_uint (u_lea8 p i) = to_uint p + to_uint i.
proof. by move=> h; rewrite /u_lea8 W64.to_uintD_small. qed.

(* lanes 0 .. n-1 of A xored with the block at b                              *)
op xlanes (A : state) (m : global_mem_t) (b n : int) : state =
  Array25.init (fun j => if j < n then A.[j] `^` loadW64 m (b + 8 * j) else A.[j]).

lemma xlanes0 A m b : xlanes A m b 0 = A.
proof. by apply Array25.tP => j hj; rewrite /xlanes Array25.initiE //= ifF 1:/#. qed.

lemma xlanesS A m b n :
  0 <= n < 25 =>
  (xlanes A m b n).[n <- (xlanes A m b n).[n] `^` loadW64 m (b + 8 * n)] = xlanes A m b (n + 1).
proof.
move=> hn; apply Array25.tP => j hj; rewrite Array25.get_setE // /xlanes !Array25.initiE //=.
by case: (j = n) => [->> /= | hne]; smt().
qed.

lemma xlanes_absorb A m b r :
  rate_ok r => xlanes A m b (r %/ 8) = stateabsorb A (mbytes m b r).
proof.
move=> hr; have hr' := rateP r hr; apply stb_inj => i hi; rewrite stb_absorb // !stbE //.
rewrite /xlanes Array25.initiE 1:/# /=; case: (i %/ 8 < r %/ 8) => h.
+ rewrite W8u8.xorb8E loadW64_bits8 1:/# nth_mkseq 1:/# /= /bat; congr; congr; smt().
by rewrite nth_out ?size_mkseq 1:/# W8.xorw0.
qed.

hoare absorb_block_h (_s _b : W64.t) (_r : int) (_m : global_mem_t) :
  USponge.f_keccak_absorb_block :
    v_s = _s /\ v_block = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r
    ==>
    lanes_at Glob.mem (to_uint _s)
      = keccak_f1600_op (stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)) /\
    frameN _m Glob.mem (to_uint _s) 200 /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 200 <= 18446744073709551616 /\
         frameN _m Glob.mem (to_uint _s) 200 /\
         lanes_at Glob.mem (to_uint _s)
           = stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)); last first.
+ exists* Glob.mem; elim* => m1.
  call (uagl_keccak_f1600_h (stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)) _s m1).
  by auto => /> &hr hs hsb hf hl mem safe _ hf2 hs2 x hx; rewrite hf2 // hf.
while (v_s = _s /\ v_block = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _b) _r /\
       v_lane_count = u_div v_rate (W64.of_int 8) /\ to_uint v_i <= _r %/ 8 /\
       frameN _m Glob.mem (to_uint _s) 200 /\
       lanes_at Glob.mem (to_uint _s)
         = xlanes (lanes_at _m (to_uint _s)) _m (to_uint _b) (to_uint v_i)); last first.
+ auto => /> &hr hrk hs hsb hbb hd; have hr' := rateP _r hrk; split; first by rewrite xlanes0 /=; smt().
  move=> mem safe i hn _ hi hf ->; have hc := lane_count _r hrk.
  have ->: to_uint i = _r %/ 8.
  + by move: hn; rewrite ltv ?hc; smt(W64.to_uint_cmp).
  by rewrite xlanes_absorb.
exists* v_i, Glob.mem; elim* => i m1; wp.
call (load64_le_h (u_lea8 _b (u_mul i (W64.of_int 8))) m1).
auto => /> &hr hrk hs hsb hbb hd hi hf hl hlt; have hc := lane_count _r hrk; have hr' := rateP _r hrk.
have hi': to_uint i < _r %/ 8 by move: hlt; rewrite ltv ?hc; smt(W64.to_uint_cmp).
have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _b.
have em := idx8m i _; 1: smt().
have el: to_uint (u_lea8 _b (u_mul i (W64.of_int 8))) = to_uint _b + 8 * to_uint i by rewrite lea8 em //;
  smt().
have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
rewrite el em to_uint_small 1:/# ei (addr64 _s i) 1:modulusE 1:/# 1:/# /=.
split; first by smt().
move=> _ _ _ _ _ _ _; split; first by smt().
split.
+ by move=> x hx; rewrite get_sto64 hf // /#.
have ->: loadW64 m1 (to_uint _b + 8 * to_uint i) = loadW64 _m (to_uint _b + 8 * to_uint i).
+ by apply loadW64_ext => x hx; apply hf; move: hd; rewrite /disjN /#.
by rewrite lanes_store 1:/# lanes_load 1:/# hl -xlanesS 1:/#.
qed.

lemma absorb_block_ll : islossless USponge.f_keccak_absorb_block.
proof.
proc; call uagl_keccak_f1600_ll; while (0 <= to_uint v_i) (to_sint v_lane_count - to_sint v_i).
+ move=> z; wp; call load64_le_ll; auto => /> &hr h0; rewrite /u_lt => hlt.
  have /= hc := W64.to_sint_cmp v_lane_count{hr}; have /= hc' := W64.to_sint_cmp v_i{hr}.
  split; first by smt(W64.to_uint_cmp).
  have ->: to_sint (u_add v_i{hr} W64.one) = to_sint v_i{hr} + 1; last by smt().
  have e: W64.of_int (to_sint v_i{hr} + 1) = u_add v_i{hr} W64.one by rewrite W64.of_intD sintK.
  by rewrite -e sint_small //; smt().
by auto => /> &hr i h; rewrite /u_lt; smt().
qed.

phoare absorb_block_ph (_s _b : W64.t) (_r : int) (_m : global_mem_t) :
  [ USponge.f_keccak_absorb_block :
    v_s = _s /\ v_block = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r
    ==>
    lanes_at Glob.mem (to_uint _s)
      = keccak_f1600_op (stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)) /\
    frameN _m Glob.mem (to_uint _s) 200 /\ UGhost.safe ] = 1%r.
proof. by conseq absorb_block_ll (absorb_block_h _s _b _r _m). qed.

(* the first n bytes of A at p, the rest of the memory unchanged              *)
op outb (m0 m : global_mem_t) (p : int) (A : state) (n : int) =
  forall x, m.[x] = if p <= x < p + n then stb A (x - p) else m0.[x].

lemma outb0 m0 p A : outb m0 m0 p A 0.
proof. by move=> x; rewrite ifF 1:/#. qed.

lemma outbS m0 m p A i :
  outb m0 m p A (8 * i) => 0 <= i < 25 =>
  outb m0 (storeW64 m (p + 8 * i) A.[i]) p A (8 * (i + 1)).
proof.
move=> h hi x; rewrite get_sto64 h; case: (p + 8 * i <= x < p + 8 * i + 8) => hx.
+ rewrite ifT 1:/# stbE 1:/#.
  have ->: (x - p) %/ 8 = i by smt().
  by congr; smt().
by smt().
qed.

lemma outb_lanes m0 m p A n s :
  outb m0 m p A n => disjN s 200 p n => lanes_at m s = lanes_at m0 s.
proof. by move=> h hd; apply lanes_ext => x hx; rewrite h ifF //; move: hd; rewrite /disjN /#. qed.

hoare squeeze_block_h (_s _o : W64.t) (_r : int) (_m : global_mem_t) :
  USponge.f_keccak_squeeze_block :
    v_s = _s /\ v_out = _o /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) _r
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (lanes_at _m (to_uint _s)) /\
    (forall i, 0 <= i < _r => Glob.mem.[to_uint _o + i] = stb (lanes_at _m (to_uint _s)) i) /\
    (forall x, !(to_uint _s <= x < to_uint _s + 200) => !(to_uint _o <= x < to_uint _o + _r) =>
       Glob.mem.[x] = _m.[x]) /\
    UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 200 <= 18446744073709551616 /\
         disjN (to_uint _s) 200 (to_uint _o) _r /\
         outb _m Glob.mem (to_uint _o) (lanes_at _m (to_uint _s)) _r); last first.
+ exists* Glob.mem; elim* => m1.
  call (uagl_keccak_f1600_h (lanes_at _m (to_uint _s)) _s m1).
  auto => /> &hr hs hsb hd ho; rewrite (outb_lanes _ _ _ _ _ _ ho hd) /=.
  move=> mem safe _ hf _; split.
  + move=> i hi0 hi1; rewrite hf; first by move: hd; rewrite /disjN /#.
    by rewrite ho ifT 1:/#; congr; ring.
  by move=> x hx hx'; rewrite hf // ho ifF.
while (v_s = _s /\ v_out = _o /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _o + _r <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _o) _r /\
       v_lane_count = u_div v_rate (W64.of_int 8) /\ to_uint v_i <= _r %/ 8 /\
       outb _m Glob.mem (to_uint _o) (lanes_at _m (to_uint _s)) (8 * to_uint v_i)); last first.
+ auto => /> &hr hrk hs hsb hbb hd; have hr' := rateP _r hrk; split; first by split; [smt() | apply outb0].
  move=> mem safe i hn _ hi hf; have hc := lane_count _r hrk.
  have hi': to_uint i = _r %/ 8.
  + by move: hn; rewrite ltv ?hc; smt(W64.to_uint_cmp).
  by have ->: _r = 8 * to_uint i by smt().
exists* v_i, Glob.mem; elim* => i m1; wp.
call (store64_le_h (u_lea8 _o (u_mul i (W64.of_int 8))) (loadW64 m1 (u_addr64 _s i)) m1).
auto => /> &hr hrk hs hsb hbb hd hi ho hlt; have hc := lane_count _r hrk; have hr' := rateP _r hrk.
have hi': to_uint i < _r %/ 8 by move: hlt; rewrite ltv ?hc; smt(W64.to_uint_cmp).
have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _o.
have em := idx8m i _; 1: smt().
have el: to_uint (u_lea8 _o (u_mul i (W64.of_int 8))) = to_uint _o + 8 * to_uint i by rewrite lea8 em //;
  smt().
have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
rewrite el em to_uint_small 1:/# ei (addr64 _s i) 1:modulusE 1:/# 1:/# /=.
split; first by smt().
move=> _ _ _ _ _ _ _; split; first by smt().
rewrite lanes_load 1:/# (outb_lanes _ _ _ _ _ _ ho); first by move: hd; rewrite /disjN /#.
by apply outbS => // /#.
qed.

lemma squeeze_block_ll : islossless USponge.f_keccak_squeeze_block.
proof.
proc; call uagl_keccak_f1600_ll; while (0 <= to_uint v_i) (to_sint v_lane_count - to_sint v_i).
+ move=> z; wp; call store64_le_ll; auto => /> &hr h0; rewrite /u_lt => hlt.
  have /= hc := W64.to_sint_cmp v_lane_count{hr}; have /= hc' := W64.to_sint_cmp v_i{hr}.
  split; first by smt(W64.to_uint_cmp).
  have ->: to_sint (u_add v_i{hr} W64.one) = to_sint v_i{hr} + 1; last by smt().
  have e: W64.of_int (to_sint v_i{hr} + 1) = u_add v_i{hr} W64.one by rewrite W64.of_intD sintK.
  by rewrite -e sint_small //; smt().
by auto => /> &hr i h; rewrite /u_lt; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Absorbing: A holds the whole blocks of l, f 0 .. f (pos-1) the rest        *)

op [opaque] xof (r : int) (A : state) (f : int -> W8.t) (pos : int) (l : W8.t list) =
     A = stateabsorb_iblocks (chunk r l) st0 /\ pos = size l %% r
  /\ (forall i, 0 <= i < pos => f i = nth W8.zero (chunkremains r l) i).

lemma iblocks_rcons r (l b : W8.t list) st :
  0 < r => size (chunkremains r l ++ b) = r =>
     stateabsorb_iblocks (chunk r (l ++ b)) st
     = keccak_f1600_op (stateabsorb (stateabsorb_iblocks (chunk r l) st) (chunkremains r l ++ b))
  /\ chunkremains r (l ++ b) = [].
proof.
move=> hr hs; split.
+ by rewrite chunk_cat' // (chunk_size _ (chunkremains r l ++ b)) // /stateabsorb_iblocks foldl_cat.
by rewrite chunkremains_cat // chunkremains_nil // hs dvdzz.
qed.

lemma xof0 r f : 0 < r => xof r st0 f 0 [].
proof.
by move=> hr; rewrite /xof /= (chunk0 r []) 1:/# /stateabsorb_iblocks /=; smt().
qed.

lemma xof_pos r A f pos l : 0 < r => xof r A f pos l => 0 <= pos < r /\ pos = size l %% r.
proof. by move=> hr; rewrite /xof => [#] _ -> _; smt(). qed.

lemma xof_ext r A f g pos l :
  xof r A f pos l => (forall i, 0 <= i < pos => g i = f i) => xof r A g pos l.
proof. by rewrite /xof => [#] -> -> h hg /= i hi; rewrite hg // h. qed.

(* one byte into the buffer                                                   *)
lemma xof_byte r A f g pos l x :
  0 < r => xof r A f pos l => pos + 1 < r =>
  (forall i, 0 <= i <= pos => g i = if i = pos then x else f i) =>
  xof r A g (pos + 1) (l ++ [x]).
proof.
move=> hr; rewrite /xof => [#] -> hp h hp1 hg.
have hs: size (chunkremains r l) = pos by rewrite size_chunkremains hp.
have hc: size (chunkremains r l ++ [x]) < r by rewrite size_cat hs /= /#.
split; first by rewrite chunk_cat' // (chunk0 r (chunkremains r l ++ [x])) // cats0.
split; first by rewrite size_cat /= -modzDml -hp modz_small //; smt(modz_ge0).
move=> i hi; rewrite hg 1:/# chunkremains_cat // chunkremains_small // nth_cat hs.
by case: (i = pos) => [-> // | hne]; rewrite ifT 1:/# h /#.
qed.

(* the byte that completes the buffer                                         *)
lemma xof_full r A f g h pos l x :
  0 < r => xof r A f pos l => pos + 1 = r =>
  (forall i, 0 <= i <= pos => g i = if i = pos then x else f i) =>
  xof r (keccak_f1600_op (stateabsorb A (mkseq g r))) h 0 (l ++ [x]).
proof.
move=> hr; rewrite /xof => [#] -> hp hf hp1 hg.
have hs: size (chunkremains r l) = pos by rewrite size_chunkremains hp.
have hc: size (chunkremains r l ++ [x]) = r by rewrite size_cat hs /=.
have [-> hz] := iblocks_rcons r l [x] st0 hr hc.
have ->: mkseq g r = chunkremains r l ++ [x].
+ apply (eq_from_nth W8.zero); first by rewrite size_mkseq hc /#.
  move=> i; rewrite size_mkseq => hi; rewrite nth_mkseq 1:/# /= hg 1:/# nth_cat hs.
  by case: (i = pos) => [-> // | hne]; rewrite ifT 1:/# hf /#.
split => //; split; last by smt().
by have := size_chunkremains r (l ++ [x]); rewrite hz.
qed.

(* a whole block with an empty buffer                                         *)
lemma xof_block r A f h l b :
  0 < r => xof r A f 0 l => size b = r =>
  xof r (keccak_f1600_op (stateabsorb A b)) h 0 (l ++ b).
proof.
move=> hr; rewrite /xof => [#] -> hp _ hb.
have hs: chunkremains r l = [] by rewrite -size_eq0 size_chunkremains -hp.
have [-> hz] := iblocks_rcons r l b st0 hr _; first by rewrite hs.
rewrite hs /=; split; last by smt().
by have := size_chunkremains r (l ++ b); rewrite hz.
qed.

(* memory unchanged outside [p, p+n) and [q, q+l)                             *)

lemma mbytes_add m p n k : 0 <= n => 0 <= k => mbytes m p (n + k) = mbytes m p n ++ mbytes m (p + n) k.
proof.
move=> hn hk; rewrite mkseq_add //; congr; apply eq_in_mkseq => i hi /=.
by rewrite /bat; congr; ring.
qed.

lemma mbytes_ext m m' p n :
  (forall x, p <= x < p + n => m'.[x] = m.[x]) => mbytes m' p n = mbytes m p n.
proof. by move=> h; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 h /#. qed.

lemma lec (x : W64.t) (c : int) :
  0 <= c < 9223372036854775808 => to_uint x < 9223372036854775808 =>
  (u_le x (W64.of_int c) <=> to_uint x <= c).
proof. by move=> hc hx; rewrite /u_le !W64.to_sintE /W64.smod /= to_uint_small //; smt(). qed.

hoare xof_absorb_h (_s _b _d : W64.t) (_pos _r _n : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_keccak_xof_absorb :
    v_s = _s /\ v_buf = _b /\ v_buf_pos = W64.of_int _pos /\ v_rate = W64.of_int _r /\
    v_data = _d /\ v_len = W64.of_int _n /\ rate_ok _r /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\
    xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r /\ disjN (to_uint _s) 200 (to_uint _d) _n /\
    disjN (to_uint _b) _r (to_uint _d) _n
    ==>
    xof _r (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _b)) (to_uint res)
        (_l ++ mbytes _m (to_uint _d) _n) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _b) _r /\ UGhost.safe.
proof.
proc.
while (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ v_data = _d /\ v_len = W64.of_int _n /\
       rate_ok _r /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
       to_uint _d + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _b) _r /\ disjN (to_uint _s) 200 (to_uint _d) _n /\
       disjN (to_uint _b) _r (to_uint _d) _n /\ to_uint v_i <= _n /\
       xof _r (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _b)) (to_uint v_pos)
           (_l ++ mbytes _m (to_uint _d) (to_uint v_i)) /\
       fr2 _m Glob.mem (to_uint _s) 200 (to_uint _b) _r); last first.
+ auto => /> &hr hrk hn0 hn1 hs hx hsb hbb hdb hd1 hd2 hd3; have hr := rateP _r hrk.
  have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
  split; first by rewrite to_uint_small 1:/# mkseq0 cats0.
  move=> mem safe i pos hn _ hi hx' hf; have ->: _n = to_uint i; last by [].
  by move: hn; rewrite ltc //; smt().
exists* v_i, v_pos, Glob.mem; elim* => i pos m1.
if.
+ wp; call (absorb_block_h _s (u_lea8 _d i) _r m1).
  auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hx hf hlt hz hle; have hr := rateP _r hrk.
  have hi': to_uint i < _n by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _d.
  have ei: to_uint (u_add i (W64.of_int _r)) = to_uint i + _r by rewrite uaddc //; smt().
  have hle': to_uint i + _r <= _n by move: hle; rewrite lec ?ei //; smt().
  have el: to_uint (u_lea8 _d i) = to_uint _d + to_uint i by rewrite lea8 //; smt().
  rewrite el ei to_uint_small 1:/# to_uint_small 1:/#.
  split; first by move: hd2; rewrite /disjN /#.
  move=> _ _ _ hd4 mem safe hA hf2 _; split; first by smt().
  have hp0: to_uint pos = 0 by move: hz; rewrite /u_eq => ->; rewrite to_uint_small.
  have eb: mbytes m1 (to_uint _d + to_uint i) _r = mbytes _m (to_uint _d + to_uint i) _r.
  + by apply mbytes_ext => x hx1; apply hf; move: hd2 hd3; rewrite /disjN /#.
  split; last by move=> x hx1 hx2; rewrite hf2 // hf.
  rewrite hA hp0 mbytes_add 1,2:/# catA -eb.
  by apply (xof_block _ _ (bat m1 (to_uint _b))); [smt() | rewrite -hp0 | rewrite size_mkseq /#].
seq 5 : (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ v_data = _d /\ v_len = W64.of_int _n /\
       rate_ok _r /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
       to_uint _d + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _b) _r /\ disjN (to_uint _s) 200 (to_uint _d) _n /\
       disjN (to_uint _b) _r (to_uint _d) _n /\
       to_uint v_i = to_uint i + 1 /\ to_uint i + 1 <= _n /\
       to_uint v_pos = to_uint pos + 1 /\ to_uint pos + 1 <= _r /\
       xof _r (lanes_at m1 (to_uint _s)) (bat m1 (to_uint _b)) (to_uint pos)
           (_l ++ mbytes _m (to_uint _d) (to_uint i)) /\
       fr2 _m m1 (to_uint _s) 200 (to_uint _b) _r /\
       Glob.mem = storeW8 m1 (to_uint _b + to_uint pos) (bat _m (to_uint _d) (to_uint i))).
+ auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hx hf hlt _; have hr := rateP _r hrk.
  have hi': to_uint i < _n by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _d; have h2 := W64.to_uint_cmp _b.
  have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  have ep: to_uint (u_add pos W64.one) = to_uint pos + 1 by rewrite uaddc //; smt().
  rewrite ei ep !addr8 1,2:/# to_uint_small 1:/# to_uint_small 1:/# trunc_zext8.
  split; first by smt().
  split; first by smt().
  split; first by smt().
  split; [by [] | split; first by smt()].
  by congr; rewrite /loadW8 /bat /loadW8 hf //; move: hd2 hd3; rewrite /disjN /#.
have hstep: 0 <= to_uint i =>
  mbytes _m (to_uint _d) (to_uint i + 1) =
    mbytes _m (to_uint _d) (to_uint i) ++ [bat _m (to_uint _d) (to_uint i)].
+ by move=> h; rewrite mkseqS // cats1.
exists* Glob.mem; elim* => m2; if.
+ wp; call (absorb_block_h _s _b _r m2).
  auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hi1 hp hp1 hx hf he; have hr := rateP _r hrk.
  have hp0 := W64.to_uint_cmp pos.
  have hpr: to_uint pos + 1 = _r by move: he; rewrite /u_eq => he; rewrite -hp he to_uint_small /#.
  have hl: lanes_at (storeW8 m1 (to_uint _b + to_uint pos) (bat _m (to_uint _d) (to_uint i))) (to_uint _s)
           = lanes_at m1 (to_uint _s).
  + by apply lanes_ext => x hx1; rewrite storeW8E get_setE ifF //; move: hd1; rewrite /disjN /#.
  move=> mem safe hA hf2 _; split; first by smt().
  split.
  + rewrite hA hl hi hstep; first by smt(W64.to_uint_cmp).
    rewrite catA; apply (xof_full _ _ _ _ _ _ _ _ _ hx hpr); first by smt().
    by move=> j hj; rewrite bat_store /#.
  move=> x hx1 hx2; rewrite hf2 // storeW8E get_setE ifF; first by smt().
  by apply hf.
auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hi1 hp hp1 hx hf he; have hr := rateP _r hrk.
have hpr: to_uint pos + 1 < _r.
+ case: (to_uint pos + 1 = _r) => [e | hne]; last by smt().
  by move: he; rewrite /u_eq -(W64.to_uintK v_pos{hr}) hp e.
have hl: lanes_at (storeW8 m1 (to_uint _b + to_uint pos) (bat _m (to_uint _d) (to_uint i))) (to_uint _s)
         = lanes_at m1 (to_uint _s).
+ by apply lanes_ext => x hx1; rewrite storeW8E get_setE ifF //; move: hd1; rewrite /disjN /#.
split; first by smt().
split.
+ rewrite hl hi hp hstep; first by smt(W64.to_uint_cmp).
  rewrite catA.
  by apply (xof_byte _ _ _ _ _ _ _ _ hx hpr); [smt() | move=> j hj; rewrite bat_store /#].
move=> x hx1 hx2; rewrite storeW8E get_setE ifF; first by smt(W64.to_uint_cmp).
by apply hf.
qed.

phoare xof_absorb_ll (_r _n : int) :
  [ USponge.f_keccak_xof_absorb :
    v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof.
proc; while (v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
             to_uint v_i <= _n) (_n - to_uint v_i); last first.
+ by auto => /> hrk h0 h1 i hi hn; rewrite ltc //; smt().
move=> z; if.
+ wp; call absorb_block_ll; auto => /> &hr hrk h0 h1 hi hlt _ hle; have hr := rateP _r hrk.
  have hu := W64.to_uint_cmp v_i{hr}.
  have ei: to_uint (u_add v_i{hr} (W64.of_int _r)) = to_uint v_i{hr} + _r by rewrite uaddc //; smt().
  by move: hle; rewrite lec ?ei //; smt().
seq 5 : (v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
         to_uint v_i <= _n /\ _n - to_uint v_i < z) 1%r 1%r 0%r 1%r => //.
+ auto => /> &hr hrk h0 h1 hi hlt _; have hi': to_uint v_i{hr} < _n by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
+ by if => //; wp; call absorb_block_ll.
hoare; auto => /> &hr hrk h0 h1 hi hlt _.
have hi': to_uint v_i{hr} < _n by move: hlt; rewrite ltc //; smt().
by rewrite uaddc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The last block: trail byte, zeros, top bit of byte r-1                     *)

lemma or128 (w : W8.t) : !w.[7] => w `|` W8.of_int 128 = w `^` W8.of_int 128.
proof.
move=> h; apply W8.wordP => i hi; rewrite W8.orwE W8.xorwE W8.of_intwE hi /= /W8.int_bit /=.
have: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 by smt().
by case => [->|[->|[->|[->|[->|[->|[->|->]]]]]]] //=; rewrite h.
qed.

lemma or128_of (w : W8.t) : u_trunc8 (u_or (u_zext8 w) (W64.of_int 128)) = w `|` W8.of_int 128.
proof.
apply W8.wordP => i hi; rewrite trunc8_bit // /u_or W64.orwE W8.orwE; congr.
+ have [-> h] := zext8_of w; rewrite (of_int_bit _ 8) 1..3:/# W8.get_to_uint /ibit /#.
by rewrite W64.of_intwE W8.of_intwE hi /= /W64.int_bit /W8.int_bit /= /#.
qed.

(* memory after the bytes pos .. n-1 of the buffer at b are t, 0, 0, ...      *)
op padm (m0 : global_mem_t) (b pos : int) (t : W8.t) (n x : int) : W8.t =
  if b + pos <= x < b + n then (if x = b + pos then t else W8.zero) else m0.[x].

lemma last_block r A (m0 m : global_mem_t) b pos l t :
  rate_ok r => xof r A (bat m0 b) pos l => !t.[7] =>
  (forall i, 0 <= i < r =>
     m.[b + i] = if i = r - 1 then padm m0 b pos t r (b + i) `|` W8.of_int 128
                 else padm m0 b pos t r (b + i)) =>
  stateabsorb A (mbytes m b r) = ABSORB1600 t r l.
proof.
move=> hrk; have hr := rateP r hrk; rewrite /xof => [#] -> hp hf ht hm.
have hs: size (chunkremains r l) = pos by rewrite size_chunkremains hp.
rewrite /ABSORB1600 /stateabsorb_last; apply stb_inj => i hi.
rewrite {2}/stb /addratebit stwordsK /addratebit8 WArray200.get_setE 1:/# -/(stb _ i) -/(stb _ (r - 1)).
have hb: forall j, 0 <= j < r => nth W8.zero (rcons (chunkremains r l) t) j = padm m0 b pos t r (b + j).
+ move=> j hj; rewrite nth_rcons hs /padm; case: (j < pos) => h1; first by rewrite ifF 1:/# -hf /#.
  by smt().
rewrite !stb_absorb // 1:/#; case: (i = r - 1) => [-> | hne].
+ rewrite nth_mkseq 1:/# /= /bat /loadW8 hm 1:/# /= or128; first by rewrite /padm; smt(W8.zerowE).
  by rewrite hb 1:/# W8.xorwA.
congr; case: (i < r) => hir; first by rewrite nth_mkseq 1:/# /= /bat /loadW8 hm 1:/# hne /= hb /#.
by rewrite !nth_out ?size_mkseq ?size_rcons ?hs /#.
qed.

lemma padmS (m0 m : global_mem_t) b pos t n x v :
  (forall x, m.[x] = padm m0 b pos t n x) => pos < n => 0 <= pos =>
  v = W8.zero =>
  (storeW8 m (b + n) v).[x] = padm m0 b pos t (n + 1) x.
proof. by move=> h hn hp ->; rewrite storeW8E get_setE h /padm; smt(). qed.

(* the write of byte r-1                                                      *)
lemma pad_top (m0 m : global_mem_t) b pos t r j :
  (forall x, m.[x] = padm m0 b pos t r x) => 0 <= j < r =>
  (storeW8 m (b + (r - 1)) (m.[b + (r - 1)] `|` W8.of_int 128)).[b + j]
  = if j = r - 1 then padm m0 b pos t r (b + j) `|` W8.of_int 128 else padm m0 b pos t r (b + j).
proof. by move=> h hj; rewrite storeW8E get_setE !h; smt(). qed.

lemma pad_out (m0 m : global_mem_t) b pos t r x v :
  (forall x, m.[x] = padm m0 b pos t r x) => 0 <= pos < r => !(b <= x < b + r) =>
  (storeW8 m (b + (r - 1)) v).[x] = m0.[x].
proof. by move=> h hp hx; rewrite storeW8E get_setE h /padm; smt(). qed.

hoare xof_finalize_h (_s _b : W64.t) (_pos _r : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_keccak_xof_finalize :
    v_s = _s /\ v_buf = _b /\ v_buf_pos = W64.of_int _pos /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (ABSORB1600 SHAKE_DS_BYTE _r _l) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _b) _r /\ UGhost.safe.
proof.
proc.
seq 5 : (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\ 0 <= _pos < _r /\
         xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
         to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
         disjN (to_uint _s) 200 (to_uint _b) _r /\
         (forall x, Glob.mem.[x] = padm _m (to_uint _b) _pos SHAKE_DS_BYTE _r x)).
+ while (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\ 0 <= _pos < _r /\
         xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
         to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
         disjN (to_uint _s) 200 (to_uint _b) _r /\ _pos + 1 <= to_uint v_pos <= _r /\
         (forall x, Glob.mem.[x] = padm _m (to_uint _b) _pos SHAKE_DS_BYTE (to_uint v_pos) x)).
  + auto => /> &hr hrk hs hp0 hp1 hx hsb hbb hd hn0 hn1 hm hlt; have hr := rateP _r hrk.
    have hlt': to_uint v_pos{hr} < _r by move: hlt; rewrite ltc //; smt().
    have h1 := W64.to_uint_cmp _b.
    rewrite uaddc //; first by smt().
    rewrite addr8 1:/# !to_uint_small 1:/#; split; first by smt().
    split; first by smt().
    by move=> x; apply (padmS _ _ _ _ _ _ _ _ hm) => //; smt().
  auto => /> &hr hrk hs hx hsb hbb hd; have hr := rateP _r hrk.
  have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
  have h1 := W64.to_uint_cmp _b.
  have ep: to_uint (W64.of_int _pos) = _pos by rewrite to_uint_small //; smt().
  have ep1: to_uint (u_add (W64.of_int _pos) W64.one) = _pos + 1 by rewrite uaddc ?ep //; smt().
  rewrite ep1 addr8 ep 1:/# to_uint_small 1:/#; split.
  + split; first by smt().
    split; first by smt().
    split; first by smt().
    by move=> x; rewrite storeW8E get_setE /padm /SHAKE_DS_BYTE trunc8_of; smt().
  move=> mem safe p hn _ _ _ hp0 hp1 hm; have ->: _r = to_uint p; last by [].
  by move: hn; rewrite ltc //; smt().
exists* Glob.mem; elim* => m1.
call (absorb_block_h _s _b _r
        (storeW8 m1 (to_uint _b + (_r - 1)) (m1.[to_uint _b + (_r - 1)] `|` W8.of_int 128))).
auto => /> &hr hrk hs hp0 hp1 hx hsb hbb hd hm; have hr := rateP _r hrk.
have h1 := W64.to_uint_cmp _b.
have er: to_uint (u_sub (W64.of_int _r) W64.one) = _r - 1 by rewrite subc to_uint_small /#.
rewrite er addr8 er 1:/# or128_of /loadW8 to_uint_small 1:/#.
split; first by smt().
move=> _ _ _ mem safe hA hf _; split.
+ rewrite hA; congr.
  rewrite -(last_block _ _ _ (storeW8 m1 (to_uint _b + (_r - 1)) (m1.[to_uint _b + (_r - 1)] `|` W8.of_int
    128))
              (to_uint _b) _ _ SHAKE_DS_BYTE hrk hx).
  + by rewrite /SHAKE_DS_BYTE W8.of_intwE.
  + by move=> i hi; apply pad_top.
  congr; apply lanes_ext => x hx1; apply (pad_out _ _ _ _ _ _ _ _ hm); first by smt().
  by move: hd; rewrite /disjN /#.
move=> x hx1 hx2; rewrite hf //.
by apply (pad_out _ _ _ _ _ _ _ _ hm); smt().
qed.

lemma sint_incr (i n : W64.t) :
  to_sint i < to_sint n => to_sint (u_add i W64.one) = to_sint i + 1.
proof.
move=> h; have /= hc := W64.to_sint_cmp n; have /= hc' := W64.to_sint_cmp i.
have e: W64.of_int (to_sint i + 1) = u_add i W64.one by rewrite W64.of_intD sintK.
by rewrite -e sint_small //; smt().
qed.

lemma xof_finalize_ll : islossless USponge.f_keccak_xof_finalize.
proof.
proc; call absorb_block_ll; wp; while (true) (to_sint v_rate - to_sint v_pos).
+ by move=> z; auto => /> &hr; rewrite /u_lt => hlt; rewrite (sint_incr _ _ hlt) /#.
by auto => /> &hr p; rewrite /u_lt /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Zero state                                                                 *)

hoare state_init_h (_s : W64.t) (_m : global_mem_t) :
  USponge.f_keccak_state_init :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _s + 200 <= W64.modulus
    ==>
    (forall x, Glob.mem.[x] = if to_uint _s <= x < to_uint _s + 200 then W8.zero else _m.[x]) /\ UGhost.safe.
proof.
proc.
while (v_s = _s /\ UGhost.safe /\ to_uint _s + 200 <= 18446744073709551616 /\ to_uint v_i <= 25 /\
       (forall x, Glob.mem.[x] =
         if to_uint _s <= x < to_uint _s + 8 * to_uint v_i then W8.zero else _m.[x])); last first.
+ auto => /> &hr hs hb; split; first by smt().
  move=> mem safe i hn _ hi h; have e: to_uint i = 25 by move: hn; rewrite ltc //; smt().
  by move=> x; rewrite h e.
auto => /> &hr hs hb hi h hlt; have hi': to_uint v_i{hr} < 25 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}.
rewrite uaddc //; first by smt().
rewrite addr64 1:modulusE 1:/# 1:/#; split; first by smt().
split; first by smt().
by move=> x; rewrite get_sto64 h W8u8.get_zero; smt().
qed.

lemma state_init_ll : islossless USponge.f_keccak_state_init.
proof.
proc; while (to_uint v_i <= 25) (25 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 25 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

lemma lanes_zero m p : (forall x, p <= x < p + 200 => m.[x] = W8.zero) => lanes_at m p = st0.
proof.
move=> h; apply stb_inj => i hi; rewrite lanes_byte // h 1:/# stbE // /st0 Array25.initiE 1:/# /=.
by rewrite W8u8.get_zero.
qed.

(* ------------------------------------------------------------------------- *)
(* Shake128State (r = 168), Shake256State (r = 136): lanes at s, buf at
   s + 200, buf_pos at s + 200 + r, squeezing, squeeze_pos behind it          *)

(* l has been absorbed                                                        *)
op absd (r : int) (m : global_mem_t) (s : int) (l : W8.t list) =
  xof r (lanes_at m s) (bat m (s + 200)) (to_uint (loadW32 m (s + 200 + r))) l.

lemma loadW32_ext (m m' : global_mem_t) (p : int) :
  (forall x, p <= x < p + 4 => m.[x] = m'.[x]) => loadW32 m p = loadW32 m' p.
proof. by move=> h; rewrite /loadW32; congr; apply W4u8.Pack.init_ext => i hi /=; apply h => /#. qed.

lemma fld_at (s : W64.t) (o n : int) :
  to_uint s + n <= 18446744073709551616 => 0 <= o < n => to_uint (u_fld s o) = to_uint s + o.
proof.
move=> h ho; have h0 := W64.to_uint_cmp s.
by rewrite /u_fld W64.to_uintD_small to_uint_small //; smt(modulusE).
qed.

(* stores to the three U32 fields                                             *)
lemma absd_pos_store r m s l (v : W64.t) f :
  0 < r <= 200 => xof r (lanes_at m s) (bat m (s + 200)) (to_uint v) l => f = s + 200 + r =>
  absd r (storeW32 m f (u_trunc32 v)) s l.
proof.
move=> hr h ->; have hp := xof_pos _ _ _ _ _ _ h; 1: smt().
rewrite /absd store_load32_eq.
have ->: to_uint (u_trunc32 v) = to_uint v by rewrite /u_trunc32 W32.of_uintK pmod_small //; smt().
have ->: lanes_at (storeW32 m (s + 200 + r) (u_trunc32 v)) s = lanes_at m s.
+ by apply lanes_ext => x hx; rewrite get_storeW32E ifF 1:/#.
by apply (xof_ext _ _ _ _ _ _ h) => i hi; rewrite /bat /loadW8 get_storeW32E ifF 1:/#.
qed.

hoare shake128_init_h (_s : W64.t) (_m : global_mem_t) :
  USponge.f_shake128_init :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _s + 380 <= W64.modulus
    ==>
    absd 168 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem (to_uint _s) 380 /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 380 <= 18446744073709551616 /\
         (forall x, Glob.mem.[x] = if to_uint _s <= x < to_uint _s + 200 + 168 then W8.zero else _m.[x])).
+ while (v_s = _s /\ UGhost.safe /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint v_i <= 168 /\
         (forall x, Glob.mem.[x] =
           if to_uint _s <= x < to_uint _s + 200 + to_uint v_i then W8.zero else _m.[x])).
  + auto => /> &hr hs hb hi h hlt; have hi': to_uint v_i{hr} < 168 by move: hlt; rewrite ltc //; smt().
    have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp _s.
    have hf := fld_at _s 200 380 hb _; 1: smt().
    rewrite uaddc //; first by smt().
    rewrite addr8 hf 1:/#; split; first by smt().
    split; first by smt().
    by move=> x; rewrite storeW8E get_setE h /u_trunc8 /=; smt().
  wp; call (state_init_h _s _m); auto => /> &hr hs hb; split; first by smt().
  move=> _ mem safe h hsf mem' safe' i hn _ hi h'; have e: to_uint i = 168 by move: hn; rewrite ltc //; smt().
  by move=> x; rewrite h' e.
auto => /> &hr hs hb h; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 380) 1,3,5:/# 1..3:/#; split.
+ have hx: forall x, to_uint _s <= x < to_uint _s + 200 + 168 =>
    (storeW32 (storeW32 (storeW32 Glob.mem{hr} (to_uint _s + (200 + 168)) (u_trunc32 W64.zero))
      (to_uint _s + (204 + 168)) (u_trunc32 W64.zero)) (to_uint _s + (208 + 168)) (u_trunc32 W64.zero)).[x] =
        W8.zero.
  + by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifT.
  move: hx => /= hx; rewrite /absd lanes_zero; first by move=> x hx1; apply hx => /#.
  rewrite -addzA /= store_load32_neq 1:/# store_load32_neq 1:/# store_load32_eq.
  have ->: to_uint (u_trunc32 W64.zero) = 0 by rewrite /u_trunc32.
  by apply xof0.
by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifF 1:/#.
qed.

lemma shake128_init_ll : islossless USponge.f_shake128_init.
proof.
proc; wp; while (to_uint v_i <= 168) (168 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 168 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
wp; call state_init_ll; auto => /> i h1 h2; rewrite ltc //; smt().
qed.

hoare shake128_absorb_h (_s _d : W64.t) (_n : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake128_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ absd 168 _m (to_uint _s) _l /\
    to_uint _s + 380 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 380 (to_uint _d) _n
    ==>
    absd 168 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem (to_uint _s) 380 /\ UGhost.safe.
proof.
proc; wp.
call (xof_absorb_h _s (u_fld _s 200) _d (to_uint (loadW32 _m (to_uint _s + 200 + 168))) 168 _n _l _m).
auto => /> &hr hn0 hn1 hs ha hb hdb hd; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 380) 1,3:/# 1,2:/# lea80 /u_zext32 -addzA /=.
split.
+ split; first by rewrite /rate_ok.
  move: hd; rewrite /disjN => hd; split; first by move: ha; rewrite /absd /=.
  by smt().
move=> _ _ _ _ _ _ _ v mem safe h hf hsf; split; first by apply absd_pos_store => //; ring.
by move=> x hx1; rewrite get_storeW32E ifF 1:/# hf /#.
qed.

phoare shake128_absorb_ll (_n : int) :
  [ USponge.f_shake128_absorb : v_len = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof. by proc; wp; call (xof_absorb_ll 168 _n); auto => /> _ _; rewrite /rate_ok. qed.

hoare shake128_finalize_h (_s : W64.t) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake128_finalize :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ absd 168 _m (to_uint _s) _l /\
    to_uint _s + 380 <= W64.modulus
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE128_ABSORB _l) /\
    to_uint (loadW32 Glob.mem (to_uint _s + 208 + 168)) = 0 /\
    frameN _m Glob.mem (to_uint _s) 380 /\ UGhost.safe.
proof.
proc; wp.
call (xof_finalize_h _s (u_fld _s 200) (to_uint (loadW32 _m (to_uint _s + 200 + 168))) 168 _l _m).
auto => /> &hr hs ha hb; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 380) 1,3,5,7:/# 1..4:/# lea80 /u_zext32 -!addzA /=.
split.
+ split; first by rewrite /rate_ok.
  split; first by move: ha; rewrite /absd /=.
  by rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf hsf; split.
+ rewrite -h; apply lanes_ext => x hx; rewrite !get_storeW32E !ifF /#.
split; first by rewrite store_load32_eq /u_trunc32.
by move=> x hx1; rewrite !get_storeW32E !ifF 1..3:/# hf /#.
qed.

hoare shake256_init_h (_s : W64.t) (_m : global_mem_t) :
  USponge.f_shake256_init :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _s + 348 <= W64.modulus
    ==>
    absd 136 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem (to_uint _s) 348 /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\
         (forall x, Glob.mem.[x] = if to_uint _s <= x < to_uint _s + 200 + 136 then W8.zero else _m.[x])).
+ while (v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint v_i <= 136 /\
         (forall x, Glob.mem.[x] =
           if to_uint _s <= x < to_uint _s + 200 + to_uint v_i then W8.zero else _m.[x])).
  + auto => /> &hr hs hb hi h hlt; have hi': to_uint v_i{hr} < 136 by move: hlt; rewrite ltc //; smt().
    have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp _s.
    have hf := fld_at _s 200 348 hb _; 1: smt().
    rewrite uaddc //; first by smt().
    rewrite addr8 hf 1:/#; split; first by smt().
    split; first by smt().
    by move=> x; rewrite storeW8E get_setE h /u_trunc8 /=; smt().
  wp; call (state_init_h _s _m); auto => /> &hr hs hb; split; first by smt().
  move=> _ mem safe h hsf mem' safe' i hn _ hi h'; have e: to_uint i = 136 by move: hn; rewrite ltc //; smt().
  by move=> x; rewrite h' e.
auto => /> &hr hs hb h; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 348) 1,3,5:/# 1..3:/#; split.
+ have hx: forall x, to_uint _s <= x < to_uint _s + 200 + 136 =>
    (storeW32 (storeW32 (storeW32 Glob.mem{hr} (to_uint _s + (200 + 136)) (u_trunc32 W64.zero))
      (to_uint _s + (204 + 136)) (u_trunc32 W64.zero)) (to_uint _s + (208 + 136)) (u_trunc32 W64.zero)).[x] =
        W8.zero.
  + by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifT.
  move: hx => /= hx; rewrite /absd lanes_zero; first by move=> x hx1; apply hx => /#.
  rewrite -addzA /= store_load32_neq 1:/# store_load32_neq 1:/# store_load32_eq.
  have ->: to_uint (u_trunc32 W64.zero) = 0 by rewrite /u_trunc32.
  by apply xof0.
by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifF 1:/#.
qed.

lemma shake256_init_ll : islossless USponge.f_shake256_init.
proof.
proc; wp; while (to_uint v_i <= 136) (136 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 136 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
wp; call state_init_ll; auto => /> i h1 h2; rewrite ltc //; smt().
qed.

hoare shake256_absorb_h (_s _d : W64.t) (_n : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ absd 136 _m (to_uint _s) _l /\
    to_uint _s + 348 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 348 (to_uint _d) _n
    ==>
    absd 136 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem (to_uint _s) 348 /\ UGhost.safe.
proof.
proc; wp.
call (xof_absorb_h _s (u_fld _s 200) _d (to_uint (loadW32 _m (to_uint _s + 200 + 136))) 136 _n _l _m).
auto => /> &hr hn0 hn1 hs ha hb hdb hd; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 348) 1,3:/# 1,2:/# lea80 /u_zext32 -addzA /=.
split.
+ split; first by rewrite /rate_ok.
  move: hd; rewrite /disjN => hd; split; first by move: ha; rewrite /absd /=.
  by smt().
move=> _ _ _ _ _ _ _ v mem safe h hf hsf; split; first by apply absd_pos_store => //; ring.
by move=> x hx1; rewrite get_storeW32E ifF 1:/# hf /#.
qed.

phoare shake256_absorb_ll (_n : int) :
  [ USponge.f_shake256_absorb : v_len = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof. by proc; wp; call (xof_absorb_ll 136 _n); auto => /> _ _; rewrite /rate_ok. qed.

hoare shake256_finalize_h (_s : W64.t) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_finalize :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ absd 136 _m (to_uint _s) _l /\
    to_uint _s + 348 <= W64.modulus
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE256_ABSORB _l) /\
    to_uint (loadW32 Glob.mem (to_uint _s + 208 + 136)) = 0 /\
    frameN _m Glob.mem (to_uint _s) 348 /\ UGhost.safe.
proof.
proc; wp.
call (xof_finalize_h _s (u_fld _s 200) (to_uint (loadW32 _m (to_uint _s + 200 + 136))) 136 _l _m).
auto => /> &hr hs ha hb; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 348) 1,3,5,7:/# 1..4:/# lea80 /u_zext32 -!addzA /=.
split.
+ split; first by rewrite /rate_ok.
  split; first by move: ha; rewrite /absd /=.
  by rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf hsf; split.
+ rewrite -h; apply lanes_ext => x hx; rewrite !get_storeW32E !ifF /#.
split; first by rewrite store_load32_eq /u_trunc32.
by move=> x hx1; rewrite !get_storeW32E !ifF 1..3:/# hf /#.
qed.


(* ------------------------------------------------------------------------- *)
(* Squeezing                                                                  *)

hoare shake128_squeezeblock_h (_s _o : W64.t) (_m : global_mem_t) :
  USponge.f_shake128_squeezeblock :
    v_s = _s /\ v_out = _o /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + 168 <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) 168
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (lanes_at _m (to_uint _s)) /\
    (forall i, 0 <= i < 168 => Glob.mem.[to_uint _o + i] = stb (lanes_at _m (to_uint _s)) i) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) 168 /\ UGhost.safe.
proof.
proc; call (squeeze_block_h _s _o 168 _m).
by auto => /> *; rewrite /rate_ok.
qed.

lemma shake128_squeezeblock_ll : islossless USponge.f_shake128_squeezeblock.
proof. by proc; call squeeze_block_ll; auto. qed.

(* byte n of the SHAKE256 output for the absorbed state A                     *)
op sbyte (A : state) (n : int) : W8.t = stb (st_i A (n %/ 136 + 1)) (n %% 136).

lemma sbyteE A len : 0 <= len => mkseq (sbyte A) len = SQUEEZE1600 136 len A.
proof.
move=> h; apply (eq_from_nth W8.zero); first by rewrite size_mkseq size_SQUEEZE1600 // /#.
by move=> i; rewrite size_mkseq => hi; rewrite nth_mkseq 1:/# /= nth_SQUEEZE1600 // /#.
qed.

(* n bytes have been squeezed: L holds the current block, f the copy in buf,
   p bytes of it are used                                                     *)
op [opaque] sqs (L : state) (f : int -> W8.t) (p : int) (A : state) (n : int) =
     0 <= p <= 136 /\ 0 <= n - p /\ (n - p) %% 136 = 0 /\ L = st_i A ((n - p) %/ 136 + 1)
  /\ (0 < p => forall j, 0 <= j < 136 => f j = stb L j).

lemma sqs0 A f : sqs (keccak_f1600_op A) f 0 A 0.
proof. by rewrite /sqs /= /st_i iter1. qed.

lemma sqs_pos L f p A n : sqs L f p A n => 0 <= p <= 136.
proof. by rewrite /sqs. qed.

lemma sqs_full L f p A n :
  sqs L f p A n => 0 < p => forall j, 0 <= j < 136 => f j = stb L j.
proof. by rewrite /sqs => [#] _ _ _ _ _ h hp; apply h. qed.

lemma sqs_zero L f g A n : sqs L f 0 A n => sqs L g 0 A n.
proof. by rewrite /sqs. qed.

lemma sqs_ext L f g p A n :
  sqs L f p A n => (forall j, 0 <= j < 136 => g j = f j) => sqs L g p A n.
proof. by rewrite /sqs => [#] h1 h2 h3 h4 -> h hg; do! split => //; move=> hp j hj; rewrite hg // h. qed.

lemma sqs_next L f g A n : sqs L f 136 A n => sqs (keccak_f1600_op L) g 0 A n.
proof.
rewrite /sqs => [#] _ _ h2 h3 -> _ /=; split; first by smt().
split; first by smt().
have ->: n %/ 136 + 1 = (n - 136) %/ 136 + 1 + 1 by smt().
by rewrite /st_i (iterS ((n - 136) %/ 136 + 1)) 1:/#.
qed.

lemma sqs_step L f p A n :
  sqs L f p A n => p < 136 => (forall j, 0 <= j < 136 => f j = stb L j) =>
  f p = sbyte A n /\ sqs L f (p + 1) A (n + 1).
proof.
rewrite /sqs => [#] h0 _ h2 h3 hL _ hp hf; split; last by smt().
by rewrite hf 1:/# hL /sbyte; congr; [congr; congr |]; smt().
qed.

hoare shake256_squeeze_h (_s _o : W64.t) (_n _k : int) (_A : state) (_m : global_mem_t) :
  USponge.f_shake256_squeeze :
    v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\
    sqs (lanes_at _m (to_uint _s)) (bat _m (to_uint _s + 200))
        (to_uint (loadW32 _m (to_uint _s + 344))) _A _k /\
    to_uint _s + 348 <= W64.modulus /\ to_uint _o + _n <= W64.modulus /\
    disjN (to_uint _s) 348 (to_uint _o) _n
    ==>
    (forall i, 0 <= i < _n => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
    sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200))
        (to_uint (loadW32 Glob.mem (to_uint _s + 344))) _A (_k + _n) /\
    fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\
         disjN (to_uint _s) 348 (to_uint _o) _n /\ 0 <= _n /\
         (forall i, 0 <= i < _n => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
         sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos) _A (_k +
           _n) /\
         fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n); last first.
+ auto => /> &hr hs hsb hd hn ho hq hf; have hp := sqs_pos _ _ _ _ _ hq.
  rewrite (fld_at _s 344 348) 1,2:/#; split.
  + by move=> i hi0 hi1; rewrite get_storeW32E ifF; [move: hd; rewrite /disjN /# | apply ho].
  split.
  + rewrite store_load32_eq.
    have ->: to_uint (u_trunc32 v_src_pos{hr}) = to_uint v_src_pos{hr}.
    + by rewrite /u_trunc32 W32.of_uintK pmod_small //; smt().
    rewrite (lanes_ext Glob.mem{hr}); first by move=> x hx; rewrite get_storeW32E ifF 1:/#.
    by apply (sqs_ext _ _ _ _ _ _ hq) => j hj; rewrite /bat /loadW8 get_storeW32E ifF 1:/#.
  by move=> x hx1 hx2; rewrite get_storeW32E ifF 1:/# hf.
while (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 348 <= 18446744073709551616 /\ to_uint _o + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_written <= _n /\
       (forall i, 0 <= i < to_uint v_written => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
       sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos)
           _A (_k + to_uint v_written) /\
       fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n); last first.
+ auto => /> &hr hn0 hn1 hs hq hsb hob hd;
    rewrite (fld_at _s 344 348) 1,2:/# /u_zext32 W64.of_uintK pmod_small.
  + by have /= := W32.to_uint_cmp (loadW32 _m (to_uint _s + 344)); smt().
  split; first by split => //; smt().
  move=> mem safe p w hn _ hw ho hq' hf; have ew: to_uint w = _n by move: hn; rewrite ltc //; smt().
  split; [by move=> i h0 h1; apply ho => /# | by move: hq'; rewrite ew].
seq 1 : (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 348 <= 18446744073709551616 /\ to_uint _o + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_written < _n /\
       (forall i, 0 <= i < to_uint v_written => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
       sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos)
           _A (_k + to_uint v_written) /\
       fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_src_pos < 136).
+ exists* Glob.mem, v_src_pos; elim* => m1 p; if.
  + wp; call (squeeze_block_h _s (u_fld _s 200) 136 m1).
    auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hlt he; have h1 := W64.to_uint_cmp _s.
    have hlt': to_uint v_written{hr} < _n by move: hlt; rewrite ltc //; smt().
    have ep: to_uint p = 136 by move: he; rewrite /u_eq => ->; rewrite to_uint_small.
    rewrite (fld_at _s 200 348) 1,2:/# lea80 /=; split.
    + by split; [rewrite /rate_ok | rewrite /disjN /#].
    move=> _ _ _ _ mem safe hA hb hr hsf; split => //; split.
    + move=> i hi0 hi1; rewrite hr; first 2 by move: hd; rewrite /disjN /#.
      by apply ho.
    split; first by rewrite hA; move: hq; rewrite ep; apply sqs_next.
    by move=> x hx1 hx2; rewrite hr 1,2:/# hf.
  auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hlt he; have hp := sqs_pos _ _ _ _ _ hq.
  split; first by move: hlt; rewrite ltc //; smt().
  case: (to_uint p = 136) => [e | hne]; last by smt().
  by move: he; rewrite /u_eq -(W64.to_uintK p) e.
seq 1 : (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 348 <= 18446744073709551616 /\ to_uint _o + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_written < _n /\
       (forall i, 0 <= i < to_uint v_written => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
       sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos)
           _A (_k + to_uint v_written) /\
       fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_src_pos < 136 /\
         (forall j, 0 <= j < 136 =>
           bat Glob.mem (to_uint _s + 200) j = stb (lanes_at Glob.mem (to_uint _s)) j)).
+ exists* Glob.mem, v_src_pos, v_written; elim* => m1 p w; if; last first.
  + auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hp hne.
    have hp0: 0 < to_uint p.
    + case: (to_uint p = 0) => [e | h]; last by smt(W64.to_uint_cmp).
      by move: hne; rewrite /u_eq -(W64.to_uintK p) e.
    by move=> j hj0 hj1; have h := sqs_full _ _ _ _ _ hq hp0; apply h.
  while (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ UGhost.safe /\ v_src_pos = p /\
  v_written = w /\
         to_uint _s + 348 <= 18446744073709551616 /\ to_uint v_li <= 17 /\
         outb m1 Glob.mem (to_uint _s + 200) (lanes_at m1 (to_uint _s)) (8 * to_uint v_li)); last first.
  + auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hp he; split; first by apply outb0.
    move=> mem safe li hn _ hl hb; have el: to_uint li = 17 by move: hn; rewrite ltc //; smt().
    move: hb; rewrite el /= => hb.
    have hL := outb_lanes _ _ _ _ _ (to_uint _s) hb _; first by rewrite /disjN /#.
    have hB: forall j, 0 <= j < 136 => bat mem (to_uint _s + 200) j = stb (lanes_at mem (to_uint _s)) j.
    + by move=> j hj; rewrite hL /bat /loadW8 hb ifT 1:/#; congr; ring.
    split.
    + by move=> i hi0 hi1; rewrite hb ifF; [move: hd; rewrite /disjN /# | apply ho].
    split.
    + by rewrite hL; move: hq; have ->: to_uint p = 0; [move: he; rewrite /u_eq => -> | apply sqs_zero].
    split; last by move=> j hj0 hj1; apply hB.
    by move=> x hx1 hx2; rewrite hb ifF 1:/# hf.
  exists* v_li, Glob.mem; elim* => i m2; wp.
  call (store64_le_h (u_lea8 (u_fld _s 200) (u_mul i (W64.of_int 8))) (loadW64 m2 (u_addr64 _s i)) m2).
  auto => /> &hr hs hsb hi ho hlt; have h1 := W64.to_uint_cmp _s; have h0 := W64.to_uint_cmp i.
  have hi': to_uint i < 17 by move: hlt; rewrite ltc //; smt().
  have em := idx8m i _; 1: smt().
  have ef := fld_at _s 200 348 hsb _; 1: smt().
  have el: to_uint (u_lea8 (u_fld _s 200) (u_mul i (W64.of_int 8))) = to_uint _s + 200 + 8 * to_uint i.
  + by rewrite lea8 em ef //; smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  rewrite el em ei (addr64 _s i) 1:modulusE 1:/# 1:/#; split; first by smt().
  move=> _ _ _ _ _ _ _; split; first by smt().
  rewrite lanes_load 1:/# (outb_lanes _ _ _ _ _ _ ho); first by rewrite /disjN /#.
  by apply outbS => // /#.
auto => /> &hr hn0 hn1 hs hsb hob hd hw' ho hq hf hp hB.
have h1 := W64.to_uint_cmp _s; have h2 := W64.to_uint_cmp _o; have h3 := W64.to_uint_cmp v_src_pos{hr}.
have h4 := W64.to_uint_cmp v_written{hr}; have ef := fld_at _s 200 348 hsb _; 1: smt().
have [hv hq'] := sqs_step _ _ _ _ _ hq hp hB.
have e1: to_uint (u_add v_src_pos{hr} W64.one) = to_uint v_src_pos{hr} + 1 by rewrite uaddc //; smt().
have e2: to_uint (u_add v_written{hr} W64.one) = to_uint v_written{hr} + 1 by rewrite uaddc //; smt().
rewrite e1 e2 !addr8 ?ef 1,2:/# trunc_zext8 to_uint_small 1:/#.
split; first by smt().
split; first by smt().
have ho1: forall x, to_uint _s <= x < to_uint _s + 348 =>
  (storeW8 Glob.mem{hr} (to_uint _o + to_uint v_written{hr})
     (loadW8 Glob.mem{hr} (to_uint _s + 200 + to_uint v_src_pos{hr}))).[x] = Glob.mem{hr}.[x].
+ by move=> x hx; rewrite storeW8E get_setE ifF //; move: hd; rewrite /disjN /#.
split.
+ move=> i hi0 hi1; rewrite storeW8E get_setE; case: (i = to_uint v_written{hr}) => [-> /= | hne].
  + by move: hv; rewrite /bat.
  by rewrite ifF 1:/# ho /#.
split.
+ rewrite (lanes_ext Glob.mem{hr}); first by move=> x hx; apply ho1 => /#.
  by rewrite addzA; apply (sqs_ext _ _ _ _ _ _ hq') => j hj; rewrite /bat /loadW8 ho1 /#.
by move=> x hx1 hx2; rewrite storeW8E get_setE ifF 1:/# hf.
qed.

phoare shake256_squeeze_ll (_n : int) :
  [ USponge.f_shake256_squeeze : v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof.
proc; wp; while (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written <= _n)
                (_n - to_uint v_written); last first.
+ by auto => /> h0 h1 w hw hn; rewrite ltc //; smt().
move=> z; wp.
seq 2 : (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written < _n /\
         _n - to_uint v_written = z) 1%r 1%r 0%r 1%r => //.
+ seq 1 : (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written < _n /\
           _n - to_uint v_written = z) 1%r 1%r 0%r 1%r => //.
  + if; first by wp; call squeeze_block_ll; auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
    by auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
  + if => //; while (to_uint v_li <= 17) (17 - to_uint v_li).
    + move=> z'; wp; call store64_le_ll; auto => /> &hr hi hlt.
      have hi': to_uint v_li{hr} < 17 by move: hlt; rewrite ltc //; smt().
      by rewrite uaddc //; smt().
    by auto => /> &hr h0 h1 hw _ i hi hn; rewrite ltc //; smt().
  hoare; if; first by wp; call (_: true ==> true) => //; auto => /> &hr h0 h1 hw hlt _; move: hlt;
    rewrite ltc //; smt().
  by auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
+ by auto => /> &hr h0 h1 hw; rewrite uaddc //; smt().
hoare; seq 1 : (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written < _n /\
                _n - to_uint v_written = z).
+ if; first by wp; call (_: true ==> true) => //; auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //;
    smt().
  by auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
if => //; while (#post); last by auto.
by wp; call (_: true ==> true) => //; auto.
qed.

(* ------------------------------------------------------------------------- *)
(* State in a stack frame [F, F+L)                                            *)

lemma frame_back (s0 : W64.t) (F : int) : u_add (u_sub s0 (W64.of_int F)) (W64.of_int F) = s0.
proof. by rewrite /u_add /u_sub; ring. qed.

op [opaque] inside (s n F L : int) = F <= s /\ s + n <= F + L.

hoare init256_fr (_s : W64.t) (_F _L : int) (_m : global_mem_t) :
  USponge.f_shake256_init :
    v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    absd 136 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_init_h _s m1) => />.
by move=> &hr hs hb hi hf mem safe _ hf2 _ x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

hoare absorb256_fr (_s _d : W64.t) (_n _F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
    absd 136 Glob.mem (to_uint _s) _l /\ to_uint _s + 348 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ disjN _F _L (to_uint _d) _n /\ frameN _m Glob.mem _F _L
    ==>
    absd 136 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_absorb_h _s _d _n _l m1) => />.
+ by move=> &hr _ h0 h1 hs ha hb hdb hi hd hf; move: hi hd; rewrite /inside /disjN /#.
move=> &hr _ h0 h1 hs ha hb hdb hi hd hf mem safe h hf2 _; split.
+ have <- // : mbytes m1 (to_uint v_data{hr}) _n = mbytes _m (to_uint v_data{hr}) _n.
  by apply mbytes_ext => x hx; apply hf; move: hd; rewrite /disjN /#.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

hoare finalize256_fr (_s : W64.t) (_F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_finalize :
    v_s = _s /\ UGhost.safe /\ absd 136 Glob.mem (to_uint _s) _l /\ to_uint _s + 348 <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200))
        (to_uint (loadW32 Glob.mem (to_uint _s + 344))) (SHAKE256_ABSORB _l) 0 /\
    frameN _m Glob.mem _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_finalize_h _s _l m1) => />.
move=> &hr hs ha hb hi hf mem safe -> /= -> hf2 _; split; first by apply sqs0.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

hoare squeeze256_fr (_s _o : W64.t) (_n _F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_squeeze :
    v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
    sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200))
        (to_uint (loadW32 Glob.mem (to_uint _s + 344))) (SHAKE256_ABSORB _l) 0 /\
    to_uint _s + 348 <= W64.modulus /\ to_uint _o + _n <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ disjN _F _L (to_uint _o) _n /\ frameN _m Glob.mem _F _L
    ==>
    mbytes Glob.mem (to_uint _o) _n = SHAKE256 _l _n /\
    fr2 _m Glob.mem (to_uint _o) _n _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_squeeze_h _s _o _n 0 (SHAKE256_ABSORB _l) m1) => />.
+ by move=> &hr _ h0 h1 hs hq hb hob hi hd hf; move: hi hd; rewrite /inside /disjN /#.
move=> &hr _ h0 h1 hs hq hb hob hi hd hf mem safe ho _ hf2 _; split.
+ rewrite /SHAKE256 /KECCAK1600 -sbyteE //; apply eq_in_mkseq => j hj /=.
  by rewrite /bat /loadW8 ho.
by move=> x hx1 hx2; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Fills and copies                                                           *)

(* ------------------------------------------------------------------------- *)
(* SHAKE256 on one and on two inputs                                          *)

hoare shake256_h (_o _i _sp : W64.t) (_n _len : int) (_m : global_mem_t) :
  USponge.f_shake256 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in = _i /\ v_inlen = W64.of_int _len /\
    0 <= _n < 4294967296 /\ 0 <= _len < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 400 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _i + _len <= W64.modulus /\
    disjN (to_uint _sp - 400) 400 (to_uint _o) _n /\ disjN (to_uint _sp - 400) 400 (to_uint _i) _len
    ==>
    mbytes Glob.mem (to_uint _o) _n = SHAKE256 (mbytes _m (to_uint _i) _len) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 400) 400 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
pose S := u_frame (u_sub _sp (W64.of_int 400)) 32.
call (squeeze256_fr S _o _n (to_uint _sp - 400) 400 (mbytes _m (to_uint _i) _len) _m).
call (finalize256_fr S (to_uint _sp - 400) 400 (mbytes _m (to_uint _i) _len) _m).
call (absorb256_fr S _i _len (to_uint _sp - 400) 400 [] _m).
call (init256_fr S (to_uint _sp - 400) 400 _m).
auto => /> &hr hn0 hn1 hl0 hl1 hs hsp ho hi hd1 hd2; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 400 32 hsp _ => //.
rewrite -/S eS; have hin: inside (to_uint _sp - 400 + 32) 348 (to_uint _sp - 400) 400 by rewrite /inside /#.
rewrite hin /=; split.
+ split; first by smt().
  by move=> x hx; rewrite zero_get // ifF 1:/#.
by rewrite frame_back /#.
qed.

hoare shake256_2_h (_o _a _b _sp : W64.t) (_n _la _lb : int) (_m : global_mem_t) :
  USponge.f_mlkem_shake256_2 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in1 = _a /\ v_len1 = W64.of_int _la /\
    v_in2 = _b /\ v_len2 = W64.of_int _lb /\
    0 <= _n < 4294967296 /\ 0 <= _la < 4294967296 /\ 0 <= _lb < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 432 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _a + _la <= W64.modulus /\ to_uint _b + _lb <= W64.modulus /\
    disjN (to_uint _sp - 432) 432 (to_uint _o) _n /\ disjN (to_uint _sp - 432) 432 (to_uint _a) _la /\
    disjN (to_uint _sp - 432) 432 (to_uint _b) _lb
    ==>
    mbytes Glob.mem (to_uint _o) _n
      = SHAKE256 (mbytes _m (to_uint _a) _la ++ mbytes _m (to_uint _b) _lb) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 432) 432 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
pose S := u_frame (u_sub _sp (W64.of_int 432)) 56.
pose l1 := mbytes _m (to_uint _a) _la; pose l2 := mbytes _m (to_uint _b) _lb.
seq 9 : (v_fp = u_sub _sp (W64.of_int 432) /\ UGhost.safe /\ 432 <= to_uint _sp /\
         disjN (to_uint _sp - 432) 432 (to_uint _o) _n /\
         mbytes Glob.mem (to_uint _o) _n = SHAKE256 (l1 ++ l2) _n /\
         fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 432) 432); last first.
+ exists* Glob.mem; elim* => m1; call (shake256_init_h S m1).
  auto => /> &hr hs hsp hd ho hf; have /= h0 := W64.to_uint_cmp _sp.
  have [eS _] := frame_at _sp 432 56 hsp _ => //.
  rewrite -/S eS /=; split; first by smt().
  move=> _ mem safe _ hf2 _; split.
  + by rewrite -ho; apply mbytes_ext => x hx; apply hf2; move: hd; rewrite /disjN /#.
  by rewrite frame_back /=; move=> x hx1 hx2; rewrite hf2 1:/# hf.
call (squeeze256_fr S _o _n (to_uint _sp - 432) 432 (l1 ++ l2) _m).
call (finalize256_fr S (to_uint _sp - 432) 432 (l1 ++ l2) _m).
call (absorb256_fr S _b _lb (to_uint _sp - 432) 432 l1 _m).
call (absorb256_fr S _a _la (to_uint _sp - 432) 432 [] _m).
call (init256_fr S (to_uint _sp - 432) 432 _m).
auto => /> &hr hn0 hn1 hl0 hl1 hl2 hl3 hs hsp ho ha hb hd1 hd2 hd3; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 432 56 hsp _ => //.
rewrite -/S eS; have hin: inside (to_uint _sp - 432 + 56) 348 (to_uint _sp - 432) 432 by rewrite /inside /#.
rewrite hin /=; split; first by smt().
by move=> x hx; rewrite zero_get // ifF 1:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* SHA3-256, SHA3-512                                                         *)

(* state [s, s+200) of the caller, frame [F, F+240), output, input            *)
op [opaque] geo (s o n d l F : int) =
     s + 200 <= 18446744073709551616 /\ o + n <= 18446744073709551616 /\ d + l <= 18446744073709551616
  /\ 0 <= F /\ F + 240 <= 18446744073709551616
  /\ disjN F 240 s 200 /\ disjN F 240 o n /\ disjN F 240 d l /\ disjN s 200 o n /\ disjN s 200 d l.

op fr3 (m0 m : global_mem_t) (s o n F : int) =
  forall x, !(s <= x < s + 200) => !(o <= x < o + n) => !(F <= x < F + 240) => m.[x] = m0.[x].

hoare sha3_core_h (_s _o _d _sp : W64.t) (_n _r _l : int) (_m : global_mem_t) :
  USponge.f_mlkem_sha3_core :
    v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ v_rate = W64.of_int _r /\
    v_data = _d /\ v_len = W64.of_int _l /\ rate_ok _r /\ _r <= 144 /\
    0 <= _n <= _r /\ _n %% 8 = 0 /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 240 <= to_uint _sp /\
    geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240)
    ==>
    mbytes Glob.mem (to_uint _o) _n = KECCAK1600 _r (mbytes _m (to_uint _d) _l) SHA3_DS_BYTE _n /\
    fr3 _m Glob.mem (to_uint _s) (to_uint _o) _n (to_uint _sp - 240) /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
pose B := u_frame (u_sub _sp (W64.of_int 240)) 72; pose msg := mbytes _m (to_uint _d) _l.
(* absorb *)
seq 9 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_rate = W64.of_int _r /\ v_i = W64.zero /\ rate_ok _r /\ _r <= 144 /\ 0 <= _n <= _r /\
         _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         xof _r (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint B)) (to_uint v_pos) msg /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240)).
+ seq 7 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ v_rate = W64.of_int _r /\ _r <= 144 /\ v_data = _d /\
         v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\ rate_ok _r /\ 0 <= _n <= _r /\ _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         lanes_at Glob.mem (to_uint _s) = st0 /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240)).
  + call (state_init_h _s (u_zero _m (to_uint B) 144)).
    auto => /> &hr hrk hr1 hn0 hn1 hn8 hl0 hl1 hs hsp hg.
    have [eB _] := frame_at _sp 240 72 hsp _ => //; rewrite -/B.
    split; first by move: hg; rewrite /geo /#.
    move=> _ _ mem safe h _; split; first by apply lanes_zero => x hx; rewrite h ifT.
    by move=> x hx1 hx2 hx3; rewrite h ifF // zero_get // eB ifF 1:/#.
  exists* Glob.mem; elim* => m1; call (xof_absorb_h _s B _d 0 _r _l [] m1).
  auto => /> &hr hn0 hn1 hn8 hrk hr1 hl0 hl1 hs hsp hg hL hf; have hr := rateP _r hrk.
  have [eB _] := frame_at _sp 240 72 hsp _ => //.
  rewrite eB hL to_uint_small 1:/#; split.
  + split; first by smt().
    split; first by apply xof0 => /#.
    by move: hg; rewrite /geo /disjN /#.
  move=> _ _ hx0 _ _ _ _ _ _ v mem safe hx hf2 _; split.
  + move: hx => /=; have -> // : mbytes m1 (to_uint _d) _l = msg.
    by apply mbytes_ext => x hx1; apply hf; move: hg; rewrite /geo /disjN /#.
  by move=> x hx1 hx2 hx3; rewrite hf2 1,2:/# hf.
(* padding *)
seq 10 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ rate_ok _r /\ 0 <= _n <= _r /\ _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (ABSORB1600 SHA3_DS_BYTE _r msg) /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240)).
+ exists* Glob.mem, v_pos; elim* => m0 p0.
  seq 4 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ v_rate = W64.of_int _r /\ _r <= 144 /\ rate_ok _r /\ 0 <= _n <= _r /\
         _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         0 <= to_uint p0 < _r /\
         xof _r (lanes_at m0 (to_uint _s)) (bat m0 (to_uint B)) (to_uint p0) msg /\
         fr3 _m m0 (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240) /\
         (forall x, Glob.mem.[x] = padm m0 (to_uint B) (to_uint p0) SHA3_DS_BYTE _r x)).
  + while (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ v_rate = W64.of_int _r /\ _r <= 144 /\ rate_ok _r /\ 0 <= _n <= _r /\
         _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         0 <= to_uint p0 < _r /\ to_uint p0 + 1 <= to_uint v_pos <= _r /\
         (forall x, Glob.mem.[x] = padm m0 (to_uint B) (to_uint p0) SHA3_DS_BYTE (to_uint v_pos) x)).
    + auto => /> &hr hr1 hrk hn0 hn1 hn8 hs hsp hg hp0 hp1 hq0 hq1 hm hlt; have hr := rateP _r hrk.
      have hlt': to_uint v_pos{hr} < _r by move: hlt; rewrite ltc //; smt().
      have /= h1 := W64.to_uint_cmp _sp; have [eB _] := frame_at _sp 240 72 hsp _ => //.
      rewrite uaddc //; first by smt().
      rewrite -/B addr8 ?eB 1:/#; split; first by smt().
      split; first by smt().
      by move=> x; rewrite -eB; apply (padmS _ _ _ _ _ _ _ _ hm) => //; smt().
    auto => /> &hr hrk hr1 hn0 hn1 hn8 hs hsp hg hx hf; have hr := rateP _r hrk.
    have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
    have /= h1 := W64.to_uint_cmp _sp; have [eB _] := frame_at _sp 240 72 hsp _ => //.
    rewrite uaddc //; first by smt().
    rewrite -/B addr8 ?eB 1:/#; split.
    + split; first by smt().
      split; first by smt().
      split; first by smt().
      by move=> x; rewrite storeW8E get_setE /padm /SHA3_DS_BYTE trunc8_of; smt().
    move=> mem safe p hn _ _ _ hq0 hq1 hm; have ->: _r = to_uint p; last by [].
    by move: hn; rewrite ltc //; smt().
  exists* Glob.mem; elim* => m1.
  call (absorb_block_h _s B _r
          (storeW8 m1 (to_uint B + (_r - 1)) (m1.[to_uint B + (_r - 1)] `|` W8.of_int 128))).
  auto => /> &hr hr1 hrk hn0 hn1 hn8 hs hsp hg hp0 hp1 hx hf hm; have hr := rateP _r hrk.
  have /= h1 := W64.to_uint_cmp _sp; have [eB _] := frame_at _sp 240 72 hsp _ => //.
  have er: to_uint (u_sub (W64.of_int _r) W64.one) = _r - 1 by rewrite subc to_uint_small /#.
  have hD: disjN (to_uint _s) 200 (to_uint B) _r by rewrite eB; move: hg; rewrite /geo /disjN /#.
  rewrite -/B er addr8 ?er 1:/# or128_of /loadW8 to_uint_small 1:/# hD /=.
  split; first by move: hg; rewrite /geo /#.
  move=> _ _ _ _ _ mem safe hA hf2 _; split.
  + rewrite hA; congr.
    rewrite -(last_block _ _ _ (storeW8 m1 (to_uint B + (_r - 1)) (m1.[to_uint B + (_r - 1)] `|` W8.of_int
      128))
                (to_uint B) _ _ SHA3_DS_BYTE hrk hx).
    + by rewrite /SHA3_DS_BYTE W8.of_intwE.
    + by move=> i hi; apply pad_top.
    congr; apply lanes_ext => x hx1; apply (pad_out _ _ _ _ _ _ _ _ hm); first by smt().
    by move: hD; rewrite /disjN /#.
  move=> x hx1 hx2 hx3; rewrite hf2 //.
  by rewrite (pad_out _ _ _ _ _ _ _ _ hm) 1,2:/# hf.
(* output *)
seq 2 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ UGhost.safe /\ 240 <= to_uint _sp /\ 0 <= _n /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         mbytes Glob.mem (to_uint _o) _n = KECCAK1600 _r msg SHA3_DS_BYTE _n /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) _n (to_uint _sp - 240)).
+ exists* Glob.mem; elim* => m1.
  while (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         rate_ok _r /\ 0 <= _n <= _r /\ _n %% 8 = 0 /\ UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         v_nl = W64.of_int (_n %/ 8) /\ to_uint v_i <= _n %/ 8 /\
         outb m1 Glob.mem (to_uint _o) (lanes_at m1 (to_uint _s)) (8 * to_uint v_i)); last first.
  + auto => /> &hr hrk hn0 hn1 hn8 hs hsp hg hA hf; have hr := rateP _r hrk.
    rewrite shr_of 1:/# //=; split; first by split; [smt() | apply outb0].
    move=> mem safe i hn _ hi ho; have ei: to_uint i = _n %/ 8 by move: hn; rewrite ltc //; smt().
    have en: 8 * (_n %/ 8) = _n by smt().
    move: ho; rewrite ei en => ho; split.
    + rewrite /KECCAK1600; apply (eq_from_nth W8.zero); first by rewrite size_mkseq size_SQUEEZE1600 // /#.
      move=> j; rewrite size_mkseq => hj; rewrite nth_mkseq 1:/# /= /bat /loadW8 ho ifT 1:/#.
      rewrite nth_SQUEEZE1600 1,2:/# hA /stb; congr; [congr; congr | ]; last by smt().
      by rewrite divz_small 1:/# /= /st_i iter1.
    by move=> x hx1 hx2 hx3; rewrite ho ifF // hf // /#.
  exists* v_i, Glob.mem; elim* => i m2; wp.
  call (store64_le_h (u_lea8 _o (u_mul i (W64.of_int 8))) (loadW64 m2 (u_addr64 _s i)) m2).
  auto => /> &hr hrk hn0 hn1 hn8 hs hsp hg hi ho hlt; have hr := rateP _r hrk.
  have hi': to_uint i < _n %/ 8 by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _o.
  have em := idx8m i _; 1: smt().
  have ho': to_uint _o + _n <= 18446744073709551616 by move: hg; rewrite /geo.
  have hs': to_uint _s + 200 <= 18446744073709551616 by move: hg; rewrite /geo.
  have el: to_uint (u_lea8 _o (u_mul i (W64.of_int 8))) = to_uint _o + 8 * to_uint i by rewrite lea8 em //;
    smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  rewrite el em to_uint_small 1:/# ei (addr64 _s i) 1:modulusE 1:/# 1:/# /=.
  split; first by smt().
  move=> *; split; first by smt().
  rewrite lanes_load 1:/# (outb_lanes _ _ _ _ _ _ ho); first by move: hg; rewrite /geo /disjN /#.
  by apply outbS => // /#.
exists* Glob.mem; elim* => m1; wp; call (state_init_h _s m1).
auto => /> &hr hs hsp hn0 hg ho hf; have [eB eB'] := frame_at _sp 240 72 hsp _ => //.
rewrite eB' frame_back /=; split; first by move: hg; rewrite /geo.
move=> _ mem safe h _; split.
+ rewrite -ho; apply mbytes_ext => x hx; rewrite memset_get // ifF; first by move: hg; rewrite /geo /disjN /#.
  by rewrite h ifF //; move: hg; rewrite /geo /disjN /#.
by move=> x hx1 hx2 hx3; rewrite memset_get // ifF 1:/# h ifF // hf.
qed.

lemma shake128_finalize_ll : islossless USponge.f_shake128_finalize.
proof. by proc; wp; call xof_finalize_ll; auto. qed.

lemma shake256_finalize_ll : islossless USponge.f_shake256_finalize.
proof. by proc; wp; call xof_finalize_ll; auto. qed.

phoare sha3_core_ll (_r _l : int) :
  [ USponge.f_mlkem_sha3_core :
    v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true ] = 1%r.
proof.
proc; wp; call state_init_ll; while (true) (to_sint v_nl - to_sint v_i).
+ by move=> z; wp; call store64_le_ll; auto => /> &hr; rewrite /u_lt => hlt; rewrite (sint_incr _ _ hlt) /#.
wp; call absorb_block_ll; wp; while (true) (to_sint v_rate - to_sint v_pos).
+ by move=> z; auto => /> &hr; rewrite /u_lt => hlt; rewrite (sint_incr _ _ hlt) /#.
wp; call (xof_absorb_ll _r _l); wp; call state_init_ll; auto => /> &hr *.
by split => [p | *]; rewrite /u_lt /#.
qed.

hoare sha3_256_h (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  USponge.f_mlkem_sha3_256 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 32 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 32 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 32 = SHA3_256 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 32 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp; pose S := u_frame (u_sub _sp (W64.of_int 256)) 32.
call (sha3_core_h S _o _d (u_sub _sp (W64.of_int 256)) 32 136 _l (u_zero _m (to_uint S) 200)).
auto => /> &hr hl0 hl1 hs hsp ho hd hd1 hd2; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 256 32 _ _ => //; 1: smt().
have es: to_uint (u_sub _sp (W64.of_int 256)) = to_uint _sp - 256 by rewrite subc /#.
rewrite -/S eS es; split.
+ split; first by rewrite /rate_ok.
  split; first by smt().
  by rewrite /geo; move: hd1 hd2; rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf _; rewrite frame_back /=; split.
+ rewrite h /SHA3_256 /c512_r8 /c1024_r8; congr; apply mbytes_ext => x hx; rewrite zero_get // ifF //.
  by move: hd2; rewrite /disjN /#.
by move=> x hx1 hx2; rewrite hf 1..3:/# zero_get // ifF /#.
qed.

phoare sha3_256_ph (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  [ USponge.f_mlkem_sha3_256 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 32 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 32 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 32 = SHA3_256 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 32 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_len = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true) (sha3_256_h _o _d _sp _l _m) => //.
by proc; wp; call (sha3_core_ll 136 _l); auto => />; rewrite /rate_ok.
qed.

hoare sha3_512_h (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  USponge.f_mlkem_sha3_512 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 64 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 64 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA3_512 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 64 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp; pose S := u_frame (u_sub _sp (W64.of_int 256)) 32.
call (sha3_core_h S _o _d (u_sub _sp (W64.of_int 256)) 64 72 _l (u_zero _m (to_uint S) 200)).
auto => /> &hr hl0 hl1 hs hsp ho hd hd1 hd2; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 256 32 _ _ => //; 1: smt().
have es: to_uint (u_sub _sp (W64.of_int 256)) = to_uint _sp - 256 by rewrite subc /#.
rewrite -/S eS es; split.
+ split; first by rewrite /rate_ok.
  split; first by smt().
  by rewrite /geo; move: hd1 hd2; rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf _; rewrite frame_back /=; split.
+ rewrite h /SHA3_512 /c512_r8 /c1024_r8; congr; apply mbytes_ext => x hx; rewrite zero_get // ifF //.
  by move: hd2; rewrite /disjN /#.
by move=> x hx1 hx2; rewrite hf 1..3:/# zero_get // ifF /#.
qed.

phoare sha3_512_ph (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  [ USponge.f_mlkem_sha3_512 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 64 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 64 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA3_512 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 64 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_len = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true) (sha3_512_h _o _d _sp _l _m) => //.
by proc; wp; call (sha3_core_ll 72 _l); auto => />; rewrite /rate_ok.
qed.


phoare shake256_ph (_o _i _sp : W64.t) (_n _len : int) (_m : global_mem_t) :
  [ USponge.f_shake256 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in = _i /\ v_inlen = W64.of_int _len /\
    0 <= _n < 4294967296 /\ 0 <= _len < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 400 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _i + _len <= W64.modulus /\
    disjN (to_uint _sp - 400) 400 (to_uint _o) _n /\ disjN (to_uint _sp - 400) 400 (to_uint _i) _len
    ==>
    mbytes Glob.mem (to_uint _o) _n = SHAKE256 (mbytes _m (to_uint _i) _len) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 400) 400 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ v_inlen = W64.of_int _len /\
          0 <= _len < 4294967296 ==> true) (shake256_h _o _i _sp _n _len _m) => //.
proc; wp; call (shake256_squeeze_ll _n); call shake256_finalize_ll.
by call (shake256_absorb_ll _len); call shake256_init_ll; auto.
qed.

phoare shake256_2_ph (_o _a _b _sp : W64.t) (_n _la _lb : int) (_m : global_mem_t) :
  [ USponge.f_mlkem_shake256_2 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in1 = _a /\ v_len1 = W64.of_int _la /\
    v_in2 = _b /\ v_len2 = W64.of_int _lb /\
    0 <= _n < 4294967296 /\ 0 <= _la < 4294967296 /\ 0 <= _lb < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 432 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _a + _la <= W64.modulus /\ to_uint _b + _lb <= W64.modulus /\
    disjN (to_uint _sp - 432) 432 (to_uint _o) _n /\ disjN (to_uint _sp - 432) 432 (to_uint _a) _la /\
    disjN (to_uint _sp - 432) 432 (to_uint _b) _lb
    ==>
    mbytes Glob.mem (to_uint _o) _n
      = SHAKE256 (mbytes _m (to_uint _a) _la ++ mbytes _m (to_uint _b) _lb) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 432) 432 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ v_len1 = W64.of_int _la /\
          0 <= _la < 4294967296 /\ v_len2 = W64.of_int _lb /\ 0 <= _lb < 4294967296 ==> true)
       (shake256_2_h _o _a _b _sp _n _la _lb _m) => //.
proc; wp; call shake256_init_ll; call (shake256_squeeze_ll _n); call shake256_finalize_ll.
call (shake256_absorb_ll _lb); call (shake256_absorb_ll _la).
by call shake256_init_ll; auto.
qed.

(* ------------------------------------------------------------------------- *)
(* SHAKE128 calls that change only [F, F+L)                                   *)

phoare init128_fr (_s : W64.t) (_F _L : int) (_m : global_mem_t) :
  [ USponge.f_shake128_init :
    v_s = _s /\ UGhost.safe /\ to_uint _s + 380 <= W64.modulus /\
    inside (to_uint _s) 380 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    absd 168 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem _F _L /\ UGhost.safe ] = 1%r.
proof.
conseq shake128_init_ll (: _ ==> _) => //.
exists* Glob.mem; elim* => m1; conseq (shake128_init_h _s m1) => />.
by move=> &hr hs hb hi hf mem safe _ hf2 _ x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

phoare absorb128_fr (_s _d : W64.t) (_n _F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  [ USponge.f_shake128_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
    absd 168 Glob.mem (to_uint _s) _l /\ to_uint _s + 380 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    inside (to_uint _s) 380 _F _L /\ disjN _F _L (to_uint _d) _n /\ frameN _m Glob.mem _F _L
    ==>
    absd 168 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem _F _L /\ UGhost.safe ] = 1%r.
proof.
conseq (shake128_absorb_ll _n) (: _ ==> _) => //.
exists* Glob.mem; elim* => m1; conseq (shake128_absorb_h _s _d _n _l m1) => />.
+ by move=> &hr _ h0 h1 hs ha hb hdb hi hd hf; move: hi hd; rewrite /inside /disjN /#.
move=> &hr _ h0 h1 hs ha hb hdb hi hd hf mem safe h hf2 _; split.
+ have <- // : mbytes m1 (to_uint v_data{hr}) _n = mbytes _m (to_uint v_data{hr}) _n.
  by apply mbytes_ext => x hx; apply hf; move: hd; rewrite /disjN /#.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

phoare finalize128_fr (_s : W64.t) (_F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  [ USponge.f_shake128_finalize :
    v_s = _s /\ UGhost.safe /\ absd 168 Glob.mem (to_uint _s) _l /\ to_uint _s + 380 <= W64.modulus /\
    inside (to_uint _s) 380 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE128_ABSORB _l) /\
    frameN _m Glob.mem _F _L /\ UGhost.safe ] = 1%r.
proof.
conseq shake128_finalize_ll (: _ ==> _) => //.
exists* Glob.mem; elim* => m1; conseq (shake128_finalize_h _s _l m1) => />.
move=> &hr hs ha hb hi hf mem safe _ _ hf2 _.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

(* the squeezed block as the pair of Spec/Symmetric.ec                        *)
phoare squeezeblock128_ph (_s _o : W64.t) (_A : state) (_m : global_mem_t) :
  [ USponge.f_shake128_squeezeblock :
    v_s = _s /\ v_out = _o /\ Glob.mem = _m /\ UGhost.safe /\
    lanes_at _m (to_uint _s) = keccak_f1600_op _A /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + 168 <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) 168
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE128_SQUEEZEBLOCK _A).`1 /\
    (forall i, 0 <= i < 168 => Glob.mem.[to_uint _o + i] = nth W8.zero (SHAKE128_SQUEEZEBLOCK _A).`2 i) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) 168 /\ UGhost.safe ] = 1%r.
proof.
conseq shake128_squeezeblock_ll (: _ ==> _) => //.
conseq (shake128_squeezeblock_h _s _o _m) => />.
move=> &hr hs hA h1 h2 h3 mem safe hL ho _ _; split; first by rewrite hL hA /st_i iter1.
move=> i hi0 hi1; rewrite ho // hA /squeezestate_i /squeezestate nth_take 1,2:/# state2bytesE /stb.
by rewrite /st_i iter1.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ Sponge_UAGL_Proof.ec ◇
║  kapsam ─ 91388 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3e5ddc6ed6869723eb0badcb85f737f3c442432dcf52720773a2c0571f0cf525d2aa8bc231d3952593c9d102c4db810c34a1f06291ed8f1ddfd0c687b5923a05
║
║  12f5134dce05f3c52aea88c423b53aaf0a41186210039d2c2e3e9de2e04f138b10c998f5926af80c2fc2cc17350cb38cb4d9e71a8f70fe098eb5c75e4ef970a1
║  ad106d0c7fd5b0198912a929bfd6202832bc96f66fb52a023c28e6d0f8b64d43ac38033f5626d7850ed27ae53ba59cf14efd82ab10c59c98c2b2b1d4378cf2d8
║  e3d3b8fd93e9b2e9f0fc81a966b50c0e0082bb14e29f3ff4aef7214d9eb39909d436d732476e0b910f71ef02e7fc859f5bc4b8837595abc86ff6575e6af6402e
║  173a5cdacc611d13f2cd19a0feab572bcf80ff7f27fe9858e19fa7a792010e311c8f60d48ae96d27597007b8098ab5cf419c05bb5db4fc34208f790cf5159c92
║  4b59d4badf3b8688c652e4ee2227fb18031ee3f6e4641eceb3ac71f8005494856454ad9b35ebb330cbd81f29a4e9a7d502e70c1e47b700fc494c778e5a166203
║  54cf9ea8c8bf87b5b4ce5919d568c211a0e3ac39e527a2a221d2838e3783007bbd49046dc99e1b143f1237be8b91ad5595424cdd12e3594fcb308a42a9ccc530
║  5013ef0c2839a0cfa1433474ec67a6442335e93b68c0ff97a3ad9c752250233b45060609613e1467566c4313d027f7ea78aa05c34d7cdb3566c4ed5c8a913b0e
║  91bb633d0e6c1ae5d671f48fe21462c6c39fb70ce9fcf79235cc25af9f7046712398700ac8738f9dcad9da87bf4cb02ba2a799d3d008c40a6c2eeb18faa2ea39
║  4a52f1bc1862bc8098833e23509ae7a540dae43a4891336175b36081b56fe7f991bb0b1012dae01ea19f8b689f2bec38d37d2bfb92296ede7198168826ab59f9
║  942791a1716843a9446354bf55af246ec7fe7f08428e34482b2a616462de1381b33fedf71818d58f793fc15cfb4dac58791678eec0bc968e8bdd39fc81e50b63
║  81a65490ce023869636343fe3b4363f4b913e37a43676f4810847a35256745261082068a677d8a3128d1e05d3cbd7c4b03110c351f55c4dbbc8df33dd3de4cbd
║  205f2483ae96555e489b9381055666f5ade6f5dac570e05e092e3167cffb752d7d7fd43d6535781f15f2587da86d7f6f3b8bbdbc672c67c8e8a907f4e79706a4
║  ee630a0ee0a8efb62659cce2bd0c318accbe6071100ac649f7c3ecfd376a90820a3fed63e70e3e79d5b415e914dca2ca514381168a63ccd745e530ee6d5e2da9
║  aff1e39c18c01e4708beb864769419ff92d6bc028626a6c89155ad97303224879ba075dd8d65b71350fe537246bed89ba388e3788b600b968eb1717608694cf7
║  21907b993fe536ff38b7f3a355838174f81397fc5ca71ec52a514df01eee96a6d005b0e4d4a72e2b567c689ea964ab80a051d42a8fa1e7949ec515edfbcd542e
║  4a1805a4acb33b640eef7c7a8f4553e9cae31bfc7eba32bd5c7a4a2b2287f3c73786548c92d9d8a4cb0742c5f6aa4928a979d6caea6123381ab68d2a20c1624a
║  554e24772c54866246781a681cbbd92f1b756c0fa507fabf72f27eeb6fc29f70a62eb54a7d87d70315d7a9113cf676714834a37ad7078d0a27231a159f2d6ea7
║  55f0200d771ac7be0aa5fbafaaf9a8392bb87ca43bcf85cbe789805e44a87a064ec7d57f39fe0081c34f6c80d212836946b5177a90e332c64efda5f9cb84d935
║  9f35adb0b180425d54c4327d7e65cc612b432211bbcb851237d40ceb38a0ac03dcfa04224a73e2e5ec46a648400bdb2c1c19d5a46cfb6d4c2dfef6dc4b7eeb5f
║  b052f5ccac66920a2a3c883b3135c36e8a08a39f16b9cc4f88ddd366a19d61da48107c2eff66aab23ffff2b9e2eac1f3fbfb5265af4a4cac6a586cca96f1eb9e
║  5c36b5b17aa27e05c62b7fcc201998e9f19c0a5c43ad7714ac483d8f0e28b6b1b3787499028bf423d8c7463f0f9bebd27a7a88f4c9719e44aae0c2fe4656286f
║  489cb2e3db703e9360866c9a1156aa2fe1b29419e47ff6d744541eb0b29a91b6a80498b0e6a9a6a8bdb81518ad440d288c62807e91bb66a93a022b76c0f031c6
║  1323230ec74163b662d5d4bf94f21aaa4ecea527fc98fd2c58c2343165a0886c6feeb39735c443b54c144c086c83493d6bac2062fd4eb7299c002307d721d462
║  c2c4b6344158e76f0c172a68124c746a92e2c4847509eb1869e2ba272ca99075fbaad3a9ed53128bbb961c23c3a7df5718407079bb98b6546f74851a9f88f1b7
║  2730db65242f41012c7936237bdc2faa5250bb920e159e03adf1146b0480744368b39adb4d13f9dfe6c31e8b12f2ea055f2fbe13e3f2a4798c12ef900be7fb49
║  8d56eb1a3ec35b3aca716e6bc906854730651df5d6a5f9cf9e181b4d5152bd3fea7f515ef6bcd2bd8a748e328105a40effd1712d5958c2302e35936351aaed3b
║  543a6e5e7727534adf28c3302c1c3ae4146952e787f85d7b7c4319b0c233131522b108a0a178ca37977002ab5545c7b590710684003cb636cb75d7890abd4dba
║  a743bc730320dedb89214d355ee514767737b7e5b808095074e37b9b34a749894c492e74a86c646a3deca00eaeb1916ef0a861fd742d128338cf8db90ff920c2
║  74fbed67e7df308c58171974c608550615886dacf899691ad479247681c6c6784549c84e80c51fb3c6bac7522fd3e148e7195c59c979d3b31a2eab0d3b1031c1
║  a17790728a52dbcb9d4095c32163f4194a17616965894bd32f924240f7c8ac8648b1f20e60842bae8b8a4f120e7f24a73a30998e6fbdc10da20ee5e9d5c7835b
║  1a9f1e5df368b0b3e1f8ea3ad42bbd8d9f94394466c4dc65d085c41b9278d72ebde2c4b013fda040ac843bbb349053ffb126321877e95d4d29658eaa43949f18
║  4aa610ab4a51a60f0d1b924facc40b68d830c64b5d76723d9e27099ca375f7cefaf259707e28b919df113d391c7861692b1f7d3c18511b111118f0d75f19173c
║  256e92739abc06bfe8f3661216cf7ec604fb1b76d8dbf0d8f6d921e64cf0171b3d7a50fcc9e0699d141fea69521f2b6c91b16f5842b72aa42bfca533aa389a4c
║  759fafe0f315fbd344b5857c45b72c3d08415f3a5c7cd25441774a287aa9680c8d8775ccd11f87cbfbe0c6b4db4186a2cb52237621c932e54602ad679c3fcacb
║  4f54cde2014b6e454d5bae75d82c9ba64c50038e60b3a9c78faed89d2df0a273b03968698d512c055e9ca9efa0ed53148220ab0308f2312092c61f86f8def8b5
║  7cad0bf8fce280eb8f556eb133fb16b73739f340737487c81d9a9ffa7cb9f79c462d21bebb1670a0e0ef211e870a51ad4f5ec74587347c066838f18c7e759538
║  246eebaf95591ada44dbb2b9519ccda43680bd1be904b436dbe1065af977ed8467804c727081f0fb87598587e0417da89c3e0163808d1990e6c4ec6a410889a9
║  07d7f05801f8a951bcded1bc01b02c2bde566ace125294412af066372ce5097aa9916ae9574f97e66c1d4a7d4dae3fc2a93b3e419691c192c0ee1d0e3ff0b44a
║  b8073f6961f1240d3a72a77fa7bfc59e01c51751c79a2721b81ce1144cdee22cd93737a4c95694a458b3eee5e433c0fde0a169172dcd620bccfa68273e93d2f4
║  d6e3a005cd85cf5d7091bee19bf4af695ede9e34aac91c26e0dceecc1e342658eca964210bc328bef64c52142c1a79fb0a4309c661cbf9eaf2d3343db8aa122b
║  84947ae952156cc8b124dd3dc12c8a745811435448453d457b9821702321d2f0cb5f775b87c6f5683eeff75f37e080691fa0bd73c0c03d91facf4a89581911d9
║  e5098f8a03aa7c179976fb0b0d5fb04e23e744a318e77096dcf876f76d19de7a56cdcc11d155ce818051ce550b07647b4ebbbe694e751d5a8cb5e59149661e53
║  4c9bf78ab5f97b0ad6bcf6c3f251da15500db1acdc3139dce266160ff3d81959dbca9936e035ebf853654d2fef5da9f8b4c7326ab29026548c7245f2c404b983
║  930d46444c0eac884f14df8cc50b836769899ecf2f0302ddd9f21edd6223ef9416140cb0e67e5c76db56a140b307288bb3866a38d0036e67da1489faeb0c6965
║  5ff0d89cf3d15f7a86f6904d1cd79b3c79fdf1cdf88b9937fec294adcb438c46cf1b0f9805fe22e1880a80f048c763c627cfcd32b2fbd37833f28040438524cd
║  f419c73466cd104af658dfdfaed0f5b0917a04daf20ce2c16904008ebba6b5fbeda443825ed3e5ebbd2026971286b151e4c6c2067a40d62c9db71379acce0c15
║  88416949469e79cd78a9c648e72b8a340b70d9a008084e1ed277768acb858bb32ece9961fefdebdd82f5cca97da762e5c966234982eccb187ae494d2c77e061a
║  bf61cabfc98be32ddafec77c43e7c71430adcf8540edcfc4da1d0dc069648fcdc3c8a664f8babe6f48f2bba542a22ab71a838be0c897b2daf478d70e4330e90f
║  842c29e3ed8c793551c9d523cae706d6fe0d0c4360f76d62321fc181f5876dd95b5da442775a48e8614d9599293c81fddd37a2a091c3b957f58b2701af0f293f
║  896ed6e8909cbe4ca6848531a3048fc43060a2df25443dc3a4c3306ce847d061492093cbbf32d50ee00ec32b5d44b05b4a12ea045385b1a9c03bedb68b8f3b4a
║  333c2139794e13e90cfa8eeaf1ce1692b64f4173cb27990335ea54f6af52e10ce5a354322d80b9b13ec11eb77c20d05c482b93ed697491182f3395ef9ba26407
║  65a38f2d87ee3b4096b53491b75add5df8517a883e9f82c70a7cf7981ac36d22ea0b3cf40c81dc0fee854fba919721ef486dd452295f7c484b47c331b7400141
║  93f05b4fb7459330b44153c8ded4e17445b762fa71b42666f174cffdde7657b0b8062c3326031171fd114cbdc9037c29b1130c24794a32acfdd749f4c1f70c16
║  fff81962f4eef3a155a605a579ebe5d99b2b2221492965dfa8b89f9f5faed3ab9865cf37446d8432c3dbff3d80dd16a3eb0ca9cf9c85e5c75b0a4ff22efb514f
║  88390afc736437fb23b61bb43455af1809228bddd0437c5e8509bf8031cc9b1522c1648a3003fc9f7d08640d6bf51616ce1cf581532ea6ef83f4f5eceb50056b
║  4c9220e06b77ccf4ff7bfc8b8b97f1beda9a92e7162eaf0f5d3c977767de3fc9d044e258c646baf8352b6a6129ddd2aab48b50c79ada5a3dcbd31cfc703f775a
║  021359ff7631b78f680fb59dabeb882b2d0adae7174204b539c6d44bd6b8c257f3f5c0528c79d001e8d9727d7a83e8892b93d55f1160d7e55b0ce4f71a696146
║  31008eed9c812b868c324246d7a9be46564e4972ff8e95cb1e17a3e7a6bd0af18b739076672b85aa1e85ebcd4e57800bfa4ecccd6d033f461424040cb31ca8d0
║  7b9c9ad8356290adad02ab94048672b7ad6c5a4c911ce35280a60ddfa20a589234c94dd93e67fe652e1eb2b7bc501fb5d9e6da0096d4e06a58a444b228bb892c
║  8ca4f11aef9847895d0d85def004d264e14cf4bc6678256bce455a653abf637d44f40931a9fdbab8514ac1c42f5de7b1a8eac1329270d01d67b713fc52279545
║  5bb0d55c17561b3677c093a7ef70f39fec297fe21375c694c444a0b8e5bd3e38a7d613b3cdf116d68d62b1ca78ea3ec25130bd5ae7e03394e8289c03031f0ca9
║  0222720b4f07d8a985b3cc08ec730d92dca49fd9bb91a35aab512dd979f7cb5229cc3d221e148b86fac8b5d49f35575978a8d038f0105e89f6a045f47812b09e
║  0ac4d3cad5fcdd4eaca10c7e91740b9e3733f96f66eab8e209e69aebdee9e4514b263f6a9ffc71fe2389a0c10cef3e1f9ff2f02464aa01bc506632ec1459e5df
║  3f25f65ccb34f2378ea26848426bed082a2ab2fd4c2d8e7f1c05a1478141de821e6fe2dfe55bf478850a79eb20c8fca34710830b47198643cfc40bb70ef1d061
║  a5a071ab7a0d2a310b99230dd663167b73960dd60bdd65e4814977acc0ef0285d4988798fa6cf9fd11d3bb14176636e7b73396fbf847ea302759e5f1b6824f34
║  b416dda8d1317c156545d86ce285fa883f167a9d0c2ab679176f4d99827a0f2cb2000d994675f692b4604dc1947fb7f5ac0851fa76806016e3cd8882f55b5f7d
║  a9a1d09150e3c0fad5a6958b87087f25690385c59228698b5951b933fb8f707544a16ea2b8b9fadbb7347aed31cd9d6832ac8df00578df6719d01227e9c405ae
║  58a37f0dfb928b357ef427c0e261133ff12f7e811168856a4cc622cc5bb770ca27c79b2717b16673fb183c98c541c7a57ff9027491e7584d1eed8b07829d600d
║  bb2f086ae84b35cfa17ab5189daf8ad21890625f05fc8aeb04372ec263973dff42fe99b062f125104eeb50246247560976eb0e6c2c887d77c7401c5ca5d89ab2
║  d433e4be55f2e07d84ef71b3b35152125dd4b5270e7041fbf233725ec9af6d6dbe5dc384b2600ab2a393aad1e69488bec039c19a6f638dd26b434aea3b6b16cb
║  b317e31e0f56f3c76785e96310d8a3a5c1ec0016049b76c2afc5b85e5ad440b09f7c1c5a4258efcf885907b1d4b206a4b5d482eb05f45a7e641afc7d8b56717d
║  65c5cee624296b77bec5d3dce4f8fc01083066b4d4ecf8344e54557cfa0218313e546b8693a3a7173660770004304ebde71e4a67acb1d1fc0000000000000000
║  0000000000000000000000040f171d272b3138
╚═══ 1 ═══╝
*)
