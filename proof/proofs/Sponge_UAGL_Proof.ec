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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c3e40ac44fae4b646e058b9c845a609f27c0cc0066c9fa7b202c9d0d37c1126af0f108e46f79ed815459a261300bbfede113b99b17ca647cbe49d914d4aba705
║
║  e7d1cf0a2cd385f99e7d7e7b62cec6a535cfd5223b0366c2768abc16493b15a9fc839c965480e4f3c4a84c438ee0adab98ab0d6508044f0eddff0d3ae0b2a1f1
║  e609134729601d36ec3a3f152349c6a8f8d199102be51485395d8f24b10945cd343b06ac8a2fa04fdebf9a6fa21718c1e75c796d1b23f3e6b520bf7ab4e98814
║  c66fa9ef1b2f9adf09f2d6a9fb4db60ae531227d7498a476ce9ada7f74dc903b979ee888d2898f04ab2298e94d846d3fc5d91091e1725faa9173879a1d3cfb6a
║  da637523b4f2b119f56947a4fec3553470859ac9da78db46ff9da9b684ae7fa4fbe1a43f702df965b6d321328242734b89c7f5cc80adc3b9a86bbd23f0363147
║  371ef75f3ef683061a55fba716fab401ec222702f1d362834a6846b436451ebd9cc9c9f8257485944133ffe5c24b13f660b9ea53d64800f800ace76bf1ca7f28
║  04978465d26142653a8dd6caf068c31bdf4dc791fc00396cf0729b383e973dfc8db93425c63202a6c08c9c4366c91c2cd1a3eac65c8113c6a9d86ff76ed1a916
║  155f8046c62d72ff45efb707aa13678a6c3fa3b29460b2ff66d0bb51ff480a09e3be04d00f34114ab26e7576b872068090bd7569eaac7b8cbe92cb8bf9bb49aa
║  602368c579518d32e29a61838ada857889d2503d8e90f2770cf05d50587a695db9347f2034b062cf9de9d6c8cfce24e4f179b1622142cc31d0d2694c9ecac165
║  d63a6a7324a04b155f9d35b2ee08b83212be28c42546fc6bc35c06510a13e51ee8d1a12f40f68b2faff1eeeae9f599fea0a1a761ed0f743348c81889b7bcc294
║  e26165b763d5620824ce9d175610619d84793185a3abbd48f9b294a38674c4d6107baea741e4cfbd3b7da098fd04d82df0322244a38e97080383adcbdc0a6b90
║  d5000e8e46beeb5792b5e7454c18bff9079b1c32a38e23a034614cd7143e5577c76b0be88acb2d2818ef73a10f13b33cb97599c540b04ff90a8af64cda3a1613
║  967855b16e57b2a7b9b4c3bd0ac4db5116a01e01caa63128c5e7bc757ab6a58594a8ac6d2f85a6c95ff2679ac502fa928c41697931197a52d17e414fca0b148b
║  cb576d0bb5a320a4ad550a842429ffe95cde7bde4cf5c37fb0f17d602594818a70fd0a541d83c2571203fa159c2c123e1b5aad9a1505af091cb1827ed94579e3
║  b0a4650ff9b7ce39280b098c5bcbab6c6ac0c49752fd1195366b5a3047fcd4be1c92cc6bd5c973e4f878fefb8e173f43052248a6899847999aa2dfc85eb96ab4
║  b369f4d2c1cac3b9bc86d00d73a75d72335b2c4ff37ee78d14884dedad386a311360538cb68b78717a824bbf3bea56c18383a5ea69b2da83bc3af7cf3278ff3d
║  181f5259013a7189c5611ff9003ed6c935e3d3949f8ff99f4dd5578a47a52fad13e2371b4b1da88b06349c1a2d9149c22053b22b7aebfa0aaa70a5ba04658e77
║  6d1da7e311c74fe759521a2a9128b8ca9ab92224afd61431a70c5ee2b93af6cc88e5f25fd50efd8dfcf2ac3d4132b2a22cd7591bed19c0b14569ed1e19fce168
║  fe3e7407f239808b2dcdfaa96cc3891e72e783a65adadaf99d75bbbd387ad87c67d740f3e7521046c06e1b481d400db854ecf7321d39293308aa0c87525ca201
║  e0b646b61db3211415c7bed0e7d75dd10c6628403713cb91b98faee57d4a5cde31ec846fd369db4e304595ccb33a6ff4889e06ee9aa247cc5b2c760c91ef489d
║  3efbb18286fc1fee3d7556f0eac16c1013e9d459a65bac52d4eb9983ed0e3bc5e7a47190ff80f87b09f6e1d42e03dfe11d351d4fb3f2efb3984e0d76a73f09d7
║  e53216d14b276be68e21d0414060adeaba8218edc52e85545507d17ad5369de3b08139b78549ae8220b9b64a6ad442ad6b558a423016cfdf16e99c54629f0adb
║  28f2a8c934209007f992cee4eb4a8fa74d061d137683c6f7ad5b47f59238695e9e626e935ddbe11f5e6eb9be82387a25d72ddce1dc19a706c88632644c87481c
║  72253b2f497535f22376fcf6aebf1db98b95684e485906f6291bd37340ac35f3f46df2615a63a9d19d83dbc1986b1e247cd69ff5879dda6f758c55b5f7e8d71d
║  ceada9d73a27fac51a3e7043dd6a456669b0f5405ed51d1270aaad7d3853026e0cd7966a6408a1d09cc4bba07c5740c7407c5944b79f8d7cd6c87411ed51f572
║  e00c98c0c92d818af358b8b887dac8fe3995dbc7e6dcc911498bd8c6cd94a6f545ac22e97bf5c0f4215cc701cc19426b2a9980566163336f0550923cfcc2647e
║  13ac6bdba6291e4dbc391fad9538cefefdb1ca01ca6af85eb97c48f45b548ab3fc046534e5ae2b6717200ed460ae14d48201d17d8f9ece9a5e748d8c37875608
║  77bb545e5face2094307d997eca27c2f14ffa2a858755133b59b430dd66caf3b27e8df27d800cd39aaf190c5da899b916b7ca0eb256e57eecc73645f92048541
║  cc55d85cd9f306feca0c421071d969f0eec4d9089b6aeec8ac0aed17085f4ffcc1524c881bfcc47da25ea7f1d26eabbc5664118304ab3669134510182de2a631
║  a25adae9bff21a21659c658fbb1ce6b1a724d65b996504f6a69b2daf85d07a4489b3cfa7af7d91dce009948fa264063161b1a1bedcd6682a612f01653dc3cbe3
║  f28e88e65127b96da24de96936bad342a5e317cd855b557ed019afc5497e7e3730fa2d5ab3836e39a76bae59076d360b7172efaadc8eb1cc544d46e4036336a1
║  97d0501891b62e96734f0bd9edfbaf2e7a903784f4281d04837265f3dc572c52a54adfa8d3c5971e16385a217b788ff273b03e6ca11fa388a59c4ff943d9d08f
║  6274bb232ad20ccaf59eb00e0e7f947bbdaf8338ed933dcac4ce992e3caf09a8445d4916a83cbefbecb69a0509cff424e7b482706bb2394d450fa8fa957b0103
║  7c5b97f621d944745ca1240456e2497781cb5be05316144b122bf5a1bc09638fd92bd9b754b53e46e599e2c7d356872b1d16bf6df9d75d549869e8108643d5e0
║  04c22c01057d6874faf491264a8487ab21299008092f380baecb8ffd5c34e899a0083aad357da9330d2b45f79c936129e675ccc788578f302f825efff1f14b1e
║  3d9c2d88cd9e05b463f80cb3297279c813f17f3ab3156d1efc48d7668ff30baa23957c90333344354f5a91cda908e551e36a3e9f330b41637e02dc2e432135cf
║  f20181bab43f8a0508eaf28f033607450a7c09c43483652b96d9bfdcd90f266dd09eb1aa63b35b59819f1151055851cb91bb686588642175e8ea4970b7d65579
║  02f16cdae066d63554828b13f6aaf5e4f4a51e0c01d5e453709febb314bd369f9a0d6fa1444ad2f6ca43383358faf75e06c6acceb2a14c52a6b7b713c24ffcdd
║  e2a256225467438851e9aed1001e9a3d512acec51b0cee45e55c31b8af697d87326681c5e06240d4e63c5b110e9bea9cae10dc9e09645362090393178d65d51a
║  f988011b1df3c192b7d51dc841c408e7e620265b74a4d62d5b42ec324aae7ddc762e49869344eee7da58cacce8c3db67689ec753a978bc8fb6df851c64879d28
║  7620dfa090969f69e81733737de530e1206e353ce637c7afd256e07389025899c4dd88d52d1a99a66a32440ae4c9444550b9c751f9b26bf02db545ba7e8e61b5
║  60a1005d53d1d34784c6df21eca134458867099103779536d2d2fa2590e7ef964f0d1b417d2fe9852b6a51396f4e5e9bf209aa60871c607c18b9a01bed47105a
║  43b9c48096cc6dd580d42c160b68ac533e77d17694d55a13411de4dc503092a0d00e603010fa7ae0f1e69d216e31c6f908ae746d4c7d9bd835fe0430bd2752d7
║  1ac6a5b07acb495a3d1ec1798c915f4544424b5b57f3069099c5e3c683fcfe9ee08d030bec9f16bb39d213c95abe9050b079ce48f17a68fbaa859301c0250028
║  8c58f5c3d1c42966f17019df1bb78a4d639a6ce94fd8892216ca5ff11f4f412a3f12ebaa12f1db2fa74858f8a790874d27134f8aee9911dbec70efda3e19b1b2
║  fa0b29938dc6e4d11a173a7f3cd94d7d3b5e22d6bc56f7645bbe04da85657b4cda915eea744a4676cfdb82c8a78af4c5308df137b520fc9548b13d0ca7b5173f
║  076478774d9a9914b0262d186e2a808f34bb49576fcee3c1f7329ec063e08afa59f773d079fba5cadd8d9171ce61f9d0b4057d5a2d6a618336c5a2481ab92b19
║  a676ab8a8957352bb78fbbbf58926ede9577b1a827546e7cbea89db0916abc8d4ed27fe774350511520a1deb14042af75d4d6947220c8f83189c8a50d33dd638
║  b0036403f73c595849af008ee7e7e22366eac7361b7d78c8d156fe3be521e6609e69e503d676884dd6c92cba646af1d74c02c20f977460549471e0ccf0c09fe7
║  ba052bc3e8afc2d429d0d959879638259291fe36a6d1d3e6736fe5a71db0873e55e9a35f49a24359b454f1f3c0113f92229ced25a39505a6c1b2098e7d1efddb
║  119c3911e710a082b8ff05355353d1d555f62773d48b53f774105cd431ff28318401fd8898e85465ae55da41b25b242a3c3eddc958bee81ab4b215db9626ca75
║  1dee08f7a6b75d361a88c889c24f7ccb788e1206da36b7406a79af0762fd14262b0b4e044cee4dbb4734066fe19551083b1d036d00e9640c00e904081f148089
║  6eea63a2ab2f6d270403d50a9140f775e2b37d37c0024ec0d6baca84f85292a4130ddb2780a17b9ab51e7f36a548cb6c28a6e1ff4a8217d6180a6c45974fe002
║  4cdc945e1a9f527d09d15ee8a4abcdd9a0ad12b2ae8484e8ba7842d0749724362807052206fc132aee0959b4d89d06e796c0a61b3fc6fee919f97de629d742bd
║  4d12366a6b68dad29767b6779bacb62d1bf36023c02f4b71c0518c33d6363607da1123e4b22f00323cce02f7ed9f6c6b454e86d992bdf1ae5141fc1ecbc6cf5b
║  cffa5d0408c3541caa93ebc6ee90f839f9e88ce9d862149261ab824473a74832da4fa2d48d46a8fe0b6325443fcbed5b26a3f7b220c383a83e6d9985f091c3e0
║  bd6fcdb5b421be208aa6667eb314745335dbcc090278a29175d5db95fc52124d4acf8713b9b801babf1dc25468a970d9c5f349b56c20a6235993a5ad6322b231
║  e594314ffa9530f820b5d56bbd875542d25bbebeb54dc981de09e9167b1cce9ec8e7060cf3d9cdabad77937ff9e2e3a6b3805b779c681e5fdbef8d1bbd25943f
║  e3aebeebb3b786bf8592a9b0307c3f7d4534b4c542800ad543df793249ce9836b8f7097826dbb14039b31baf85da30a24fcd141604a418c35510bc817725c8d5
║  bf82b1e7b9055903cfacd3ebe8d2db3f31bb922f8a30e0d99d923f14ced62bf29311da60221ed133d9abbc7ba5622f0c9a4b58e288a312e980a387388aa2b0fd
║  3aed89f26ce37f33468da2bfbdff33f0d5e20092b378409362bdcec99209f5356883722e4546b93230f228209085b07c7b676590af510b5d826a2b52ddb0396b
║  afa12b64391c9e9313115783f6d78ce867fe53eee24c3e2a6a149a4a03667f1ccd5559537231cc19cc16985358a6c27d8d3576486b2103cb9c637e21889e5614
║  7b4c1775a7fd9ffed68009167d1f99eee191a8b2dfcb54b57e030c69d72b7abd5a6ad67f272598897986ac21bafc2990c0330eb44698633146ec30b47bf17e2f
║  ceb8eeb1084c5670a1635f9b7b39d02a2e25f42de98160c92739455681784523de0b4b094416c244b8e712dc8dc0e3c2c3425784b22e0d1adbee24e756183834
║  1c32623861cb4926be1d2d7d02843e358f2acb1045a998a69fbf1d357183645b474d99d8c80bb1c8b55bdee5cfbb2f03f2be2a927a4ab9d7f829ba8390a571dd
║  8b47a357877f2bece7c7fff0c953aeb86633897e7f797a763f7aebbc4af6009d89661eeebb05caf3880ddfe0b7818bcdf5ec17cebd354f11d5b795882ccdb3d8
║  7196b67530012b5d2fbf448b224bace0ca3bee959acc9e6849b5a8775b7e967cf4789156c305dbe1c2b063d392c98fc8846779be9957aa20417db564f19188e7
║  05c6561b1faa00147dbfe48d0e64a063af7fb116fe5ef1fb9693994d0eca650a355f067e743ccf6d615d90d0dab0a0767754be5fceebd7ddeb982dcb04101e3b
║  60d0b164fbaf1cdfcbc758aaf3168be3c8ef901e6da933bfc29bc6389314ddafa5b51af40f93e21a8fd406fb450382358e26be2eadd4f3b018d9016d51b20986
║  b2d22642887e58377fbec8982d66f0991cc42e5e400a16b418b2704cb60d65bb36d5f4645a32beab72403ec0e9b1159416692cb922ce98d8256a7b356152f647
║  5068fa87668398dd86cbd0c89d907d52b9f97827732ef3411accb3d37eb2acce92a9da00c963d16f8ec2c79185129a4928f8147f42d50130be98783854e46db9
║  9e733ea1f260460237c58d39ec37bbccd4f30cb36f20b82b5f41eff7892598d91420e949262dbe871d3c52f3195922549df3386b7210adcd5f8513979f3c5a30
║  1e3b5375848b94f83a5569788191d32b72a8ad151c272e373d4254a362646b97b9bec2d0f25dbf36495e6d7d88a34e5a89a4abe0fe0000000000000000000000
║  0000000000000000000000080f131c25272e35
╚═══ 1 ═══╝
*)
