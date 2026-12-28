(*
UAGL ─ MldsaStream_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The SHAKE streams of ML-DSA sampling: stream128_init and stream256_init of
   ML-DSA-87 and ML-DSA-65, and single squeezed blocks.

   xb r A n       byte n of the output stream of the absorbed state A, rate r
   sqb, sqb128    a squeezed block holds the next r bytes of the stream
   stream*        the state after init, absorb(seed), absorb(nonce), finalize   *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array25.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib Sponge_UAGL Keccakf1600_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL.

(* ------------------------------------------------------------------------- *)
(* The output stream                                                          *)

op xb (r : int) (A : state) (n : int) : W8.t = stb (st_i A (n %/ r + 1)) (n %% r).

lemma nth_sq r A len k : 0 < r <= 200 => 0 <= k < len => nth witness (SQUEEZE1600 r len A) k = xb r A k.
proof.
move=> hr hk; rewrite (nth_change_dfl W8.zero) 1:size_SQUEEZE1600 1..3:/#.
by rewrite nth_SQUEEZE1600.
qed.

lemma nth_shake128 m n k : 0 <= k < n => nth witness (SHAKE128 m n) k = xb 168 (SHAKE128_ABSORB m) k.
proof. by move=> hk; rewrite /SHAKE128 /KECCAK1600 nth_sq. qed.

lemma nth_shake256 m n k : 0 <= k < n => nth witness (SHAKE256 m n) k = xb 136 (SHAKE256_ABSORB m) k.
proof. by move=> hk; rewrite /SHAKE256 /KECCAK1600 nth_sq. qed.

lemma xb_blk r A k i : 0 < r => 0 <= k => 0 <= i < r => xb r A (r * k + i) = stb (st_i A (k + 1)) i.
proof.
move=> hr hk hi; rewrite /xb (mulzC r) divzMDl 1:/# modzMDl.
by rewrite divz_small 1:/# modz_small 1:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* One squeezed block: block k at o                                           *)

lemma st_iS A k : 0 <= k => keccak_f1600_op (st_i A k) = st_i A (k + 1).
proof. by move=> hk; rewrite /st_i iterS. qed.

hoare sqb_h (_s _o : W64.t) (_r _k : int) (_A : state) (_m : global_mem_t) :
  USponge.f_keccak_squeeze_block :
    v_s = _s /\ v_out = _o /\ v_rate = W64.of_int _r /\ rate_ok _r /\ 0 <= _k /\ Glob.mem = _m /\ UGhost.safe /\
    lanes_at _m (to_uint _s) = st_i _A (_k + 1) /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) _r
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i _A (_k + 2) /\
    (forall i, 0 <= i < _r => bat Glob.mem (to_uint _o) i = xb _r _A (_r * _k + i)) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) _r /\ UGhost.safe.
proof.
conseq (squeeze_block_h _s _o _r _m) => // &hr |> hre hrk hk hs hA hb hbo hd mem safe hL ho hf _.
have hr' := rateP _ hrk; split; first by rewrite hL hA st_iS 1:/#.
by move=> i hi0 hi1; rewrite /bat /loadW8 ho // hA xb_blk // /#.
qed.

hoare sqb128_h (_s _o : W64.t) (_k : int) (_A : state) (_m : global_mem_t) :
  USponge.f_shake128_squeezeblock :
    v_s = _s /\ v_out = _o /\ 0 <= _k /\ Glob.mem = _m /\ UGhost.safe /\
    lanes_at _m (to_uint _s) = st_i _A (_k + 1) /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + 168 <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) 168
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i _A (_k + 2) /\
    (forall i, 0 <= i < 168 => bat Glob.mem (to_uint _o) i = xb 168 _A (168 * _k + i)) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) 168 /\ UGhost.safe.
proof. by proc; call (sqb_h _s _o 168 _k _A _m); auto => /> *; rewrite /rate_ok. qed.

phoare sqb_ph (_s _o : W64.t) (_r _k : int) (_A : state) (_m : global_mem_t) :
  [ USponge.f_keccak_squeeze_block :
    v_s = _s /\ v_out = _o /\ v_rate = W64.of_int _r /\ rate_ok _r /\ 0 <= _k /\ Glob.mem = _m /\ UGhost.safe /\
    lanes_at _m (to_uint _s) = st_i _A (_k + 1) /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) _r
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i _A (_k + 2) /\
    (forall i, 0 <= i < _r => bat Glob.mem (to_uint _o) i = xb _r _A (_r * _k + i)) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) _r /\ UGhost.safe ] = 1%r.
proof. by conseq squeeze_block_ll (sqb_h _s _o _r _k _A _m). qed.

phoare sqb128_ph (_s _o : W64.t) (_k : int) (_A : state) (_m : global_mem_t) :
  [ USponge.f_shake128_squeezeblock :
    v_s = _s /\ v_out = _o /\ 0 <= _k /\ Glob.mem = _m /\ UGhost.safe /\
    lanes_at _m (to_uint _s) = st_i _A (_k + 1) /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + 168 <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) 168
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i _A (_k + 2) /\
    (forall i, 0 <= i < 168 => bat Glob.mem (to_uint _o) i = xb 168 _A (168 * _k + i)) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) 168 /\ UGhost.safe ] = 1%r.
proof. by conseq shake128_squeezeblock_ll (sqb128_h _s _o _k _A _m). qed.

(* ------------------------------------------------------------------------- *)
(* The absorbed bytes depend on the state only                                *)

lemma absd_ext r m m' s l : 0 < r <= 176 => absd r m s l => (forall x, s <= x < s + 380 => m'.[x] = m.[x]) =>
  absd r m' s l.
proof.
move=> hr; rewrite /absd => h hf.
rewrite (lanes_ext m m') 1:/# (loadW32_ext m' m) 1:/#.
by apply (xof_ext _ _ _ _ _ _ h) => i hi; rewrite /bat /loadW8 hf /#.
qed.

op nonce2 (n : int) : W8.t list = [W8.of_int n; W8.of_int (n %/ 256)].

lemma nonce_bytes (n : int) : 0 <= n < 65536 =>
     u_trunc8 (u_and (W64.of_int n) (W64.of_int 255)) = W8.of_int n
  /\ u_trunc8 (u_and (u_shr (W64.of_int n) (W64.of_int 8)) (W64.of_int 255)) = W8.of_int (n %/ 256).
proof.
move=> hn; have h1 := and_of n 8 _ _ => //; 1: smt().
have h2 := and_of (n %/ 256) 8 _ _ => //; 1: smt().
have e := shr_of n 8 _ _ => //; 1: smt().
move: h1 h2 e => /= -> h2 ->; rewrite h2 !trunc8_of.
by split; rewrite -W8.of_int_mod /= ?modz_mod W8.of_int_mod.
qed.

(* ------------------------------------------------------------------------- *)
(* stream128_init, stream256_init                                             *)

hoare stream128_87_h (_s _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  UMldsa87Gen.f_stream128_init :
    v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n)) 1 /\
    fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536 /\
         absd 168 Glob.mem (to_uint _s) [] /\ fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48).
+ ecall (shake128_init_h _s Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 mem safe _ hf _.
  have e := frame_o _sp 48 24 hsp _ => //.
  by move=> x hx1 hx2; rewrite hf // zero_get // ifF // e /#.
seq 2 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_nonce = W64.of_int _n /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536 /\
         absd 168 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) 32) /\ fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48).
+ ecall (shake128_absorb_h _s _d 32 [] Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 ha hf.
  split; first by move: h2; rewrite /disjN /#.
  move=> _ mem safe ha2 hf2 _; split; last by move=> x hx1 hx2; rewrite hf2 // hf.
  have <- // : mbytes Glob.mem{hr} (to_uint _d) 32 = mbytes _m (to_uint _d) 32.
  by apply mbytes_ext => x hx; apply hf; move: h2 h3; rewrite /disjN /#.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536 /\
         absd 168 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) 32) /\ fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48 /\
         mbytes Glob.mem (to_uint (u_frame (u_sub _sp (W64.of_int 48)) 24)) 2 = nonce2 _n).
+ auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 ha hf.
  have [e _] := frame_at _sp 48 24 hsp _ => //; have [-> ->] := nonce_bytes _n _ => //.
  have h0 := W64.to_uint_cmp _sp.
  have a0: u_addr8 (u_frame (u_sub _sp (W64.of_int 48)) 24) W64.zero = to_uint _sp - 48 + 24 by rewrite addr8 e /=; smt(modulusE).
  have a1: u_addr8 (u_frame (u_sub _sp (W64.of_int 48)) 24) W64.one = to_uint _sp - 48 + 24 + 1 by rewrite addr8 e /=; smt(modulusE).
  rewrite a0 a1.
  split; first by apply (absd_ext _ _ _ _ _ _ ha) => // x hx; rewrite !storeW8E !get_setE !ifF //; move: h1; rewrite /disjN /#.
  split; first by move=> x hx1 hx2; rewrite !storeW8E !get_setE !ifF 1,2:/# hf.
  by rewrite /mbytes /mkseq -iotaredE /= /nonce2 /bat /loadW8 !storeW8E !get_setE /= e; smt().
wp; ecall (shake128_finalize_h _s (mbytes _m (to_uint _d) 32 ++ nonce2 _n) Glob.mem).
ecall (shake128_absorb_h _s (u_lea8 (u_frame (u_sub _sp (W64.of_int 48)) 24) W64.zero) 2 (mbytes _m (to_uint _d) 32) Glob.mem).
auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 ha hf hb.
have [e e1] := frame_at _sp 48 24 hsp _ => //; have h0 := W64.to_uint_cmp _sp; rewrite e1.
split; first by move: h0 h1; rewrite modulusE /disjN /#.
move=> _ _ mem safe; rewrite -e hb => h hf2 _; split => // _ mem2 safe2 hL _ hf3 _.
split; first by rewrite hL /st_i iter1.
split; first by move=> x hx1 hx2; rewrite hf3 // hf2 // hf.
by rewrite frame_back.
qed.

hoare stream256_87_h (_s _d _sp : W64.t) (_l _n : int) (_m : global_mem_t) :
  UMldsa87Gen.f_stream256_init :
    v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ v_seedlen = W64.of_int _l /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i (SHAKE256_ABSORB (mbytes _m (to_uint _d) _l ++ nonce2 _n)) 1 /\
    fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ v_seedlen = W64.of_int _l /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296 /\
         absd 136 Glob.mem (to_uint _s) [] /\ fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64).
+ ecall (shake256_init_h _s Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 mem safe _ hf _.
  have e := frame_o _sp 64 32 hsp _ => //.
  by move=> x hx1 hx2; rewrite hf // zero_get // ifF // e /#.
seq 1 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_nonce = W64.of_int _n /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296 /\
         absd 136 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) _l) /\ fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64).
+ ecall (shake256_absorb_h _s _d _l [] Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 ha hf.
  split; first by move: h2; rewrite /disjN /#.
  move=> _ mem safe ha2 hf2 _; split; last by move=> x hx1 hx2; rewrite hf2 // hf.
  have <- // : mbytes Glob.mem{hr} (to_uint _d) _l = mbytes _m (to_uint _d) _l.
  by apply mbytes_ext => x hx; apply hf; move: h2 h3; rewrite /disjN /#.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296 /\
         absd 136 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) _l) /\ fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64 /\
         mbytes Glob.mem (to_uint (u_frame (u_sub _sp (W64.of_int 64)) 32)) 2 = nonce2 _n).
+ auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 ha hf.
  have [e _] := frame_at _sp 64 32 hsp _ => //; have [-> ->] := nonce_bytes _n _ => //.
  have h0 := W64.to_uint_cmp _sp.
  have a0: u_addr8 (u_frame (u_sub _sp (W64.of_int 64)) 32) W64.zero = to_uint _sp - 64 + 32 by rewrite addr8 e /=; smt(modulusE).
  have a1: u_addr8 (u_frame (u_sub _sp (W64.of_int 64)) 32) W64.one = to_uint _sp - 64 + 32 + 1 by rewrite addr8 e /=; smt(modulusE).
  rewrite a0 a1.
  split; first by apply (absd_ext _ _ _ _ _ _ ha) => // x hx; rewrite !storeW8E !get_setE !ifF //; move: h1; rewrite /disjN /#.
  split; first by move=> x hx1 hx2; rewrite !storeW8E !get_setE !ifF 1,2:/# hf.
  by rewrite /mbytes /mkseq -iotaredE /= /nonce2 /bat /loadW8 !storeW8E !get_setE /= e; smt().
wp; ecall (shake256_finalize_h _s (mbytes _m (to_uint _d) _l ++ nonce2 _n) Glob.mem).
ecall (shake256_absorb_h _s (u_lea8 (u_frame (u_sub _sp (W64.of_int 64)) 32) W64.zero) 2 (mbytes _m (to_uint _d) _l) Glob.mem).
auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 ha hf hb.
have [e e1] := frame_at _sp 64 32 hsp _ => //; have h0 := W64.to_uint_cmp _sp; rewrite e1.
split; first by move: h0 h1; rewrite modulusE /disjN /#.
move=> _ _ mem safe; rewrite -e hb => h hf2 _; split => // _ mem2 safe2 hL _ hf3 _.
split; first by rewrite hL /st_i iter1.
split; first by move=> x hx1 hx2; rewrite hf3 // hf2 // hf.
by rewrite frame_back.
qed.

hoare stream128_65_h (_s _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  UMldsa65Gen.f_mldsa65_stream128_init :
    v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n)) 1 /\
    fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536 /\
         absd 168 Glob.mem (to_uint _s) [] /\ fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48).
+ ecall (shake128_init_h _s Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 mem safe _ hf _.
  have e := frame_o _sp 48 24 hsp _ => //.
  by move=> x hx1 hx2; rewrite hf // zero_get // ifF // e /#.
seq 2 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_nonce = W64.of_int _n /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536 /\
         absd 168 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) 32) /\ fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48).
+ ecall (shake128_absorb_h _s _d 32 [] Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 ha hf.
  split; first by move: h2; rewrite /disjN /#.
  move=> _ mem safe ha2 hf2 _; split; last by move=> x hx1 hx2; rewrite hf2 // hf.
  have <- // : mbytes Glob.mem{hr} (to_uint _d) 32 = mbytes _m (to_uint _d) 32.
  by apply mbytes_ext => x hx; apply hf; move: h2 h3; rewrite /disjN /#.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 48) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536 /\
         absd 168 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) 32) /\ fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48 /\
         mbytes Glob.mem (to_uint (u_frame (u_sub _sp (W64.of_int 48)) 24)) 2 = nonce2 _n).
+ auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 ha hf.
  have [e _] := frame_at _sp 48 24 hsp _ => //; have [-> ->] := nonce_bytes _n _ => //.
  have h0 := W64.to_uint_cmp _sp.
  have a0: u_addr8 (u_frame (u_sub _sp (W64.of_int 48)) 24) W64.zero = to_uint _sp - 48 + 24 by rewrite addr8 e /=; smt(modulusE).
  have a1: u_addr8 (u_frame (u_sub _sp (W64.of_int 48)) 24) W64.one = to_uint _sp - 48 + 24 + 1 by rewrite addr8 e /=; smt(modulusE).
  rewrite a0 a1.
  split; first by apply (absd_ext _ _ _ _ _ _ ha) => // x hx; rewrite !storeW8E !get_setE !ifF //; move: h1; rewrite /disjN /#.
  split; first by move=> x hx1 hx2; rewrite !storeW8E !get_setE !ifF 1,2:/# hf.
  by rewrite /mbytes /mkseq -iotaredE /= /nonce2 /bat /loadW8 !storeW8E !get_setE /= e; smt().
wp; ecall (shake128_finalize_h _s (mbytes _m (to_uint _d) 32 ++ nonce2 _n) Glob.mem).
ecall (shake128_absorb_h _s (u_lea8 (u_frame (u_sub _sp (W64.of_int 48)) 24) W64.zero) 2 (mbytes _m (to_uint _d) 32) Glob.mem).
auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 ha hf hb.
have [e e1] := frame_at _sp 48 24 hsp _ => //; have h0 := W64.to_uint_cmp _sp; rewrite e1.
split; first by move: h0 h1; rewrite modulusE /disjN /#.
move=> _ _ mem safe; rewrite -e hb => h hf2 _; split => // _ mem2 safe2 hL _ hf3 _.
split; first by rewrite hL /st_i iter1.
split; first by move=> x hx1 hx2; rewrite hf3 // hf2 // hf.
by rewrite frame_back.
qed.

hoare stream256_65_h (_s _d _sp : W64.t) (_l _n : int) (_m : global_mem_t) :
  UMldsa65Gen.f_mldsa65_stream256_init :
    v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ v_seedlen = W64.of_int _l /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296
    ==>
    lanes_at Glob.mem (to_uint _s) = st_i (SHAKE256_ABSORB (mbytes _m (to_uint _d) _l ++ nonce2 _n)) 1 /\
    fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ v_seedlen = W64.of_int _l /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296 /\
         absd 136 Glob.mem (to_uint _s) [] /\ fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64).
+ ecall (shake256_init_h _s Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 mem safe _ hf _.
  have e := frame_o _sp 64 32 hsp _ => //.
  by move=> x hx1 hx2; rewrite hf // zero_get // ifF // e /#.
seq 1 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_nonce = W64.of_int _n /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296 /\
         absd 136 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) _l) /\ fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64).
+ ecall (shake256_absorb_h _s _d _l [] Glob.mem); auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 ha hf.
  split; first by move: h2; rewrite /disjN /#.
  move=> _ mem safe ha2 hf2 _; split; last by move=> x hx1 hx2; rewrite hf2 // hf.
  have <- // : mbytes Glob.mem{hr} (to_uint _d) _l = mbytes _m (to_uint _d) _l.
  by apply mbytes_ext => x hx; apply hf; move: h2 h3; rewrite /disjN /#.
seq 4 : (v_s = _s /\ v_fp = u_sub _sp (W64.of_int 64) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296 /\
         absd 136 Glob.mem (to_uint _s) (mbytes _m (to_uint _d) _l) /\ fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64 /\
         mbytes Glob.mem (to_uint (u_frame (u_sub _sp (W64.of_int 64)) 32)) 2 = nonce2 _n).
+ auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 ha hf.
  have [e _] := frame_at _sp 64 32 hsp _ => //; have [-> ->] := nonce_bytes _n _ => //.
  have h0 := W64.to_uint_cmp _sp.
  have a0: u_addr8 (u_frame (u_sub _sp (W64.of_int 64)) 32) W64.zero = to_uint _sp - 64 + 32 by rewrite addr8 e /=; smt(modulusE).
  have a1: u_addr8 (u_frame (u_sub _sp (W64.of_int 64)) 32) W64.one = to_uint _sp - 64 + 32 + 1 by rewrite addr8 e /=; smt(modulusE).
  rewrite a0 a1.
  split; first by apply (absd_ext _ _ _ _ _ _ ha) => // x hx; rewrite !storeW8E !get_setE !ifF //; move: h1; rewrite /disjN /#.
  split; first by move=> x hx1 hx2; rewrite !storeW8E !get_setE !ifF 1,2:/# hf.
  by rewrite /mbytes /mkseq -iotaredE /= /nonce2 /bat /loadW8 !storeW8E !get_setE /= e; smt().
wp; ecall (shake256_finalize_h _s (mbytes _m (to_uint _d) _l ++ nonce2 _n) Glob.mem).
ecall (shake256_absorb_h _s (u_lea8 (u_frame (u_sub _sp (W64.of_int 64)) 32) W64.zero) 2 (mbytes _m (to_uint _d) _l) Glob.mem).
auto => /> &hr hsf hs hd hsp h1 h2 h3 hn0 hn1 hl0 hl1 ha hf hb.
have [e e1] := frame_at _sp 64 32 hsp _ => //; have h0 := W64.to_uint_cmp _sp; rewrite e1.
split; first by move: h0 h1; rewrite modulusE /disjN /#.
move=> _ _ mem safe; rewrite -e hb => h hf2 _; split => // _ mem2 safe2 hL _ hf3 _.
split; first by rewrite hL /st_i iter1.
split; first by move=> x hx1 hx2; rewrite hf3 // hf2 // hf.
by rewrite frame_back.
qed.

phoare stream128_87_ll :
  [ UMldsa87Gen.f_stream128_init : true ==> true ] = 1%r.
proof.
proc; wp; call shake128_finalize_ll; call (shake128_absorb_ll 2); wp.
by call (shake128_absorb_ll 32); wp; call shake128_init_ll; auto.
qed.

phoare stream128_87 (_s _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa87Gen.f_stream128_init :
      v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536
      ==>
      lanes_at Glob.mem (to_uint _s) = st_i (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n)) 1 /\
      fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq stream128_87_ll (stream128_87_h _s _d _sp _n _m). qed.

phoare stream256_87_ll (_l : int) :
  [ UMldsa87Gen.f_stream256_init : v_seedlen = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true ] = 1%r.
proof.
proc; wp; call shake256_finalize_ll; call (shake256_absorb_ll 2); wp.
by call (shake256_absorb_ll _l); wp; call shake256_init_ll; auto.
qed.

phoare stream256_87 (_s _d _sp : W64.t) (_l _n : int) (_m : global_mem_t) :
  [ UMldsa87Gen.f_stream256_init :
      v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ v_seedlen = W64.of_int _l /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296
      ==>
      lanes_at Glob.mem (to_uint _s) = st_i (SHAKE256_ABSORB (mbytes _m (to_uint _d) _l ++ nonce2 _n)) 1 /\
      fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq (stream256_87_ll _l) (stream256_87_h _s _d _sp _l _n _m). qed.

phoare stream128_65_ll :
  [ UMldsa65Gen.f_mldsa65_stream128_init : true ==> true ] = 1%r.
proof.
proc; wp; call shake128_finalize_ll; call (shake128_absorb_ll 2); wp.
by call (shake128_absorb_ll 32); wp; call shake128_init_ll; auto.
qed.

phoare stream128_65 (_s _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_stream128_init :
      v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _s + 380 <= 18446744073709551616 /\ to_uint _d + 32 <= 18446744073709551616 /\ 48 <= to_uint _sp /\
    disjN (to_uint _s) 380 (to_uint _sp - 48) 48 /\ disjN (to_uint _d) 32 (to_uint _s) 380 /\
    disjN (to_uint _d) 32 (to_uint _sp - 48) 48 /\ 0 <= _n < 65536
      ==>
      lanes_at Glob.mem (to_uint _s) = st_i (SHAKE128_ABSORB (mbytes _m (to_uint _d) 32 ++ nonce2 _n)) 1 /\
      fr2 _m Glob.mem (to_uint _s) 380 (to_uint _sp - 48) 48 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq stream128_65_ll (stream128_65_h _s _d _sp _n _m). qed.

phoare stream256_65_ll (_l : int) :
  [ UMldsa65Gen.f_mldsa65_stream256_init : v_seedlen = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true ] = 1%r.
proof.
proc; wp; call shake256_finalize_ll; call (shake256_absorb_ll 2); wp.
by call (shake256_absorb_ll _l); wp; call shake256_init_ll; auto.
qed.

phoare stream256_65 (_s _d _sp : W64.t) (_l _n : int) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_stream256_init :
      v_s = _s /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ v_seedlen = W64.of_int _l /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _s + 348 <= 18446744073709551616 /\ to_uint _d + _l <= 18446744073709551616 /\ 64 <= to_uint _sp /\
    disjN (to_uint _s) 348 (to_uint _sp - 64) 64 /\ disjN (to_uint _d) _l (to_uint _s) 348 /\
    disjN (to_uint _d) _l (to_uint _sp - 64) 64 /\ 0 <= _n < 65536 /\ 0 <= _l < 4294967296
      ==>
      lanes_at Glob.mem (to_uint _s) = st_i (SHAKE256_ABSORB (mbytes _m (to_uint _d) _l ++ nonce2 _n)) 1 /\
      fr2 _m Glob.mem (to_uint _s) 348 (to_uint _sp - 64) 64 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq (stream256_65_ll _l) (stream256_65_h _s _d _sp _l _n _m). qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaStream_UAGL_Proof.ec ◇
║  kapsam ─ 28413 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1e3057261cb17eec850ed3cfe54633e869f86a98911d778d1e666275904711cc012dc85faa52b62717148a86bce005eb29388906dc25ca9ab1fa3f8a2183ca0b
║
║  7ea0894eb954184e2494d714cb200446ee04ac0fbd91738a2a674d90d6ff65014bd5d51e573ec71c709d29eddd9f8aa533af58e86979f31eb43065fef963f717
║  aa9a6eb1913f4b6cebae2607a14f9b766b8d3a2cdfdb6fc5bbb6889ec6eaa91cdb437e3aabd922f7ef99f421348499b729cdb8425e23b19e86cc32fa83ba49eb
║  99a96f5940f05cc6ad3d9263c352142e910f46a264b3d4eac91a9c061f6defd1f5713dc26143bb315e580e736302d186aafed1b677ac75492df784090c217495
║  fb82dc91a944c12bdf1ca3e526fa8a55d18e9113110b8460e8e824ef49cc0dc7be88db20a2d9980f0d67dc3075a714d057ba770276e6778abc691d6790380a89
║  1123ee67d5aad65506821997c8a0fe96e28c88317d98ce26c6d833741762328a85aeaf8092e3b835f3cb683db4d5ee74c3ee9145207d5c7eb8ca4a890a4e6b4e
║  36f440b5bd68e74060612b1131fa109bbaaf153dc8c298bc3aaf5d4e69fca6cc404029cb9c1790ff64d3d80309ad9ae4bed3f402f75e445de79dfabb4d01585f
║  b759e70ae05e0e3e6c83f32fc9fe31a8e444819e29eef1cbfe44b6f0b21d6392d15bb500e2d2da88cf9d87287bdc49f256a828192c3a3c415fcdc445fab2f8ce
║  e92390846117524b27a624ee902f31b96f04e1a1e336009f45d3c01ecd560b58803180d7d78dca5ac3a3da5d1eb9a12e2f3c8317cd7e5484b3633fa8290c7e55
║  bc7861ffe26f91872c328a126e9dc22066a56748f9af288d26702b5bbc53fc9b68f1a2c797a15b8eadbe075f6a65a58b2b2ada6e99b46638caee648bb200fbe9
║  afa7d7a471d1b776256bcf7d98ef79406fc77a38ed02ca1939c6fb3e6d03f9f56065e149ce27419635056b1d6e72024054ac43b48aeb72324c5cbe3ec2354b12
║  0824cbd88038ff72b687d51dd2cf3f6abf15b7cce7c16c716df328dbc62d092967e877c21b8535286de7f2af40714b86dcbdc53cf242566c43c0056cfb198013
║  95ebda6b272477e236e861f61d7187b05bba719bf57e6d660ef5b60cdc470b8c2b0ced3355758c1efffd7026f510ce65d574de98e878d6a2e9cd5da1f7d823b8
║  e8750cae6695e0c47c482e20213c1853817fffc53afbd82c56c797c29e08a4fbfce546afedf2d8e976de701374dd67061406a6dd5f94578f58e217b337bdcdf0
║  42ed4ef5fcf60d613d224e8afc674912b820b16f1a22b7ef880dfd00316b8677b6b7fa7abd2b967532c9314e45ce6ac8d45effab40b6bac2d9fc52325464c21a
║  af710651c5abaf84569c311a2d41b9d85d9e98dcf740eba15e1f56b2927ff2299d55f1123bfe891861f2397d4a0b6385c4c4ef6eb0e5ee227be7d1a34e470cb2
║  113f9c5be5fad714b48f0ee91316ec700b2659963858fdec59bda8f39029d135cfddc2906ec95e2828679484462420f9a709dea8e609ddc93102db5f7ce3e8b3
║  20f43336afc8063e0f5ad54cfdeacccc1afb8e822fc6b41416faf8a4c6b96b0589d7be7b7d822a3acba5a1bf01661d3b1d073b7b60ba2875d5f2bd324296ab61
║  75995fa701dfa649a9c9fd2970a0735b1cb9be8801326ed4ea396e6dcefedd589f5115fb74f4c2081bec37a04f08ee59178a4c5fe48a877ffcfe1750a8a00d6b
║  7fb30349da5166a36e85f964b79b45cae7665b9df5bc332f822ddaf1a74590ee8e43e80d49a28470c1cc1026f3182784fce674956f4a138d34a04827603b41bc
║  b6b91bc0c1429ccf370cece702fd2721111f0dc0984b09e48e14586f9b57e8e3c8018062831faa02f699d930296e71c8d1183715a5810ae706514e14bf087870
║  9c2d486e41e37a402c7a1471512bf148554ef68d88136b9ac8c9d7ef93d8148c1b83a17b512010a3484e78cbc18be0b65153f46dda746d29b3a2fc1454a5642d
║  fa73400de77262b7aacea68d0f694e71853ada0e19509709f761b3c306e97ea13302c6c0693b9c0131243d876087d9dfc9d8f9404d25ce507b356ced74c897a8
║  f2a725fa5c4e4f37c1b7c86bf674f92c6ca37a745260e312df6c2161cd73d20eb212599f657786fb7914424c5577afa9d27b7b9f2135267a11a7f675747990f8
║  d53a8782b40b85d9758d5a3581190033f2fb4d1b0b78041dd9baa38c833c2bbe4970beb70f6de76390c516b9d1afda32e31d9a3e65d31af9a345eafb0dc0373f
║  4cde8c113e45260ddb24825f5b26b273a324c59a13fefd63b4c3a85650610804989b9fbcf446ce5a0fdf543d0043e823c2478878c84464694fc36cd2b3faf35c
║  524861c19f82bef39ec938ca54274c9f65da107cb9e07048f9325383dc4e3f02b123e485d8129a6c3036b1b97ee6b8b6b6fa64cd662a4712fb65b575471a9133
║  7eddde252e72bd67d919de29aacda0bec72f0223d5a6294713aec905c95b5a62282ef92e4850f2e47528647b68127afe23c82133635e4779333d1014c159ee33
║  46829b1047281383a0314905f18719831c85f7852b63fbd769289d6a6cb10b47d2fa47278fd13a4ced369e913578317d5ca6987d5ad7419f369c23307c05dab2
║  19a1ed9eb9295ad64bb21c300704de5ad3a10a1e78772e5933f924e5c9b3d477eb5665e6fec1b2304f5d8954a00570189be8133e2474b70756e28634f937e8aa
║  55b8eab4b7af85ed9d91be88d28e75683667888529d06638d603291d17f738619bbd493f352ac76af7c4b2848208f6f2b1a0d46d8705a71fb0a834b4aa07aeea
║  a2456d013d069d655f36c3e26871fbc84318d348f39c6712399508c23f00923313a4780ea7bc9fef74ca9f1fa4fe25bcf6311a10bddeeeab41bcd3bd989cb0cd
║  044fc16a48d2fe7cd7e17456e276fecf37bfd13ec5863e1828d5a75a02185bb5107a37fab659d1521f4717ce628823ba31684d552353001b7cecf27ef32a0c7d
║  07ecdbf22eb0800d53ba982778a741f05a30969da73e384d6d42d93b8f04a60ab85b2c33be6ae6636b598841e4408bf68741d71d5bc129775e94289310bb3c3b
║  ef3940ac17dcb72365e965b767cb804de555eb29eba491b1829985f9a66bb315a06b00beecbeec53602dd218089771cd81d6adc9dcc34e6b4c030daf1013f19a
║  8d1e9c92c66fb4f47e689eb6e712d0e2e3ab2a8ce1bf52e1769e61deb05fead0fd4f9532544c5e2bc7ae78c1216bac44b25b6f07a733d6786d3374cfc0949442
║  fb7a730226965ea8951ac419222d74167ce8c8a32522ca55d9ba8d35436b9822f0701cdeae7a8582a8a18a1266e627331362ff3782d04213cefb88f1fb5e0cc7
║  b185f7d3e4ddce22f035ea3b710d4cf0251b35402e6afcd430d9c4d6d683d10e1e067ca973b1b0cd032da1f330232bf36a7e66ab785868314f171cb8bcae146d
║  5d2b48407c6bb1af662307b7363856317f830f132147c22fc98e4254a9ff592320ad8f334428c43c75dc6d28dcb56f766b0df0afb5a72e971e2d594695c95359
║  be069b62075aa8e3b5c5fb1cdf85980b6123b9161504025b0c883f1393f634eaf768bc4fe757c397c9b66548f45f1b3942b7c06b1aaf561cc07b3a04b944b977
║  87b9716289efa39d9f1517445bd9cdee0ee6c189b04fc951c5dda8852b4d6c1359382008d45ce82a0a8df12c08c3b15c60cbcd1e4ab527c0b76a24d347f82fe5
║  66aeb52180a2cce8e9dc875a41f0faf3e206e1c4a08d8a3ed57743fccbcda3e5fa4f645bc526d003e211596157ec527077568fc1901b9da7b8c909967ce746ef
║  4f489c0722a03069811ada41e8aba90aeb2f3014d8f0b6e5b4415a042c8837b3b679792a88946c20f84655ec4d222805b2fa94ede09744479212894c1552c28a
║  435426cb715f305e181b0b45371e7207cebad2fc00dcdb239d7e7deebb8972e67c45667ef95a690257ece6053ab816d47018de32b379454a5587d4dc0cf7d566
║  efab2b86fc1a95f575f1e11d074c64c4fc68ae361b153cbf6c30a6e28e25290772a76a148aa1c354d7a9ada797f60115d0d1c2b902b56097c63e877a851adacb
║  4652f72f9b5bab4b115dd19d464d8db74eae3c0572e97ef092b7da97591a81be7a797c138dbca5e6c2e685057c17b5116f9ccd1da64d374c3f9d8072930f68a9
║  ee0388bc6aa48d17f8a5e8a5a9e726e93996de0b85c52a901fbdc7867287773013e5cd02e4749b826ebbd7bdb7a81d86f1fa22574923c842b3fba0e343263f63
║  c10ed3f80df9377feaa4b14844866b4daa190ee8aea5ec8bba488884f4807264e835cc9863fea181562775cc00e9f56b748a2c62f15934aad4fc9cae2bb7c30d
║  21d214da2c7be920088b931ae2cd1f913b97ac8415e0c4fcba116c80ac973d3317e3903d707c8e534cf05e56c246d87fe63de5c7eb49d1a17c9063e1729abebc
║  ef9efb5a7e5ee0dea4cacfc3acdc8113b32c9f510de6372909cf749b49b96537ca7a35b30170e512abb864bc6266297b0576bad2650dfaae104f1dd1bfc62ad1
║  9f0bdfb98d55419ec520c632b95a98fe54c70ceb7743d02f94b14e05506460963a460647ee7a5aca41dc34e0d89737453563417069262774201e54a4246a522a
║  46077987e00e2a2f94b01bc1012f5ce429355c19f782942701a46b892ba488990408bf1fc478e704a1bc54b8a43608f4e4cb2a2fda8f0f784ef026d6de64cadd
║  4d41dc18c0c18c14cde4884c1182463deb4b4165301fa8e21537b1c5001879d0e8734e9a60e3d83bf6dbba33f2ccf8acd4ed9e956bec1329832e2c751672b515
║  5ac23dfc666741edcb29b2a4e39e78a1b5ebff11f08432e8f1edb82d42d5cfb6a86b86f277d330944ebacff74779dab1eab337e17e47011cd9b9db373252d39f
║  9daf402b2776f1e6072f75c1b6697ff4c3c48ad53736d9374aa3909c8643c21789a2245f3a1fb43bcb6bfb36ac6e8f453829b39dff4adb206913ffe23ed9f408
║  8af82a19fc7c0496106718ba9270a4dfdea9d3b84f194aa3f17a8ae9c06de2ba6762cfa32f9f229cb928bd16ae1e5f291774a833f715d8abb54b743b26e99782
║  64100ed5c2fbc8fc49cd0940b6b4cc2919b1399b37a80042419bb78beac5d37986af04305d30231358c161650ea0a1e99930d8d4a3d55b1d72ff904eac73d8af
║  c88e0d41d6a5235174e0ebffaea07b9056ed4ff9268be922eee90d107ebb477417b783cc8dceed7d6fbb594a9c7fc0790ec48fe8fb964901e40bc57d25f88b12
║  ab5473e79be40f0b59b4fa4a7bcbb80036c1ed74a31fb9b803b1646695bbcef4aa777087f6f44e5497d0e4bfc1ca5f24c73a59598ac235e866902003a7312393
║  a8fbea9f5ec64bc87e4a08e8e45cd388d48900b7586fc1b05e51dd371f45266bd97d4de6edc03659bdfdbb17828c5b39985ed76635be1e99b3c29080f4c0be93
║  075f7512c0305d710fda5e6aa69977f9e7edd9bba5b88dbb931e544e06f9641d836608a0be509dfdcb018b8d224eca4e546b5d59794592de491df5f561bf9ed1
║  f01640891e705b059fd6a0df98a0060ccd12e1025de72c8abe63b4d2df689595c7aabef95f154f611e781aa956f1044b2f5f99486aa1fd2c70afc9034ead38a1
║  807d8b51b45bd2c0fd10f9ed1d8f538e0d8856ec4cf6fc3d7a09cc3f8788bdbf21f3f1fcb3a30298dddc4d4ac58f7db1ca903d7810b0b706be998469e9d95572
║  1a56b502df1494d656797902687cf8356660994216cec11e3fb2ab31027d79a9bef130d9e6a7790c360f23a96849e44424b3ecc7203d4bf0eb39a7dd65dd04b2
║  5ac8ff3b62bcd3aedd9a9aa603f469603f1aef7dcd2ff3dc3558a41ed7f777d137b9d47d568f08c84326d8519f929f6d59187528463939d26bfade1ee0b418b2
║  24857c7df49543c4b7853435191eecd6bc871bc9112f80a6037247fad7337a5b77fda97e832ec4d5d954ec14657ef708a38c49cbff37bbe137a3d264c5f4ae92
║  9a50aed98a1f0c8f60e395ad9bfc7a234ea12907175fa9b3ebab3b846055fc3049f41fae0c5bde316b76fb0f053df36abb077ea72bf36fbb8d2b4418d5dae787
║  a8c88ab063897f9e0fe3f36bf84f999b35dcb041d91b64b42c188834942f630cac5d79dc55ce1cc39c5e6f095d60b79cf275fd5dec976aff68a20cf387f2a634
║  ad2a0504c593bbe16a456e462d4136b5b9767c63d03f47d0c7a8a191a2f0f331f05756ae79c6e400a756d8429273bc916bdab8af3418cef9afd7cd992cc4a024
║  65c7acd2e78c0a8ce3437b0cf1b77d68df97bb0bf4c250837e7971ade2af62ba8bb6f63227e02fa1f68138204eb16be6f73a3de05ea937cd2b5012415f4ef6f8
║  5ec76be3815c5b53da2039eacb57ec8d9db15f9b4aeedde9fdf501b729ff4e3286f990167c8e0ad17256da3f37e6efd996cae45f94d0d17c90dcb155566b2621
║  f334970cd22c1227ce8b071f2cab9e371ad36096cb14d400afe008235e14c1ce45a95fc4aebd439633477fc140f33f2e5b53aea59441a1fb54161cb0003d8222
║  1c303f41457691d3d9f6fb0a33485465788890a2a9c5fe1da5a7f90b4dd8f1f46598b3c90a162937436874c9d3e3fc095d7f1d92a9dbe3000000000000000000
║  00000000000000000000000b171b20242f3237
╚═══ 1 ═══╝
*)
