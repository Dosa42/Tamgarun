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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  7f862203f8824603b4d3eaf5d67a7b9721cfad9beadd408f15c71b559b695bdf8763d6f88a9b537bebe192a45e42df4bc7fd150d94288b9f7233da3bfe9ab007
║
║  dd3ed2b6bc7df121b9069721b93877c262a18fc633c70c85ac3b8019f6cbc4787837b8cfad26f29c3728e050fdc91a30117db3fee258a0a807828b7ada42f1fd
║  be33e79f50a82c877cf3d453bc6c89a92085429a8d44b52abd01a54ba35ded6e2a33eb46e46e34a729a6b12b648c99e62b3d8c86da795fc3cd8972e116bd0db1
║  2a7ed43270864aff659d7428b904271d64620af2dd1aca510ce073abdb45074baaee037e2f2e4eee1906cdf9c4a1804ad72d1f1e3771a7cd60d6ce46296df020
║  9868c2c42e166487650f8d7cd66a1f9696732726aff739c38e14992df4822ace7c00c1bdc5e67f5616d1e8a4487337fd37f8d43e7991463d78a8c524c0e7d2ce
║  47973ded510ea78e32f97b26ff803eb06f5d49aff33e938aaaf773f31525997bb558af3dad939b92faaad7ae06ad1e5e57587061787231d694da53f8dcd75139
║  55061a8be6f8ecf7e4ea44746f766e45809a57b061cfa865384f1ff0a2ad5c327850d7a1c5d82c1243e228a1cb101bbba8154ba602e4182b061821b4ad20b09c
║  59dd4ee142686ad534ae4d273d55c3d95ecf0cba2404af84887f10b62d3570bb4e34be27d79f1a3690cafb505177055dbd73016bbebc42820637a0115607f68b
║  cfec2b24f4ad74d347f00140690864f056c07f4b57220b90d72ab0d9ee05ee52917877cb0856d4bd6529530253116818d371cbe0e0327fb75cdabc2667bc473f
║  a4721f69bd3537c4b2befb65011e29c212b4c9a726055f4b33f9d922f63aada2172f69da830bb4639e16e4ed96cea4231f2853b467f4013d3cd194f8d1edf76d
║  7c6f658ca2660ae7ac66261c2a43e9a51f677e77be393406dcaebf92551ff86284b174083467fe330f9a6d322132b6a98d85dab21262cb31aeedc10a06da8753
║  59fd01fbc1b8fab8a7b0ec91e12c0bbe436f5a022c960ba8380d02f9a59d8f1de5bb28954743ba3765fdedaf6bf9457fe55806d1741d61d3fe148cde692c9672
║  3db5cc23966691c7a90bee0a7d9fd632c69167d539e8c6414710ac51b3e89f3b88cc70a9d8d5d52ddee70f2dc1098168a153a2fcf689f11840f8d14d9b048798
║  4cf7023915adef0889943d331977f5b18e60bd99dfbe276e750d19523fcaaf8638f143edca42f25b5bbd068ef5de91966cc11cc3ee55efe9de2c1b9c67b8b633
║  66e51e4575d73035944da0fc06133e039b34be9cc40462a2285e7cadf88985f2cb33eddb5c8198f4f84ea677562d0fd7bf3136843eaa1728a5d4c5eac5052330
║  f31604832827b09ace5f49c87dac6699ce7a46a05dbe756a6dd1b2d349209c80c017b104f9b27c020afe148926cd137af65ef292be077ebf2497a0090652b045
║  42aa6ee1820e2347a277d02f685430bea3aaa624ccdce7890325118cebc9ed603de0316324dca3749d3112f9eb1c4435abdb4161cf8f5e808d6a3bce94ab8db6
║  0dab57701ad7afb45ab8cecb6d4e15e236741c9e5df1cc36f4834ce08f3c4afc4e47b7ac337bf7818ed5f0bf6682412b3b33507c399ab03a0bd3a1b69104cfb5
║  8b851f16e3b400559e24ebe63d609ff01a7c931892dc1becd319e8db72d659fc5f6c8f0f22cfe7199dbdb1faed843685fc4afbf6996d21dc3c718de304454959
║  3ead60a933626cce72912e87d0bea16bb0ffd434029e2d47f26527937011ae19801e7d68016fae5a0011ecda3527ed035733d40a21345f004a6044650822347d
║  d278d1a692999dc123d3a9cb6a0ffe7c8dfcf030750fa4e745622a3baa3c364808ae832620ab136f1bc00f740d0cecc4e8baeba5f0bab820e64bd5467f882968
║  7f1f4f663276cb78cf90e5c9df4ff4622018526b1153c630e87331449213537cab3dd90aea2aac050fc86d86c0c9d0476d6c3a73f784d236a8eddb927de352e2
║  f258b3759ae8df7c141283ba321e59d7e040c4d199650074a6a6758a4261f1d50f3f2b7d81a92110d85b48c3a739eb8b2434d815c305ddc1cf8c63f66cba03d7
║  0d3d2d9d10dd605fa3b49279142cc3a89f124d353bb316fca9097c535193f4b6f2d6553644ee32110adb468277ad32b2f3e28b2c4623993bccd905e4cdb930b6
║  9be5aced8a1fffc25fbaf620397caeaf5ab0b5aac1895eff21e89bff4368e1eb1a468a844c4919657e4ca77a14ea51087022dda84fceaf84d36360cc001d6dcd
║  63b5e20ad63b744cf4fd6f2865926c223292e51807a1069373aa1f890caa0a27cdc913c5a44ac5bf42b5953c1287ce7b043b9f1cd972eb799fc1433c25c84813
║  cb89a868fec186b7d984372a3e60a24c5ddb5356fbf8391df3cb326b0d2cc998afd7e29bcb1c7072b13f605ad2f2bfe199f40339dfd738f985a5b5c7bcf9b82d
║  157fd237f533b87c7fa0d89249d9926f3ee9bc0f56427ae6f5536a7e6d77670d2e3e6b59deb8dbd04a9170ca78c6f6858552ac833ddf6ad2fdeb66502eac82be
║  441c8237ae80f0945dfb73dc0a85fd40b0b2b7eeaadeb108b0be21a04a4fa58475c20b1f7a34bd56025d9d6c5705f42f3207727f07e3893a61113688a16324d6
║  e0783aaba5702211f7ffeecdd0b1f17d95cde41e05b82225f5ce3dde5db1edc006ee734db24c0ec5fbd3a8f60811117ac115290b342838dc725e5c13b37dc6e5
║  7e2ada9716a68a3364a26acb49726db2771c18850c20d0a61f3892002740835c741319b9e942642208671419631341f4a288f59c264f613b9be86dc8c777dc50
║  794c4085c77f34e6f494765b82d69d3b616b690450573bc4c126d1e309ccaca01dbb467286dceae4f272f5411196288040bec87cee4842ab4a4d8ff54c81b3b1
║  cedd9ec28b9096df4d0d64a091c81d7ef826a32afdfebc57fc3eebe26e09c8f523112904930162f5cbf646850da71138d3eabaf5c4cf131c9179f7e174c103bc
║  faa63bd1b030e968c180ee5369ad54d90afe0b3f579e9bc7e2134fcbe47323f37c75af77deff3b11df339b254ab2049ca9a2f07f77b68a1cf1c18fb70e2a2801
║  1af0a393969828dc3cbc6cd17330f275f4f016642a29877f10a230e0d2d2aff84e177c0d0350437adb400eb86ffb1d95e2dff9559894dc54b597124128fe04f0
║  d47292b1ac462bd992dfe631f15375a46b50d2f4cc525bd46d3db5b6d78990afe439d14e43078ed7d48bfd4f127b6ec7b5d315ac24291a137ab60fe84561fc40
║  be4097640f6b74e08c5bbab394326c0e43a7d72990fded75181c794d2bcff2db7679b21539e478df79c71012bc5976e5a1652ac03a9b09a80655f1460399ccca
║  f5fd4fa95e098e399f53703d748823cc5e63fd756d208314a5de3f8fee44ba577f111ffae59ac9c03f625604edfdcf2afd31c9b5d1d7ce1697af8a003232d33b
║  4b642ca6ce48850b661c597df122fbbd7c9c6186b98b013d9e56d7fc24651b26fca88b13f01612ae5f29e3b41041290be9746ea497ce3bac4fd01228393161f8
║  6c90b90fee98f26ae129157a151ec17b5056b268c17eec97455eead6f013b9321f4307eed8f1ef99fa6890535e4a119de507b9c171ea53635ecbd1b425f51482
║  f6fbedc83cab2a241cf7a14cc9e7a41fb62dc9e9e7f67f54ac01bf2f151dcd52f5a5594bfe05174bcfc39abd69735625cfd2ed65be6c8e4d1c58f82502a57e0d
║  7abbae296d0a11dd6c2c2f81d783f9b42e733015b3f0071d006b037a1b2a151e8fe4aab56e272247a0483653a4fc058136f5103f2e2393047cb0fd0292b1a841
║  fb2195738397afae424d7c7ad3c289eb292732b0a07137fd151465d8ecc46e149950a38e0af6d790bbec59aa77782eb004cb339246154d50f824fc5907a2e9bf
║  c6680a935c9f416193b48c387bd99e789718de58479d1cedc871e4d3b4ab9b60a7848c34e17d12c64e706cdde7dfc035f81ee9a0a378beceea1c614c1dcf7919
║  d8c78de0b1af85d683f22d5aeb87f804fc8d5cfab05e8f074db06abf7e16311bae908834e56344fe2625b79e7510b8b343e1306b86f0732cf11fbe6f33cb37a6
║  76f295b0fe5040a267ee474684d4848de4382c8eb206c559f1b491a3ed8147d360c6cf85b96523cb4510f5820cc27c5099f4aab3333c85f76285ff22088899d9
║  ba94ffcb7ca1fb5da2558d9a0275caa3bfc9f83212b0fedf6090df2e2902aabdc97a034cf0b756cbdd2c01aabd28255c6a5c1c43adcf9606c5de6b0c6042d613
║  05f5bb7095aaea1741f8ed970b1f1df57eca6c0283d5068c8351a09ee2b509b11d94af1ae60324ccb59cb3544b80f7f09e2ac0592bb1ea52a71b67aceab7db4a
║  e424474bb6f9c98151730ec00022eaeaf2bbf1c560f17aae40547cc93c8b1aaca74207ae0c53b97fe4c9cf4f56d0e699a639bd149ede16b8e7480be40873cf17
║  4931a887f9c8e4141068c7bdc3ea9057d417bd1e8854e1424be95c0f498a32fa95499ac5c8f48c99ce1bc929546a5a14e1110ab81527af46180e1e9897171c0c
║  1ee80ed44aefad5a5bf155c4c4745718aef83c1bb8e1ce29d3b1cd85129ae629b3c5d255c5423427fb146dcdcff1c2e5ef682b4e2117a5c814053d7a5f566794
║  2d3e692bf8cb227d0a7fae42e249b314cd5ed1c79e5eb0cc045b7467dfa52cbbf3976bba563c676e58c3668fbdd2d952385a678371a9f5c5a84205bdd3b32fc4
║  2015a85936612ba4caf293070c64821eaf6df3187e4b44c31082ddf3a253bc0e478286550968acd86bca5396d3b514152c13d398e180b266c0265244929d5297
║  c3e0e31a6685a0114bae6d516c0fb106849c335a7a0b8960fd643a4850f827fc941bfd8e78c636647c45bc3798e28ae4e84f0af03017ac927cc68d6b5d4b1258
║  c79e8f43fe4dbd5e5900ebbae0577de6f2e1d3d0680de44e183bbb585fc8191fd83199ea538785d73809e43a7cf88e7701616fe555a529a1f7c8625d8ef91883
║  2a6ee3852c0420efea3d79dcefaa635634d563a22aa4e0d2eb831890edad4b8bd79905a23a8f8871708873dd06cde48e298ea4a6adce0be1db8d542d71fbf614
║  767d8a91ae32776779c5aaa479a75aa2918185c5f3555dfde10b6064de3aabc372fa31cc0086ca7ee957b3942380459f2a536cc4a33b2693d831f2f7003a8f55
║  357c255b0784eecf348ed728f08cc35eef3b0358f8a282b2d689e9512c7b0fb00089ea3edf0a2adaae30868815b2522867198b485afef48c6d61a426efc1a8ae
║  17352867f6e596baee13e082d0ce7258b666b2ad3836760e971df308019e1171e20330f090d6cd9f45aca9802cb2e5aa86e24d3350086d2c0bad99a34a343689
║  80bc047c1082bb97a1753a0b258516bf5fcf43b80fe4056c6342630a832be9cd3b9cd9e5f3bd7487e81d21d7225dfa324b80457469417ee2ea686a481e06a4ab
║  c861392bb00524daee1554f3225873a66b5f0bee452f92de1581ce5f0bb9f00d5fb91b537e5c5a1420fb49d623b42cedcf6c013ed5e8fc269da52a9796fa4ef3
║  ce4af30953ef6f246b8a1d7a113c657968799a2ca97af559ba088dc4e04223c9c1535c7247698ba88dfb0f903963ec6c1689287c048cfca90ca0490b7ed90b21
║  7302838259014c5453b6fbb339700e2ae9208e0c015b7bdf63d87d45c82e7c898db68bc07af1496bfe43eb52cd3612d70ac1607c998f0f58372c34edf72360af
║  2d8eae0c55e3472e0eff8268a042bd091b7dddbcafd843c43123c26f23cfe4852342dcfd6149a507dbcd5a344b2fd4a63bbce06b2607bada424e6d4a67f3039c
║  f6126d3f237baf73faf6e9e1d469be228cf436265f1346a7e0fdb3840d8f0b0edb5dc98ec59cb4544e06dda63ed017d51e39c2a5f81b470dcf0b50ea5ab719bb
║  fdbd336511079d0de796f047ed71356c74fff563de62ceb65134ba9c6184329cb05ba8884317c5be69b8535548788e9c142e11f73eeca187f38e21b56b7090ce
║  54abe5424b8ea4f58e101e25c439147d6e27e8181a49666ae869db249769926bfda84c4e58dc99f73ff18083497f36214a9ce36a02b6ab9565d98c196b05a18f
║  6a839516a7b3909d48a9114b1ba0dab79a2a407a583e4262585b26924249c1327f43085989a91da0fe83eba58fd9a8240298da44fe4f0888c9d0b5bd65fd1a95
║  5862fed1fd1652b18642ebe292fbf198a09763ebf39a46e264d7aaeda90ba0accecc15d3a63a32dae8546f5ff10b2165ed39a61c00c7300f3f3d41ad45b7c9bb
║  b5b244533af1d5ef563565a679cacc520e314021ca3301472d0ea49180826d513df454cb68029b88cbd78777abe3836f1cf9050f5bf13052d05bf2694b43dedf
║  7b01f8d3ccf053377021e1039bc0965d012f17eb05ded8798ace7379fb28de695b4518931124ed949be83e24e45bd6b24fef0ffa897ce054cff30124193fbd89
║  8fae78a1edd6ecb8d2aa91599ce3968f591ae563b1d68d3529aec4020bfee2551031a4a8e31c1820c026c73445854ffbd34321cdfe6f26fb8fbe856eedb61b70
║  1c215560b4dc2336464b9cdcf3f70c6a6b707b85d1d9e8e9040a20476a9bd82a4b97a8b7ba02292e3c7690acc0cae9fc0b1d6094b746647fd2d5f10000000000
║  0000000000000000000000060e181f2530353b
╚═══ 1 ═══╝
*)
