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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e214d25bbe0db56bda447d2de0586277535879c3abe486e0076d334ce61d39588a2705f688db9690fed49701c971adfe3fa6d8c809ce575da05a24c5fbee4805
║
║  604a9649a2b508b768632a06da7181d8c9fb9e626c4aa8714427fc801ca70fb19e26f3cf8dd21811ec57b2124098e439368f4d69fa7ffe930dcb1bab05264df3
║  6354e246b72e198b6ab0568dfa9c56097cf42256bd0ef486cfc0a747f132fe481b97f1e1d34b6d67abf472850b565896849e20aeb9d2a0a4c6d56620cf4e3f64
║  01d07f3916d8d6667ba7570dcd4a06eb52a5f44de2d377a3b3ca45268a449257b15c4f8f5d29cd263f53ba8ac9bbc550e3235f47c4bca417ad7cd118e4b40c96
║  31cb3f855deb3068afdc8ee9445a911d13909f5f5d37099539d95abcc570ac9d878e717340b2a2a05ed8d076e39d43fff95092ee8241368962f1b0a2c0643e20
║  71eabad1b23340ea0fa063190fa6bda2cec0a0645fbbdf7c4f019eea5fc02a647bb35ee3e4024aed578e1bd5ca44cd26bdd0175569e8c915d6c3aaa10a602340
║  91ebb269d0467d6570e0c417ade5b893999422e7aa79872ea88eda2c43ea7c80664d01e533a1188bf65468a9cb51508017a6430796ddcd987106d7e8a25dc8a7
║  9de80b1d0a64245c79628515c0212896f13f689902a3bc43a77f8cef3651ac87ac34b2d3e4ca569ae34b3d2a302583f73a49f916cbb3224f216336b69c76461f
║  c2412c5853649ac4fc14b25513941ac2fc318000e6dc2b0717cd233185484417fa4fdf44354c662d7a6e193d86e922e7086156495c9cf6d931430e5fab6b5265
║  66603dd6fa7d7f8d1d62987d5e00a5da1c085072501c842362a6af466e69c65757d6bb1a4d14a77e622177e48378c3c26e23cd8278411168e171d816409f9812
║  4c77afb3e4fd9d8b19ed6e7149d16d07173aac2923bfddf2b9282935dcf3870a9c187d74cffc09a37d64991565fc5da082846aee5dc347b403436c553fd1ccc8
║  ac2ce57ac9eedb9c4bd6863b1de315157b824e7e2dc7278f88952e79b7a324b389b2bf2d24cdd844ec61f4261e763528c93599fe4e73dc046766de00afa87372
║  e4af727e723c72a9458c5182e74934be38ab9c146f58dd05149a308a5612408c8206dfa084abf27ff9e1f3fbf31467eeb60b4673036ffa98fc461ad0c9c4226e
║  70566819e3b2a829e1a18fc570da1b44b155553d7b2063a0088b207a650cdb23c59708e2ee76e8e99162bdf0caace95e8215eb38a0b3d48092dbf8bfc687fb8c
║  939b42db097d21673437d299fe025d287d42440e404c827f36f4932347d14c246dc01a575751ee5939a67b754557f60006ba75f259f9afa92452893a410146d0
║  40047fe8799bce6eace4e92b2a2eb2bf12a3b5f56a728757f1d2ebeee83dcd45fcf5ec58f3ac89ff16e87a2ad368a8bfe11ca834de8d2be43b4e37ecd5e86920
║  4c0f436485e4f2ea8f3f86355d5deb7d937dc0c61eb13d01fd43381b14579af7248dfeb887f5cbff5771b70cc2e80e8a228d98b682267cfb5ba9bb2f942223f8
║  9983874f909ae6e917883c0e394ce3b79ad2769aabb5f47702bed03548f23a754f360b6de4f4ad2cf7a9f241e1a61598755517f95889328ceb5572eede3f19e0
║  6c066013bb3154c8387840bd6aa1a405dacb75cdab5b6a5f41d8878164b530b88011f2ef22593b68f69d62a1120eb5cf1fc9c91edadb2e78139e3d7dce41fabd
║  4c27da51e306261c37a070ca045a84f4580080e700549af2eefceac2e5bc23bcd725b45a21fb3fae54e62ab701aed06c4b6257bcc113e5aa4eae1f6041294547
║  298664b74319fd357e7e623edba43f13eba58bda7a14ca4e00de20f5306c735d1408439cf0137620854b1b537b46b5cdafbfb6b3caf7ec219b031adab11be5b6
║  537b913260617518604ebce0c061e14c1259a8e87db067c73b9120cf9f80723f50409feb35e97f2f618206af4868f163c94e9f07c43e2b4704deb93c9909ab1a
║  d539d1e4e6107cec69f2ac16db4fb42880df0eaa21fb2fcab373902111eda56be1e29f9e03123422073c554df42f5af611254c6a91a495d39766053be4c91b03
║  afd9078eeb623bf50667c0856e629f4ce2d827dc7bd0a1884563ecdcca71893ea3eba7b357c00dce415da5351a493646107db8eab9c9b9d95c116871fd1c83e5
║  e15ac7db31a0cde7e78f69e4984f5cc15ac684bd0f2de521efdea4397599020c06c8497c0be62523f01a2ae164293595abd25ce5bd6c9c5e9ba64f0b3f6e133f
║  7c18cd875d045f105fbe2352ff07cb70c5a7d753740d64ce646eb521f92b72f1d4214e3dbcb050b39ea0a75f1fc35ccbe0b5f6297175ff41f5ff5b4cc41e91f4
║  0bc7032a54f1d930e079217240a2cc81449944b4981a09ee8b147847c4eefa971ee9124414bc141ff0b4646c634c4a72f59425b8eba921b74a38155fb1debdbd
║  9723f962b43dc8160baeadf2af6a3e005f435ee15f6a01b81caef5c2bdb262b6291be6937bb677e788df8273d7b723c692dcb714d414198573066d3ae22a8697
║  385df21cd005274db5f7c45bc613bd99701b02c8914dd01b15fbdfe578d6d6437a17be7a92422dea41e2753723182c02624d685a17fd4db89d0142bfaf01c0a4
║  7a23f4f53b5df3f6dc453983b455b3d77cfda6b1ce4a0b88c09c2d27578ee8273e84b4d7a32f3ff16cfc14d0abedc6556c0824cd06ceba90d586e5e70a5fd655
║  76725b235d5c94647ee739f172051d11e7c7b35b252d570caa2200ec0fc4b2b0f9686c0267a498fa3a0d5e9bb50ca19be34352369a5e2bac7bb8cbabe45b2522
║  fc65a87b564a179be883c88638796c925fde01c68e9d4d4c02bef88281df5d16b4c3700fa0e01fae32c1ff3a5c466b74cf16457273b452c88d67f91600bdcdcd
║  98171af18db613b573348728e5cd9edb7c46af23889d39de8ed457c8bbf7b6a3bf88f46dea1c79a2cf16e2814e7c3d8733ecf65e29f35f926b980df0e195952b
║  c2bb427b1e4e96fd6c80ed2e34c79f3e0603fdefc20ff21cccc3797b1e4c52ef13c559913475be351f39c63c8a328d143e34791ce8664174c87ec1e4e7022cbf
║  921354c4261065dd5a52f2ab1362001e0e0b0615172182e9ffb294470ef52b21d9fc515542639907b11bbd84f1ee92dfe7a0140861576d0e24a860d4a827d306
║  ed5f949d72e4cb4ac6280395b1c93e529a7e5a332921b294c4f9dd39e9df894b1004f2ec2fe85a4257966d0b64cd328d8b011ed35917ae419e7e86630f725538
║  16645367dfc37dd95de80489d885aad2b50f69124d79940147839d2a6e232b2a661e444260171c6962e81be1d2a0305fb81ce23eac49bf0517a85da83aa3b45c
║  dbb8c509b23b37a78a7a4c4db521c028892e6079471991e800535e99af72fcb0020a55e1fc5960c334309d092e8d522d3dd9ed798041c43a9fe3d7f60867c88a
║  cb395c95833d6ed5fcb59ef00697908b861b38b346dc3cf2e65cd38c6c86adcdac8d41a9c49ff10a0d8cf0f13f73f2fd88ab6e6699d74eb0b032a172dd02aacb
║  2bc3e624cd2adbc5b39dac6eb015497b1c6dbf2e9ebc498b397d7c2cdad7f84eb352aec4ab557ce4133c41876c5138b7ce4b8765349a10b9370f0731f18b7594
║  e48c99235ce18fb1d48958ad1d7dad2d6ed638757bb536e732a82fb6c755ba4b2b6fa254765b4f580fbfba2db7ccb5eded1e2fd6bee35c2de27361ee5dab5dd7
║  4945c4002724be700340827b19940255d46f8f5846722365a9a5b6e244b7e328be9fda06e522b035c02da69107eb30dde98feedd40311eea7f9aec962f9f1b4d
║  592878b82e910a610485937045763716092fb762d7e2c4b472520067d12643f2dbe82aeb9acb951df9d3112a21648d49bdf3590708a39bc0bb34fae12108741f
║  f11e6acb18908ef052e5f0d093c4780803e6c1d5a3efbd1c14b07499e201b729a2a703b6c6755e2e81f31f88c64faff8064feea7979b5a3ee751455a980a76b0
║  80bdc3286ecba7f4410e64dadc49fdbce8696a1924c83d0ea64747f3f697599393b1b85788a635d91251c28d049126f40c3a046f1f8b3b41f9812c746d51cb5e
║  e3cd884be7877c71464ed97312c3429612543ae613577c1c53969802cbdfe4fcf1b3b64723c5426e26edf485f4bdddf31fbbeb6071c91d6309f74fb042ffa852
║  9cf7f48592cafc2bc200caa04c47c97173d44438d9ff369118cf8fc534a1bf4e846297502bf871800385fca0fc07b5625a024347ca1fac46f8eae3af78cfe4dc
║  9fc4a41a30025406478946b29418295c93ddc237e0f7750cc4a4ab99c3715b2ba89b85bd466426645f597c92dfd630e40b6fbcc6e395955308930c984f31c3b3
║  ce6fdb8449bea682af989ea00ee9c682d509f4c44ab64b0ece735753c93427659db40daa5907e1e31192fc11cf1955723d8df7c7bac03bdb79fcd4b6567d8948
║  6fbdbabad1d59cafca310c1479bbd415dd8ed03cd23e44c9684ce2784ff673f6c6efc91eaea1acfef7162b64c2f1d45d4ab524d7b5960e79ed847cf858c5d06b
║  a6aa39d64c8670f0164c5d1dc8b1e1060b05d7959036d18c8e25533e57cd82771243fbc7aae00b27cfb819444c79c3a104fdb015278c5a609c4001b33d63f7e5
║  9c5ba6d668aa4199aa670e2585907377f7398ec5cd9aee45fe18ca87eb0f21828ec96d568405ebacf543ac270b1afec3b2de3fe9a2ce99722bfd031eb5670fd3
║  8ad38383bd64b6b8220c65f952aaf30b8669c61ccf202d4cdd0833bb2bae2d6372b7ec27798d7bc1af7d5a6df0dce7f461e0cddc38d2d1bc3570a2298e704122
║  0528160162b014216e71876527284e93db1c9806230f92570082197083e1de847d22ab5e9e4de2281e983f59e0fa65aad08895b5a994ead3b83d2263f068ea27
║  884808b5184dbf6f337427383f3340dcfc3628ad7d4e3be6a3be6ec41d9fe0f988c36cf0dc7b0b968e7c940f04f50af9cf6bf0e139c6c4a69a9f17b12908c9eb
║  51d50e1fe6191d610843c94e6f71e8d66bac07e582409d99be2460ad9ed53ed7efad2beaf053880cce47240d1885d5be74b1792cc9cfb3df926d60afc89af49b
║  fd39558867a1ef49c886b0b09968d4536f1ef55d835e292a7316326c0658eb4bbe9bf9af723371b266f6b0d87565f0a50f55fbcbf521932ca4cc475b4f774f12
║  a8773f58dc4265c7cce34db68c725031e7a206fcae5f9582ce61dc9e5ee20642575abcba65c74f5c0624ec1c227e84d37ae89235693551fcf960cbe4be076ebf
║  b9631b03c17f2c89f5eeb1581bd242e640528d86ca8d1daeda884c5244b62529c5e670ac99f8cea9200382b8f633a06fb27de767481cadf6d2c9ad9fb9749439
║  db1d82a3c351fc10b3daf6f8490803f939b494cfddd3da5afdd91bab65a04b9a19513a37357a9fa9ba97bc9363a68715f032971771354c02e5585c5387e3d15c
║  f6d6a459367ba5f99bb6d143cb71d4bc17149a393a4ff4e6a547387b83e3e156f005c26c1252edb028e9e96cf833f16d0b12b84fda0dbe0217ac9736947d831a
║  3ba6f200029298fec9be629412c1f51fe049cbaa76954a9dd03569e4d81144e4be25009bb26c1c21aa9f062f6c2827195706caa15760ae8ef561a7b94e5885ad
║  fe1f83006b1c8bfd20e54d0d60ac61cb689109e4fdcf3c50115592b02e47061c733460a9a8f188b09cd3e8ae9a8136e138c1776c065753a5d5a04f2c055a3147
║  c9dcba14519cda9cb4840cd4d3da2b4eb4d9ae12c8a3ec7c3d2777b45e1a6a15d2148dca33fbdba13535999a0780f38ec3488b49487cf097192256a81e5a4067
║  109fc3d2515c8819504e07ac3a83cef050840855c23c63819147f4a4cfaae741db89a5a97903212a889ae4c96bd5e67e65b37dc67837ff2c638c2b0d2078f095
║  97af027e2d4b0677b12f4f31a135b95441469a62b5b52ae9f6c70e57f9a686df9e4cedf7831a5b1c612fa416abe1776276b63e67d722036c202680c27441a475
║  e1f61d45375b792a5b1e8cb2e30c9d5df19f879f4abd13ef0ad4efa67161e8e8a4c73f50037f83a03343476090a488f5f65936dc65da3efcd45a61989cd5d5b2
║  0af2a72bd4d6c99bfeb4921c4e43a71b766be818dfb301823b9f9ea54b308b981451828998300b1acf928eaa4d6cde362eb95167b5d51ebcfdf660ee6d4c0b64
║  5ef59a786f310c5f7a847a8630305893565c7f04e7417a1ae3db31ef0998a29c064813f059de58b6432cbab022ae024e50c6b2598a243c82bfd144394674e246
║  113a7ea55b344a4f48c0b5b481e4d56d408c57d3176e874634a5435c5300f38f0142aa0274569970458865cb2f61995ca0f13a7c88421ae0060133f8c0303141
║  5bb7a589131a165668594776389aab29c1c66d299122a2921f185c5b7a94fcf3f7f5934744043d5c18eb1667988f3569de8963a1124811a0580a24ea553e67f1
║  42ad2f0ea973cdc429d7b52166766b6a76e359af4d2016b778af12687aa9b97f21acbef2933da4c78d2c6ccb9917ebd2886f0f188cccc3c09e42db6b0738de4d
║  010e274b546591dadcf0182c2e494b5b6167829fc2f0f65473838da0a2d4060a4951565d9abaf96298aaf6fb21245a5d62707396b9dfe8fe062c4f9ab5d1283c
║  8b9db2da000000000000000a171e272c383e44
╚═══ 1 ═══╝
*)
