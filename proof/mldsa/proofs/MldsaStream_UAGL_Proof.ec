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
