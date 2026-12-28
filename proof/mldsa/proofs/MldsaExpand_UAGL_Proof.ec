(*
UAGL ─ MldsaExpand_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* poly_uniform_gamma1 of ML-DSA-87 and ML-DSA-65 against the entries of
   ExpandMask (FIPS 204, Algorithm 34), and the seeds of the matrix and
   vector entries of ExpandA, ExpandS and ExpandMask.

   nonce2_i2b     the two nonce bytes are IntegerToBytes(n, 2)
   expandA_*      entry (r, s) of ExpandA is RejNTTPoly on nonce 256 r + s
   expandS_*      entries of ExpandS are RejBoundedPoly on nonces r and r + l
   expandMask_*   entry r of ExpandMask is BitUnpack of H on nonce mu + r      *)
require import AllCore IntDiv List StdOrder BitEncoding.
(*---*) import IntOrder BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array25 Array256.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Sponge_UAGL Keccakf1600_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87_UAGL Mldsa65_UAGL Mldsa87Gen_UAGL Mldsa65Gen_UAGL.
require import MldsaNtt_UAGL_Proof MldsaPoly_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof.
require import MldsaStream_UAGL_Proof MldsaRej_UAGL_Proof MldsaUniform_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* poly_uniform_gamma1, ML-DSA-87                                             *)

hoare poly_uniform_gamma1_87_h (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  UMldsa87Gen.f_poly_uniform_gamma1 :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ disjN (to_uint _d) 64 (to_uint _sp - 1152) 1152 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a))
        (MLDSA87.BitUnpack (MLDSA87.BytesV.to_list (MLDSA87.H_v (rho66_87 _m (to_uint _d) _n)))
           (Params87.gamma1 - 1) Params87.gamma1) (-524287) 524288 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
pose A := Aeta _m (to_uint _d) _n.
have hH: MLDSA87.BytesV.to_list (MLDSA87.H_v (rho66_87 _m (to_uint _d) _n)) = mkseq (xb 136 A) 640.
+ rewrite /MLDSA87.H_v MLDSA87.BytesV.of_listK; first by rewrite size_SHAKE256.
  rewrite /rho66_87 MLDSA87.Bytes66.of_listK; first by rewrite size_cat /mbytes size_mkseq.
  apply (eq_from_nth witness); first by rewrite size_SHAKE256 // size_mkseq.
  by move=> i; rewrite size_SHAKE256 // => hi; rewrite nth_shake256 // nth_mkseq.
proc.
seq 8 : (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1088) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 1064) = st_i A 1 /\ frameN _m Glob.mem (to_uint _sp - 1152) 1152).
+ wp; ecall (stream256_87_h (u_frame v_fp 24) v_seed v_fp 64 _n Glob.mem); auto => /> &hr hs ha hd hsp h1 h2 hn0 hn1.
  have e := frame_o _sp 1088 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1088 376 _ _; 1,2: smt().
  have es: to_uint (u_sub _sp (W64.of_int 1088)) = to_uint _sp - 1088 by rewrite subc 1,2:/#.
  have h0 := W64.to_uint_cmp _sp; rewrite e e8 es /=; split; first by move: h0 h2; rewrite modulusE /disjN /#.
  move=> _ _ _ _ _ mem safe hL hf _.
  have hz: forall x, !(to_uint _sp - 1152 <= x < to_uint _sp) =>
    (u_zero (u_zero _m (to_uint _sp - 1064) 352) (to_uint _sp - 712) 680).[x] = _m.[x].
  + by move=> x hx; rewrite !zero_get // !ifF /#.
  split; last by move=> x hx; rewrite hf 1,2:/# hz /#.
  rewrite hL /A /Aeta; congr; congr; congr; apply mbytes_ext => x hx; apply hz; move: h2; rewrite /disjN /#.
seq 1 : (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1088) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ 
      filled Glob.mem (to_uint _sp - 712) 136 A 680 /\ frameN _m Glob.mem (to_uint _sp - 1152) 1152).
+ while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1088) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ to_uint v_i <= 5 /\
      lanes_at Glob.mem (to_uint _sp - 1064) = st_i A (to_uint v_i + 1) /\
      filled Glob.mem (to_uint _sp - 712) 136 A (136 * to_uint v_i) /\
      frameN _m Glob.mem (to_uint _sp - 1152) 1152); last first.
  + auto => /> &hr hs ha hsp hd hL hf; split; first by rewrite /filled /#.
    move=> mem safe i hc _ hi hL2 hfl hf2; have e: to_uint i = 5 by move: hc; rewrite ltc // /#.
    by move: hfl; rewrite e.
  wp; ecall (sqb_h (u_frame v_fp 24) (u_lea8 (u_frame v_fp 376) (u_mul v_i (W64.of_int 136))) 136 (to_uint v_i) A Glob.mem).
  auto => /> &hr hs ha hsp hd hi hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_i{hr}.
  have e := frame_o _sp 1088 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1088 376 _ _; 1,2: smt().
  have em := mulr_at v_i{hr} 136 5 _ _ _ => //.
  have el: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 1088)) 376) (u_mul v_i{hr} (W64.of_int 136)))
      = to_uint _sp - 712 + 136 * to_uint v_i{hr} by rewrite lea8_add e8 em; smt(modulusE).
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite e el em ei /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ _ hd2 mem safe hL2 hn hf2 _; split; first by smt().
  split => //; split.
  + by apply (filledS _ _ _ _ _ _ _ hfl _ hd2 _ hn hf2); [smt() | rewrite /disjN /#].
  by move=> x hx; rewrite hf2 1,2:/# hf.
wp; ecall (polyz_unpack_h v_a (u_lea8 (u_frame v_fp 376) W64.zero) Glob.mem).
auto => /> &hr hs ha hsp hd hfl hf; have [_ e8] := frame_at _sp 1088 376 _ _; 1,2: smt().
have e9: to_uint _sp - 1088 + 376 = to_uint _sp - 712 by ring.
have h0 := W64.to_uint_cmp _sp; rewrite e8 e9.
split; first by move: h0 hd; rewrite modulusE /okp /disjN /#.
move=> _ _ hd2 mem safe hv hf2 _; rewrite frame_back /=; split; last first.
+ by move=> x hx1 hx2; rewrite hf2 // hf.
have hb: bytes Glob.mem{hr} (to_uint _sp - 712) 640 = mkseq (xb 136 A) 640.
+ by rewrite /bytes; apply eq_in_mkseq => i hi /=; rewrite hfl // /#.
have := zU_87 _ _ _ _ hv; rewrite hb hH /reps => -[-> hr]; split => // i h1 h2.
by have [h3 h4] := hr i _.
qed.

lemma poly_uniform_gamma1_87_ll : islossless UMldsa87Gen.f_poly_uniform_gamma1.
proof.
proc; wp; call polyz_unpack_ll; wp; while (to_uint v_i <= 5) (5 - to_uint v_i).
+ move=> z; wp; call squeeze_block_ll; auto => /> &hr hi; have h1 := W64.to_uint_cmp v_i{hr}.
  by rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; call (stream256_87_ll 64); auto => /> i hi hi2; rewrite ltc /#.
qed.

phoare poly_uniform_gamma1_87 (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform_gamma1 :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ disjN (to_uint _d) 64 (to_uint _sp - 1152) 1152 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a))
        (MLDSA87.BitUnpack (MLDSA87.BytesV.to_list (MLDSA87.H_v (rho66_87 _m (to_uint _d) _n)))
           (Params87.gamma1 - 1) Params87.gamma1) (-524287) 524288 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq poly_uniform_gamma1_87_ll (poly_uniform_gamma1_87_h _a _d _sp _n _m). qed.

(* ------------------------------------------------------------------------- *)
(* poly_uniform_gamma1, ML-DSA-65                                             *)

hoare poly_uniform_gamma1_65_h (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  UMldsa65Gen.f_mldsa65_poly_uniform_gamma1 :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ disjN (to_uint _d) 64 (to_uint _sp - 1152) 1152 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a))
        (MLDSA65.BitUnpack (MLDSA65.BytesV.to_list (MLDSA65.H_v (rho66_65 _m (to_uint _d) _n)))
           (Params65.gamma1 - 1) Params65.gamma1) (-524287) 524288 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
pose A := Aeta _m (to_uint _d) _n.
have hH: MLDSA65.BytesV.to_list (MLDSA65.H_v (rho66_65 _m (to_uint _d) _n)) = mkseq (xb 136 A) 640.
+ rewrite /MLDSA65.H_v MLDSA65.BytesV.of_listK; first by rewrite size_SHAKE256.
  rewrite /rho66_65 MLDSA65.Bytes66.of_listK; first by rewrite size_cat /mbytes size_mkseq.
  apply (eq_from_nth witness); first by rewrite size_SHAKE256 // size_mkseq.
  by move=> i; rewrite size_SHAKE256 // => hi; rewrite nth_shake256 // nth_mkseq.
proc.
seq 8 : (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1088) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ v_i = W64.zero /\
      lanes_at Glob.mem (to_uint _sp - 1064) = st_i A 1 /\ frameN _m Glob.mem (to_uint _sp - 1152) 1152).
+ wp; ecall (stream256_65_h (u_frame v_fp 24) v_seed v_fp 64 _n Glob.mem); auto => /> &hr hs ha hd hsp h1 h2 hn0 hn1.
  have e := frame_o _sp 1088 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1088 376 _ _; 1,2: smt().
  have es: to_uint (u_sub _sp (W64.of_int 1088)) = to_uint _sp - 1088 by rewrite subc 1,2:/#.
  have h0 := W64.to_uint_cmp _sp; rewrite e e8 es /=; split; first by move: h0 h2; rewrite modulusE /disjN /#.
  move=> _ _ _ _ _ mem safe hL hf _.
  have hz: forall x, !(to_uint _sp - 1152 <= x < to_uint _sp) =>
    (u_zero (u_zero _m (to_uint _sp - 1064) 352) (to_uint _sp - 712) 680).[x] = _m.[x].
  + by move=> x hx; rewrite !zero_get // !ifF /#.
  split; last by move=> x hx; rewrite hf 1,2:/# hz /#.
  rewrite hL /A /Aeta; congr; congr; congr; apply mbytes_ext => x hx; apply hz; move: h2; rewrite /disjN /#.
seq 1 : (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1088) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ 
      filled Glob.mem (to_uint _sp - 712) 136 A 680 /\ frameN _m Glob.mem (to_uint _sp - 1152) 1152).
+ while (v_a = _a /\ v_fp = u_sub _sp (W64.of_int 1088) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ to_uint v_i <= 5 /\
      lanes_at Glob.mem (to_uint _sp - 1064) = st_i A (to_uint v_i + 1) /\
      filled Glob.mem (to_uint _sp - 712) 136 A (136 * to_uint v_i) /\
      frameN _m Glob.mem (to_uint _sp - 1152) 1152); last first.
  + auto => /> &hr hs ha hsp hd hL hf; split; first by rewrite /filled /#.
    move=> mem safe i hc _ hi hL2 hfl hf2; have e: to_uint i = 5 by move: hc; rewrite ltc // /#.
    by move: hfl; rewrite e.
  wp; ecall (sqb_h (u_frame v_fp 24) (u_lea8 (u_frame v_fp 376) (u_mul v_i (W64.of_int 136))) 136 (to_uint v_i) A Glob.mem).
  auto => /> &hr hs ha hsp hd hi hL hfl hf hlt.
  have hi': to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have h0 := W64.to_uint_cmp _sp; have h1 := W64.to_uint_cmp v_i{hr}.
  have e := frame_o _sp 1088 24 _ _; 1,2: smt().
  have e8 := frame_o _sp 1088 376 _ _; 1,2: smt().
  have em := mulr_at v_i{hr} 136 5 _ _ _ => //.
  have el: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 1088)) 376) (u_mul v_i{hr} (W64.of_int 136)))
      = to_uint _sp - 712 + 136 * to_uint v_i{hr} by rewrite lea8_add e8 em; smt(modulusE).
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite e el em ei /=; split; first by move: h0; rewrite modulusE /disjN hL /#.
  move=> _ _ _ _ _ _ _ hd2 mem safe hL2 hn hf2 _; split; first by smt().
  split => //; split.
  + by apply (filledS _ _ _ _ _ _ _ hfl _ hd2 _ hn hf2); [smt() | rewrite /disjN /#].
  by move=> x hx; rewrite hf2 1,2:/# hf.
wp; ecall (polyz_unpack_65_h v_a (u_lea8 (u_frame v_fp 376) W64.zero) Glob.mem).
auto => /> &hr hs ha hsp hd hfl hf; have [_ e8] := frame_at _sp 1088 376 _ _; 1,2: smt().
have e9: to_uint _sp - 1088 + 376 = to_uint _sp - 712 by ring.
have h0 := W64.to_uint_cmp _sp; rewrite e8 e9.
split; first by move: h0 hd; rewrite modulusE /okp /disjN /#.
move=> _ _ hd2 mem safe hv hf2 _; rewrite frame_back /=; split; last first.
+ by move=> x hx1 hx2; rewrite hf2 // hf.
have hb: bytes Glob.mem{hr} (to_uint _sp - 712) 640 = mkseq (xb 136 A) 640.
+ by rewrite /bytes; apply eq_in_mkseq => i hi /=; rewrite hfl // /#.
have := zU_65 _ _ _ _ hv; rewrite hb hH /reps => -[-> hr]; split => // i h1 h2.
by have [h3 h4] := hr i _.
qed.

lemma poly_uniform_gamma1_65_ll : islossless UMldsa65Gen.f_mldsa65_poly_uniform_gamma1.
proof.
proc; wp; call polyz_unpack_65_ll; wp; while (to_uint v_i <= 5) (5 - to_uint v_i).
+ move=> z; wp; call squeeze_block_ll; auto => /> &hr hi; have h1 := W64.to_uint_cmp v_i{hr}.
  by rewrite ltc 1,2:/#; move=> hlt; rewrite uaddc // /#.
wp; call (stream256_65_ll 64); auto => /> i hi hi2; rewrite ltc /#.
qed.

phoare poly_uniform_gamma1_65 (_a _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform_gamma1 :
      v_a = _a /\ v_seed = _d /\ v_nonce = W64.of_int _n /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      to_uint _a + 1024 <= 18446744073709551616 /\ to_uint _d + 64 <= 18446744073709551616 /\ 1152 <= to_uint _sp /\
      disjN (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ disjN (to_uint _d) 64 (to_uint _sp - 1152) 1152 /\
      0 <= _n < 65536
      ==>
      reps (coefs_at Glob.mem (to_uint _a))
        (MLDSA65.BitUnpack (MLDSA65.BytesV.to_list (MLDSA65.H_v (rho66_65 _m (to_uint _d) _n)))
           (Params65.gamma1 - 1) Params65.gamma1) (-524287) 524288 /\
      fr2 _m Glob.mem (to_uint _a) 1024 (to_uint _sp - 1152) 1152 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq poly_uniform_gamma1_65_ll (poly_uniform_gamma1_65_h _a _d _sp _n _m). qed.

(* ------------------------------------------------------------------------- *)
(* Seeds of the vector entries                                                *)

lemma nonce2_rs (r s : int) : 0 <= s < 256 => 0 <= r => nonce2 (256 * r + s) = [W8.of_int s; W8.of_int r].
proof.
move=> hs hr; rewrite /nonce2 -(W8.of_int_mod (256 * r + s)) /= (mulzC 256) modzMDl divzMDl //.
by rewrite W8.of_int_mod /= divz_small // /#.
qed.

lemma byte_bit (n b : int) : 0 <= b < 8 => n %% W8.modulus %/ 2 ^ b %% 2 = n %/ 2 ^ b %% 2.
proof.
move=> hb; have ->: W8.modulus = 2 ^ 8 by done.
rewrite modz_pow2_div 1:/# modz_dvd //.
by have /= := dvdz_exp2l 2 1 (8 - b); apply => /#.
qed.

lemma mbytes32 m d : size (mbytes m d 32) = 32. proof. by rewrite /mbytes size_mkseq. qed.
lemma mbytes64 m d : size (mbytes m d 64) = 64. proof. by rewrite /mbytes size_mkseq. qed.

lemma nonce2_i2b_87 (n : int) : 0 <= n < 65536 => MLDSA87.IntegerToBytes n 2 = nonce2 n.
proof.
move=> hn; rewrite /MLDSA87.IntegerToBytes /MLDSA87.BitsToBytes /MLDSA87.IntegerToBits /=.
pose L := BS2Int.int2bs 16 n; have hL: size L = 16 by rewrite /L BS2Int.size_int2bs.
have ->: chunk 8 L = [take 8 L; take 8 (drop 8 L)] by rewrite /chunk hL /= /mkseq -iotaredE /= drop0.
rewrite /= /nonce2 /=; split; apply W8.wordP => b hb.
+ rewrite W8.get_bits2w // nth_take 1,2:/# /L /BS2Int.int2bs nth_mkseq 1:/# /=.
  by rewrite W8.of_intwE hb /= /W8.int_bit byte_bit.
rewrite W8.get_bits2w // nth_take 1,2:/# nth_drop 1,2:/# /L /BS2Int.int2bs nth_mkseq 1:/# /=.
rewrite W8.of_intwE hb /= /W8.int_bit byte_bit //; have ->: 2 ^ (8 + b) = 256 * 2 ^ b by rewrite exprD_nneg 1,2:/#.
by rewrite divz_mulp // expr_gt0.
qed.

(* entry (r, s) of the matrix: nonce 256 r + s                                *)
lemma expandA_87 m d r s : 0 <= r < 8 => 0 <= s < 7 =>
  MLDSA87.KLMatrix."_.[_]" (MLDSA87.expandA (MLDSA87.Bytes32.of_list (mbytes m d 32))) (r * 7 + s)
  = MLDSA87.rejNTTPoly (rho34_87 m d (256 * r + s)).
proof.
move=> hr hs; rewrite /MLDSA87.expandA MLDSA87.KLMatrix.initiE /=; first by smt().
rewrite /rho34_87 nonce2_rs 1,2:/#; congr; congr.
by rewrite MLDSA87.Bytes32.of_listK ?mbytes32 // modzMDl divzMDl // modz_small 1:/# divz_small /#.
qed.

(* entry r of s1 and of s2: nonces r and 7 + r                                *)
lemma expandS1_87 m d r : 0 <= r < 7 =>
  MLDSA87.LArray."_.[_]" (MLDSA87.expandS (MLDSA87.Bytes64.of_list (mbytes m d 64))).`1 r = MLDSA87.rejBoundedPoly (rho66_87 m d r).
proof.
move=> hr; rewrite /MLDSA87.expandS /= MLDSA87.LArray.initiE //= /rho66_87 nonce2_i2b_87 1:/#.
by rewrite MLDSA87.Bytes64.of_listK ?mbytes64.
qed.

lemma expandS2_87 m d r : 0 <= r < 8 =>
  MLDSA87.KArray."_.[_]" (MLDSA87.expandS (MLDSA87.Bytes64.of_list (mbytes m d 64))).`2 r
  = MLDSA87.rejBoundedPoly (rho66_87 m d (7 + r)).
proof.
move=> hr; rewrite /MLDSA87.expandS /= MLDSA87.KArray.initiE //= /rho66_87 addzC nonce2_i2b_87 1:/#.
by rewrite MLDSA87.Bytes64.of_listK ?mbytes64.
qed.

(* entry r of the mask: nonce mu + r                                          *)
lemma expandMask_87 m d mu r : 0 <= r < 7 => 0 <= mu => mu + r < 65536 =>
  MLDSA87.LArray."_.[_]" (MLDSA87.expandMask (MLDSA87.Bytes64.of_list (mbytes m d 64)) mu) r
  = MLDSA87.BitUnpack (MLDSA87.BytesV.to_list (MLDSA87.H_v (rho66_87 m d (mu + r)))) (Params87.gamma1 - 1) Params87.gamma1.
proof.
move=> hr hm hb; rewrite /MLDSA87.expandMask MLDSA87.LArray.initiE //= /rho66_87 nonce2_i2b_87 1:/#.
by rewrite MLDSA87.Bytes64.of_listK ?mbytes64.
qed.

lemma nonce2_i2b_65 (n : int) : 0 <= n < 65536 => MLDSA65.IntegerToBytes n 2 = nonce2 n.
proof.
move=> hn; rewrite /MLDSA65.IntegerToBytes /MLDSA65.BitsToBytes /MLDSA65.IntegerToBits /=.
pose L := BS2Int.int2bs 16 n; have hL: size L = 16 by rewrite /L BS2Int.size_int2bs.
have ->: chunk 8 L = [take 8 L; take 8 (drop 8 L)] by rewrite /chunk hL /= /mkseq -iotaredE /= drop0.
rewrite /= /nonce2 /=; split; apply W8.wordP => b hb.
+ rewrite W8.get_bits2w // nth_take 1,2:/# /L /BS2Int.int2bs nth_mkseq 1:/# /=.
  by rewrite W8.of_intwE hb /= /W8.int_bit byte_bit.
rewrite W8.get_bits2w // nth_take 1,2:/# nth_drop 1,2:/# /L /BS2Int.int2bs nth_mkseq 1:/# /=.
rewrite W8.of_intwE hb /= /W8.int_bit byte_bit //; have ->: 2 ^ (8 + b) = 256 * 2 ^ b by rewrite exprD_nneg 1,2:/#.
by rewrite divz_mulp // expr_gt0.
qed.

(* entry (r, s) of the matrix: nonce 256 r + s                                *)
lemma expandA_65 m d r s : 0 <= r < 6 => 0 <= s < 5 =>
  MLDSA65.KLMatrix."_.[_]" (MLDSA65.expandA (MLDSA65.Bytes32.of_list (mbytes m d 32))) (r * 5 + s)
  = MLDSA65.rejNTTPoly (rho34_65 m d (256 * r + s)).
proof.
move=> hr hs; rewrite /MLDSA65.expandA MLDSA65.KLMatrix.initiE /=; first by smt().
rewrite /rho34_65 nonce2_rs 1,2:/#; congr; congr.
by rewrite MLDSA65.Bytes32.of_listK ?mbytes32 // modzMDl divzMDl // modz_small 1:/# divz_small /#.
qed.

(* entry r of s1 and of s2: nonces r and 5 + r                                *)
lemma expandS1_65 m d r : 0 <= r < 5 =>
  MLDSA65.LArray."_.[_]" (MLDSA65.expandS (MLDSA65.Bytes64.of_list (mbytes m d 64))).`1 r = MLDSA65.rejBoundedPoly (rho66_65 m d r).
proof.
move=> hr; rewrite /MLDSA65.expandS /= MLDSA65.LArray.initiE //= /rho66_65 nonce2_i2b_65 1:/#.
by rewrite MLDSA65.Bytes64.of_listK ?mbytes64.
qed.

lemma expandS2_65 m d r : 0 <= r < 6 =>
  MLDSA65.KArray."_.[_]" (MLDSA65.expandS (MLDSA65.Bytes64.of_list (mbytes m d 64))).`2 r
  = MLDSA65.rejBoundedPoly (rho66_65 m d (5 + r)).
proof.
move=> hr; rewrite /MLDSA65.expandS /= MLDSA65.KArray.initiE //= /rho66_65 addzC nonce2_i2b_65 1:/#.
by rewrite MLDSA65.Bytes64.of_listK ?mbytes64.
qed.

(* entry r of the mask: nonce mu + r                                          *)
lemma expandMask_65 m d mu r : 0 <= r < 5 => 0 <= mu => mu + r < 65536 =>
  MLDSA65.LArray."_.[_]" (MLDSA65.expandMask (MLDSA65.Bytes64.of_list (mbytes m d 64)) mu) r
  = MLDSA65.BitUnpack (MLDSA65.BytesV.to_list (MLDSA65.H_v (rho66_65 m d (mu + r)))) (Params65.gamma1 - 1) Params65.gamma1.
proof.
move=> hr hm hb; rewrite /MLDSA65.expandMask MLDSA65.LArray.initiE //= /rho66_65 nonce2_i2b_65 1:/#.
by rewrite MLDSA65.Bytes64.of_listK ?mbytes64.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaExpand_UAGL_Proof.ec ◇
║  kapsam ─ 21051 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4769e827e632f26dd6cf08453500003d062058aeb39a1c222764023eedfac31953482519866d7dac942713952e804a75bb7c954983a325cf0d13847e0c797007
║
║  af82fd52e751c8d7b9ecc5203f2a9dab8bf0e659673c273362c734768460472a8f7dffd98df95114b2a4ac264592e304e04388778963f6a64fa153b748241494
║  433db7de3a4d82d902a325d104a477894eb128f56cd89700e02044c6b6fd8c6704075dad71bf8bfdfd51a4297825a23318d539257275866c070ed89a493fe355
║  e9de43d09f0419ec6a9c41cb0cbad21ae73ad1d9d51f49190312ac278cbdd71661ea9b8497d6dab54fd731d5242aa3ff27171287ec5418ad234842a6e7f8a9a9
║  936c615dec3ad3bc1d23cc0304ccf3d31afcfd77890f97503f81f00f7c9ebdd97073a6c5413f1f9528fa2eff947cd476d4bae8f41bc5809566749c89dd67ca55
║  797efd1c08089ab4c16fc107d8610dc1ed2ecedb5e17305ab5b7b8386dfa88b468d7652a333b6764cf081e562db2c6f2db871dfd216bcb4794be65774848f529
║  cd201f9ab9a055c9e760aa4f0ef8f57738a543d8e3081d6e9615f3b376ee42d5ceea45b300d447a5d44fcfdb9dbd170e39683206582d019cc31b6f1d2c8ef134
║  0bcb2a47f2d30d781f2f99c942d595a822446de729ff6884e801513c84edd1dc2ee84635be7e829f0ad9c33e60ce4012ef1736ac8e4ee7fe71c7dca63bacea34
║  20dce15af0523955a239f568e08930775c756db18ca00369de567eacfdd8955dd047084c9aad681adc7dedf255d47419e24f2184d069fc604fc7d4da3f09476c
║  157f53b900b71454bb73de721e9ce57ef665b68fd8d218b55340a1bdf75a4cbcf6f21202d78130625e5a629a3260c620577377ed1597da9638416f7e6e39750e
║  f87249fba85e554340c608cdd874010e6d0d6b36b25c5f482b145b2f9501f4aaec69f3c57319ab6df60230d898329e96ae5bb14842c2a17aa1a36ea6c70b05f8
║  fea34be2aa69211e9adb5165dfa37ac04b284f0ec097ca02c23cbb830e0ba13019a2e901e4abb20a4a91caddd23b5cecb00c255177c3aed72b1a3e71e48b376d
║  b12d66f79e5b158ccf3fb8579a201173746d009d4acb92f6c91fc85059a35e7673b48a6df099c827cc343c3f93770f85f7c0b9cd3d5136a2971c4514352ace9b
║  84625974a96a16fa9b8ef0d58a7389d87f30fc67ce4f79afcfea46857a7191af00490cb8970c9229cedfc8657460d39196696093926b450e0301e9c5425fb3ff
║  72501b71e8673441b18bce1cc8c4031b631aac0970064e734fffec159e89795c305d1c6a27c2907dd1ead913770435884c4a000900dc45f49ad887022d759ca0
║  d66b35ce56864106cb2ba826631057e1bc4455c77f8d82afd05261a9ad0b3cb5ef066f8fe0ee57bf297eed3ab80faae69fff13900147409139c6c1269ac796dc
║  38d40372e30c68cdbb2691944b6bbd3f20383b74ecdcf84b1b2c7c50718b5ea96661fdfa0f6daa7865b1d4e6ea4c46f07e1dfa3dd6d216a8af76853495f0fd15
║  c5587012f9b51004869e6c65dd66babf03ccf39798464e7943fbd7ee23d9299b282038bcb39764c2b4064358c43fded186378413996c941693798474c6c67f4f
║  1b17f2d72f1978c4afd7ded9c8f9d66f0a5746c809530683885f55c3da2943b9b0d8f40c00c5f69bbdac63ec6dd7dca3504692d482e2ef9963c399ffb409b54d
║  5fda3191f690fd8879e0d187b12e9d0d5b68ab41d3c126d8e5d353c8f68262a213613702dc97a9ddc75f7b7ae459c118413d8775fa7b452b115503cbe09aca62
║  75b59c451c6c216effa06b7ff6897bdcdad081e35afd09bbdbf5747b964fa958491ac0772acd3865a408ccbc7f5ebdbe4ddea88aeea70202367846399f51812b
║  11ecc1eb6cbb2d8a93f34fe275d1ab103573eac1b104dacc4df1ee5d8fa69c3a2edf94de1e343eec6fc6dff97dac6625023d3cd7a77eb3cbd06994f5d1fb1843
║  19b9ef110d220b5437f85ba75bac9b8a514a6883d601700e6c76ad26a69958a2ddd2c536e31d1277847fd4c624dd22a6ce63b82c431ac260f30712bae18d6b11
║  ecea8a2b9feb1e9196b26cdcc89cd40173cb65e4dce254fc7a90282a0b98305ec205090b929740a6730ca01b75e578dcf1fec6be8b36cb8affe8d3abbf8fe0ae
║  0693db524d0a0bf534e370d4c7886ba10023828849d8ed24904a9455772b7d0d59fad32e87f6d48d52eb7d8e59c849a104aa75a8a58a0b176fccceb919941c2c
║  1605587f00ef616ab04f9a33d1433caa14b077fb56ce4e5251b3ce8284bca1e89300334ba6829e06238edbf298bc88544ce13d4c6b0a147e10b52c00edce184b
║  c864f843781e6ec90a5d0ca740789522c49b0a79ce31b84843162828b79a34edcba3762a0b73d24fd88696ee5c4c053cece81bcd3cc45ab4dd17cb63bdbc381a
║  0c8192a67d722fc19321609e2a0c1d06c251107c9993c0a3681f3fac17a7798ce266660b79a8208cf559bd2107cd036ea5db63b5db5b2a4c1b476930babe46c8
║  38bb96fca094035a4bfdd274b3a9c9f66103c4eea1365e52449ec42603d0c239d78f63f66a59f95a8760b7b96da5449238c91e8c56432d8874db99a7179626c4
║  e00427a6ac58ad3f71a8d215c105b3a0b870ef3bdfcce06031b2de99ebc6b72f0d0e2d3a557b5aa69d260a5adc2ec5458ae147f0df005d75023374439b95a37c
║  e342d85faa27437bc324ef3985da1ac73eb325e928ef7417358ecb001d8a061336636d500140bca6c18b4ea3542414543593b097ce45abc07dba004c47ac9f46
║  257a3a5149e93441e7be697921c1b8ce658485b003d58b7705394c5dd75f632eec03ad6e29e33c7b977a8448a5217c74a8121af23e1b467fb751f2af847d822a
║  aa9dc95f2a0fbf6b51649a1818634daf3faa1004b6f423765ed873770c21517c874373f3e393040d7229fe9f5d3c00d7469c3242eb777c3982280c51d5442410
║  68786c5e1e0c3c35dab427a5c6a52709edda66267da702d37649106772cb09322b3d0c23709de1c509946bad2b2562cc4ed1c810109a1a2364f9851be813efca
║  7d06edbc7ba335acc1c4e7d1c0e03cfd3fff3cd5015ce430418f2e95ddd0b8304774668264e6c6839dcfe09b3bbae423d2df5d50b173d220199f902f9cb95aab
║  c5aa5b6943c75f6050889119f63d915bcda17969a9aa7a156870f94abe71d6019faaff7d8e00a17ca3824266483ac02bce84379b176538d5c87af22be298f43f
║  1c34e443c3f4e5f0005f168400bd27092bf4ca2d93d92af819f7c3689f17b894be05d517d38c8770e7c19c94788578129aef069d141f8c218ea9bf7ab4909433
║  95cee6ca1652a0a39f1ee4381c648d8861de8cf5766ac841d5a4443e9c0265a8a975a8e08f1557de2f853fbda22d6bf3c0a9b600f14d02fa04ff0a8d9ee6a746
║  2aa2f4608615aefcf40b5d536743cc3f57668be5abe187d49d68807ac5c783e56e603858eb46244f91935b5ccc164a5b141c8b9a5609ba09ffe6def5879b0792
║  bd7471a8e78dbfcd85c50c06be51c74704601c44d0d016dcf2acc8d5b0f34dd8775ed23cc5716a0317f8f193a68c2f47cb4212e99447d368e0b047a66921d0b2
║  31e6d226a9e6ec6b0f634a8d0728410e34a2d8e8de7163d79d96a696371bf200abdea4f20e2d657e0297cc86df01c8598a2cbfadf4c42d6e97c89a1a840e11ac
║  bf5432221296927094b647c0becc5c9bee70a62daefd3eb6f918a0815f6246ebf027ffc61a4859cbc88f9fc98ba1452d5a4ec115dfeaf6a20a2fa7b2c7fcb44a
║  39e0f25b77ea115dd66055fede5c78072fd5b4abb115b08b87234eaa8f8c7b39d9c99379e5f07ba247d0ed76dc92b959510e5729134a289945bcfc444cedc94b
║  77a45a5d3d4077eb907874727b3643926e2f09b6e7d7269fe603f903b4e17158472418a2e0c864268c6311c029b70985484097eb3c52eca6262c4829f6fe76b3
║  44609696b71ec807bb0b1a4d2889d370dcc2ea10b2c5592bc26672fab9cf2a9bdab2f49e159ed699befd5395dce1cf41703aafe8e78fe917ea04cee90919cffa
║  4b53ff462dfa3c657e2f09b31745d7e7b62570e1e990fec903c1c66b91ccc63d51067522523fdf4f93b17b1c531a43aceadeb8ed7eb279dc0776adabbd3ed127
║  38592ff6bfe79859d81af5b7ae3cf54f4296f1188cc0c6ac2a1595de337dac4b98323953dbb56303dc99eb1b3f8a4ac59d1f7b255d53fdc2669b347e54497931
║  dace1a2c206bdb0bcabe477024e81b1f162f2ca3cc851f924647d88b7f3ca61c96a5d97baf86843987e11e9d191905759ffa72963709b63386b8ec6c4228d882
║  b79ecb47958c00806bdaa27c16a2210d9b7051405f90a83338ece32969cb343aac367957f8d27bd85414e8294b42cb585614dcafe2bdce523a54d30e801623cf
║  22097bba03dbf61e954f86f36ebbd5e8d2a3e0c387e00429706c16cf663e27ea3e279e62e8e2c6cbd61201c6854fb66439c397edbce433adf5f40be2a7bbe28d
║  8c0ffb29ee0dd573dddf023709f99bc06a876988c99cae9bdc8f231e378d74894d0407dfab20e9522886677b0db7e9c714e830957424f3ac3d4b2ff7a5a4f3d5
║  6b219484f60bebd3b38aa58af8ddb6c780f30a71ed57094d8df65f261213d9f09b8305b6d237035a90ca1462936e9f00b4dcdae016500c0439e7ca388e8a5208
║  2ee0fc76ab9c9bdbe1c0c74e1281a75758128136ce489be20135c31adb31f877b0c908ba70066acf6425fcdc3c466acf02aba1609eb6178c73d335f925e07d35
║  3f274085eedf74d0ec6adc715385aca4c5d0df0a19ef0d43e222d7e4355ce8340358127ec7f9a81591b8669afb7a94bbb56a1dd58863a0237d4662a5de459534
║  911232cb3d025dc92bf32f372207de8b79e3e6b5385ffa47ffad5120726451e36137b27f0102bbb398c096161f58dd51144f4a1ab152a99bc50ad02f8ac42fca
║  e34595424450cc5cb2a276f0eb26425085c6c5471a7160593750fa15e17650b519e0092032870cff3a521edf3519c04de527f88ffb2640bef85c3e2b38a09752
║  b362f8a4685f0b6ce1e2e1068516c4fc27ca5bffe904a13ec205ae3bc014b84d9b067b69c3a6ae985539278b697ae3b8cbb0c85627034ca995cff98390b3e567
║  a23ed5ca947168c96cca6e2ed53fc2d88b3ba69ff8d30a8dbc7908da886d9f11c0621301352e2aa0dda41612e699c9ba184529de44fa4256e05e92621b416f52
║  94502d470f985130ec2801b27de5fb60bd1c452d301fab5337a26eca3e981f647dadf77087a5ef111289a16a1baa57c3d78532f292c33ae4259374ec87420002
║  000dc165dbc5244bf23f7c5bc16c3cbcdab30f1794aa717e413b07490ea977019dac7c10e3960ea6b4cb253d86d99d5aa9d07c2f31993d98d7ab8578c8cfbd6c
║  f0ecaa91e170c456cb803adee67c9ee7a98987d0962586bbe067d814429833c202f9a4f4c7164361b56abbc092ef44df046bc1610797525e8916d01f77fa1498
║  a2f9866d529156a4d8d82010d99e34e1d396ddd61a9ea3903f2b357cb57421ad9fbdcdcc4382d65f92c9dc0ceef7f0d3ac48ff039d75dd63d8d6c591f3f9e312
║  9df346e101193752675f506dea5bd1859dcc64b1019d38444637fd4c3486d450e89b14eb0a4985149698d3c09cf534ededa31c771dbe0b658c51aa3f39792eb2
║  56dbd045d5fff9ba63926a83b6ad9354239d9d7d6591a397a1dd367fbc5893639252fbf57d86218b34aa54540977c5fec7b1043203fedd0c9f373773187f2e79
║  d757c6c58aba65e91e1476ab48ce65f5fb90471ad1b10c9150d235ef20d57a6fc1d1167ee274e6a39a99b51b8b66de4791cf37760c2427c4e195ecb9ee7c49a3
║  e65e12225c86e6cb08668df333e613ed4a433c10f267150f5ccab6006647fd37ab07a5fe82547b9eae81e9a36d6bd7e3e16893718b9032bd000a0aa256835e52
║  703fd6bc01f2ab876bd0a67ee8acb01c9dbe7b8504b92da5b55c0d8b721e7f9047a26a4d2eb33522f6fce35bc42f18936d6fdb894c40b70861f640e716aad190
║  8a84587cb72a296afcf7f63363e6256fbed989e61ee091fdd68e409e6c59e67cbe7a15e8e2efc6b26dcda14633bc341069ee529ef564de096ff7c1dfcec045a1
║  090d83e5d3267dc99a60fcdc080cd901cd368e10c44d3eb1157e96c1222f23296cbd75b5ac6884581af49b490f37475588bbe87f5096868a36182ee0c5b84809
║  49995ff16f5a7482ccc0c82ee46f449625481132456efcf7e706a7142900fd68e0bcc8fc3e0768490b666d1394ea9b41cb1bc73ab44546a8e13773d07e215aa5
║  e3af4eff7b4cf1028fe488966a23e43136bb2e60c1a7c0b4f31df1b14fc8523e782e3046f6e6a27158d55b77c512ab8195b699547f3cadc5f47970c051cc7df6
║  3e78f28e02a56ce5ed8fbccff0966bf539bc2a127e5952fde220b66d69dc764d9caea628949fb2eee7f20ae116bcb6fe001d3b727dd8fd43d706a921105d9623
║  07377b8ea1c50e0f486db9d663b60c972a395fb6c2cadc3bcad7dee5ea476166b4ccd9102a446a77e30000000000000000000000000000000000000000000000
║  0000000000000000000000060c0e10171d2329
╚═══ 1 ═══╝
*)
