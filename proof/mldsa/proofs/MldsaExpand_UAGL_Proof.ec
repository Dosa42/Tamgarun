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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  bee4f6940c7596c661d54d2e8fb29c57241d3af8f1b2ef57efa43d5801b684b970ed6b9f344fdb2f64d3fababa1226204a3208ba04ec62c9bb2cfe1b96840606
║
║  73a7d5438a721c084366bf74b4f08135222f5bbf897e5f4f50d540d69688d7faf0aeecaba8e2c64ac7aa744430be97e4500786c20bda06044e021ed14ec139b9
║  2bd4fda52e08eeb0f9c377ac6736f499365d0198068fc719cb6cf8f308be17f1c9bab5a1f0957f1b83dfcaf5fcbaa27ed3f1d5d6e6a08430d959902fd90a1823
║  a694d6fb671ed1486beec0d0776e8b6a21ab022f47eb53ab890cc6c58c883a0b30feb4d2651f4764865575c005019381c448d9236e51dc3dc8e48ef59c0243f7
║  1dea69121cf3c836adb289718f1ebc6f8029692561a74bb52fa500fa9d691be52e21abf3e0398061b5ada792a31ae720f59e19d71190fda2730217d62b8ce4f2
║  26771d87233ae67d66999c49cb9377fcf277243e6edc6f409426cb8b7cd77f8770e70764eb167cd2261e2e9f90c7940721993c4cd49464ac8ee6af0937bb18d9
║  9f420d7c14ae8ee22bb909c86ab9abddab453afea641e07e31effae66c63382ca69c061ab2718ab26bf274b137f4624d2a313e77c5bbf5f0b101ae9fe4b305a1
║  6c167dc245c0aaa5b5292df0832bdeb1d8b08875c66713f88505216ea6d8db8bf0cf0b5d8469de3244533feff1c5de77fa05017ed03b2c05ee72754faa86474c
║  c8289d18900aad99379ba61c79437762353605179f9dfa635ee6521c12361bf0ff47b8c8008b3d2048bba99874dd80a29a74cb3e53fdfb55d9aad217add587f4
║  96dddb09aeedb69e43d56ab5bc6ce96659cc54284de469a6d6c88736e454e29a7e26bce536b09e60583dcc56ee1995a1999f348d1556f8f25a39be588fbc0fda
║  1393303eea1d468a0f4132ac8999cc341c0aa7e7f89d1b6ce98124ff55448877380697a8c84bb135a61cb13e03afa9094cd908380d76c80033a366b64fef0600
║  6d31cf71f891a93db03859a937c96db5c39e5e25df53622dd3f3df35fec9d3f6382046066af76d51e80271559fb24c8dfbda076d036fa2efb3676ef3df59f6aa
║  0a370d6ed1a0f746bd5efa139973c78c75e9642c2fd5073167b871415ddd026628a4bcdf7b6efc70587253a1e85c989210d1bd5d4cb61b028c37529383f26732
║  12c4b404ce4649ddb864155e3605e91b79411a675da5a60974d976b57dec09a9707ffae54777e97b076da1f0cac875fbca0d90d0cda2ddbf052638bd2ba96f3c
║  437b7b529e6845499dbd38d4f0ad778937354b14c02c8ebd91a705680bc32878b019c94c3937dea3c387978c1324dd56fe4ddec92bfd62257efc01990df863c4
║  6bcd1a14f0e085dc72edc184b348be99f2e44d8cabfacf41980fafb23891b3d71a8d994ba8a102a23d0d3f35ddff3e8f89c9de7a2e06e4d993a7a5da4f32343b
║  a5d767074ea4b490304b9e86bee6954da99023a7e2c9161fbde9ae54be58a87383b8b7c23c3f34b6818ee8a56886105c608e13abef83959648d9d0ee923c1314
║  436c49a8f3f33aeb64f9b0f2dbf4f78772afb8864a0d094074daa94e78f34008caad3b8f22b9ff83a832105d8a00fc392ce34476b484d7ebc4914363899ab92c
║  f1807c965ac60846a8f26f457fefef2a2231d5fe2bf0837ee26b7c92b2a33c4692c7912e090827947cf59ba9a770497b591b88e8728833b04e34082a984847b5
║  19c157ff7be2dddbfe1ad7b26f66c4ab1d3c0c6a3f7fe68eb2c4d4190b5df9727cc81140c8ce9c835256a840f18cb49894cd202885fb572b77f56cfbfbfc9bc5
║  f0706bd2d420c61fccf27f2f34b8533c26a4843e3de784a53394f12a8dccff6b454088599fae5c49db5f1829cde8e1c88001adc3192f98ea8b6639a145550ba2
║  aa219972b0d65b51c8cfb86d9af8a35be241f92ef3dc4287a06857c3eea4be0aec3f09860e177be67b4f0e8d5ddc446137ffbd61703c7afa6ff14b73a9c189d8
║  0e12ce41d8fa893170246d90e752b282e0ed172c87e12d11165c6c2f26407aeab69bff16bc15bd11e85996b6c6a82a2f4e80b2799a0f76146d1866faca726edf
║  2f60e2717c4ff22f9def4f8abd30fa09b583c45b20e4ac49887e8f8a703ce73e13367c6418dc50bf2e9d51463e1563ae5cf312d22b39ab94f9a499a87e5e2d09
║  5ef437ba7905b96274fee8fe95fb336d2cef5fb9f82b3d1ea8066521ab9aceee93c8a3bd358d4feaf8c028cce8f0c1b3e7125cbe8e5676cf93c057847ab090cd
║  3ee6ae7061cda93b8a2f9050023a0953e42380d8af4b1846d5a517179f4561b237e7a0b8da6b3912f67968c068d73861f90b0c11f5f3a34c4ee18e0b16efb562
║  de60f7db880ec61e4c5a945e02e2407721dc86f4b2a3c1b976eab7f15fc8fa9a027e47acb41ce2afd4b591316af75cc7ef7324f12218704114242fbe98c878ff
║  f64e1d847288ed3a5575985b63c108f06e0208e22c67c66ffecb77bb35a49430b1ff85130e7acc8557c7b890a2a01e06e8c56edc828fd19183b50cda541be738
║  a833a770b245d644a5142b62db904f423346ef395dffd219d33f1d6cf747b2697f8670228db65a03f26e90aaa5ba478fabba42fd42eff7e4fb23b4a6087927dd
║  058cd15d6b837e5a3985f11d2be7cd0d8ba2a2eb3db092fcad5e4cd69bf1343af18f6f44f7b00975e36da9555cf0b413efda5228872feaa028cf2b64913c3941
║  8573e3a1575a330d8afc6ac9b83de9705487670039de089753333d9b87cf35ea8011b8674d3793486b9b3a28df6dc949286eabddf7ff7720a71a83f8dce8cdf4
║  c161a8b09c4c6587c10a9d73561b71e1f07e1b5f80e358afc463333a9b6332a8e26ef7e486af93c24fcf4e9e3fc14118d23d7995deeb4655bc8f2ab0cbcdee57
║  032088589bbc6f54e9258b91df4341d8b054d549829840ed85c0c269730b84b74c75054e9178574adc342293d1c17478442c62c985d1b4c467bfce732c020d2b
║  c431dd612fdd1cc00ba015bb3c4f3b36e0b4a573625e9ec71c699b82a806ba495699638f6a87e78b3ebaac357e9fdaf130349f6f69f040f3d27abfe288613a8f
║  83f1da15f9b8e4b9094bf0bbe28d7cfcbb8a14f09d9b4e259f624aa10aa87f015bdedbd334be6bc0222780a8e48266468d3eb664fad13c02e5361b5ee221945b
║  4e597363b2b2bfc93f32191cc102d1fb6ecb6085be1c7ee6795367a818f760777858e5517e4c115cd5af853bd63d49549c783ecf325c1ec04fd90657b3a0ffdf
║  bd6247ec90848f89998358f19aba510cef893b0164666be3701213a8839131af8423fceb18ecd3e0a172033103d0a986e37c29cf82230e077b7657bcdf169435
║  03a83741f7a37b78e0c32cc46018fa0c7d0b3f6a6d253eddf91bb55507f020f078178b97b2192a128d9d31a6d3d728e7eb65dd91c843f0bc3418363263133f46
║  904bdde439d2c6e180cd3183a5deeb083503c3c68d1de29fc44e2a5eed0fe6190322f832f8f5978df81298589d1f7056148a4a6f8baa4446fd2c97addfd7ea7f
║  82969cc8fa279493eae7460b87105284f332e38e6c1adad5c7eaef1b0262ebf9ec10cb60958fdb740116682203510a236285e2f9abaab9d592540c7b98e1316f
║  1e674af5211146c069170ccddf4862f3e5e3593dc49c96d44ac6858b4df01d34ce8697868f7cec5f8009b6c4f0038775a7d441c96b9159570981d6d52b7817c6
║  1d512c7743bb9468f40f1921ddf5d47755b55384d1ab336f84e7897dd3e88a1b9e08c2f00bc1bb96b0e0b0f030274c5447e17e41b8f42e448b9f83d3dcf65589
║  630eec54f76c74b27b75e4800bff7d80d34431b32fd53239d00492703482cac512f3e7def31ddc6a637d0f5570b04d1174226c80c2281b3ccea35f6f2a8f0b11
║  37d5aa76ff88417ff9968fd10db6443c1ff3c029654d0558246d85425bacc5ba1f06f948e31d265ee1b7979e3ae7f933d64fda1d582dca2cc6a17a0d8ee4e693
║  c7def37aeb0b3fa84e70e6d8db32a1a33cff0d4e758990d2c8086c826b7fde53b6fc4d7c7dc6e73fcc968854338e2902a5edd7a8c26708335249a5ec0aaead32
║  8751473356502b945960cf9002ee772c7a9d9d6b59421b3d8fe2651586873a5a71edf9ec4ff6278e8fdb80782a8575a5801efd5180092800f211af133b2d7533
║  db39b9e9e59e5d08d0c22169204b3df68c00c0df3fe032759d5dd8f07539109eff60dbe3b7b68cfc4859d5284296528b76aa44aba38d9fdbbcc31e2cbb781c49
║  206ec60b6691e8219950a9244102ad716b256c66964118753673cf510182c56d043d4ca0aa13cacc96318a959d6d71a57ee371ef554b79dceab2c3fe6048b93d
║  bd9a4fb27b21be75d1dc4f823d8d882b0e3bb78eec78d0a0d01c8d65392a074d1fe9d7057a53cb1f212ca09b9499ade872eefb077b4ba8d664fbb356ac919251
║  4b892f0340047aa3295bcf047c2f48fafb7e51f30aaf9870ce92059156797825fe28c7de3cfe499d2a1d684d340a2a3e9449228280ad9a7a769448de8fbefe0d
║  6ae7e13cfd5552452ee2833e020df0d9fe7a315d1e72590b3427adcb93521331a3245dd20e01537f0972f38acf14fb23ac25d1ae2e8476771f3f55be154c9deb
║  3735dd5d1b33bec1864b5aad62df44dc9d6526c4e5337c555b11d74a7779985938209447fc576f2eb21f1e1cccc0e709702a7f60a33f8591dafeba63ab460034
║  284972330b02cb82aa24f13d14b1d07819c1dddb7b89b9277c4ee977acca480476233588ff955e75a413556acce7626d3b7e43a4e4467fe36df9a26e590c2ae5
║  777305995c7d4c775c26e2290e74c8ec7a57f0af42d341ae748765e8b6ce2147940b76bccfe90295be342636a443479e719d3fb00f19096943ca7fcc7819e419
║  b2ebfa07418ca5fdbaebe5413c3a8547d797af08b3af153b4462c002c9435ec87b4b3fac019558b9ea021b0931114862dfcfcc1d6f6a61b31742979dd365adc1
║  8e880274204c28687df4fac9737b4cd1e9cf231f37c01b96775f5232217485137daae99587f8bfdf847df11dfce229c2e4b06a63ebf306fe6ac16e65953ec661
║  e43d6c592d0c8e0780de42fdaaa4a7e322ba4dd344e9ea3dbbac12d5c760f8d6ec1f3a71d4758b4608704478b86cbb722c99f5a7980c85f2598e51b56fd658ad
║  e161cf481dbc67a24619f28f58518c9f07db2708273111685ca094bf74038aed7d887204958d779e7ba0bcf827d1686af8e01ac4a8762e8ba5c6cef9c3c823f3
║  cced335501fc09980bacaced872026075836b23e7327bf56a1f0e9304aa4178aec565761461362a806a8ae593c19b0e75a9925f3f2016a71849a1f649e8cd5ad
║  87c61f3d9a956c9ead17bcec4cdbb8f40ad5a38aade5c4223e2674252cc517e63b25ba6b156ef8aaa45fa9161de84a9ec3df78e78260717d92a008848ba06555
║  82684b917f61e3cc32accb8b4a69d5aaf38e38041a959ad38dbe61d09581e5f25f78ac243092dd89e796666ebe860437b23952f25440007b1186bd1925ea6390
║  d44372a1c28eb35218928ff3ee5d73bb5632e39dd40dcebf70492923a5782d77325ff3b34125d3a44c8a37cb6ffff8f0d1f44c40e2b7c2974f660425c817321c
║  cbbfacfdcc24c797cf3dc0ca1e1e1778d0b34986d4dd373c5a4beb5e0a7e261598f3c3442052e1a96ee7fa226e6364a5e1d7d981641e57d68f9e36059ae74f0d
║  26928ab7007151ff0ca406f3f97a3e57710b0f77865c15a4c4040b7ba6e9a062ad0bd7c47399346b1fbec4d2d8bc430068bac1c36c58e92f612a6917f4d0d680
║  10cb5acae585e6aafd9124d23532ba410293d105b490f8d3747657cd4428eea459f5f637019bda31bbaf81ffec4910c254a3aa3664b4433a2d38e85a7264b30e
║  cd129cf0ec3c1ca2b468e5a4d1a74d6c26dc4492630bab76250c1e2ba6900b154a02554ab500ef48420a4906529cf6672bfe26f5d6912d64ab925e2c6f0ec402
║  dbe57d518051322a2382f90e319ca1f3ce29e409651cc25466e82b51472b1102a7b588112547bd93a5e679e3fb303be773e74b0f211dbbdd3eca748dbfcfeca0
║  77354e90c296caa92ea2c4b1ac30203a6a14381c5cd54399aa9f2640af517e3e3632e7f35a4c9af8a2fcc87206bef5a520288959bb50bf04258099727fb50ece
║  1e83aeea99d1dea30fc09d71889f04c9682bff76797c24b54772293cc8088036726a1521fc22a9ae9a8ecb2d54cd29dfed895e6d8740218e0f6d09ec34ea6c59
║  0a57c008e84d9003efd3b299393c52c0ccb60dad2799f3b4b8005da5ac63f09fc41f5865ed122efa896c659ebdd6247a4b4a88c97828442ee51efaff2e27c8b1
║  9a2324472afd004474573e8c0cb20100f1c099296738a8d9883abb6b4e48957497f7bc98948decf6a569315a61387463c88d6094301a91ee9ee7b8d7675651de
║  be07559526792626d4f178789deca37fbb611604a3e75d8edac0e0ec9e022075f403c3fdec6789c85b3110a0428d7e6fcfda04e1fd0e2e2bcec3341597b0e089
║  0a1a306f7891b00f44538acbe57fbcccd2e4f30933382439a7bdd2162d3d5267797aed60616e98a9b8d525899dc2e5fe00000000000000000000000000000000
║  0000000000000000000000070d13161b232a30
╚═══ 1 ═══╝
*)
