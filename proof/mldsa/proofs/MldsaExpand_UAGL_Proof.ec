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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f75eee7518f26ebb5b3407f0191e1ccf59c192c2d67aa3fce2d5beda7336a4450a8c8a08f2987f900d4a5d64917883f2544ad68f91ac0fc0b59f6fe8076ad20d
║
║  d758e1d416420bbe3993cdf2d51bbc0f7142d7fb0f675844402caaa26ca6883938ba1a61c2c22e9f3f72861c4a5e2774c0c4e0ac8f0b99393dfd6af412b1f267
║  047dee91aceda5144c66603119dbf836266326e45f069bd545b0a9bf5bd1d5ecda588754b6e6a483c7e89bc8ca953eb158d4c41018d5683f75094a1139b1e9c4
║  c9251b7096316d6732ac354ea7f14f5c0a07ad23ef11d2a2d702862e67a05a2bcf37575933a87a8e5818830948e02784589e3611a7cfafdc5510417bbabe9c8c
║  47813321bb826e22359de8a3be7528b438ae8d3ea75ed548dd5bfcf3de5f87f7abad4b75847d0229711f70b4056634b99d8da5846e510e1ac8f60d6aab56727c
║  1d7b4af7cec1b847050933b4dd9db7bdfb103189ea7079e731a8a4d39b27056a751a66e1ece8978a7daa751e1cd326d64785018459a5f4bbfb1487107494875f
║  da7d2283bab7f941585b010d981caf48d16f4e5fe4336a1d37047cd80b6feda68059da27c8e90850437980e9e05859299e59794b096c180cde963c8165c8a196
║  ef2e7aa2ee9ca9d61ce6e370ae7ed2d9e48289c93ae5f2a71a4aed67573fa603e7872c1a03200348d5bbef4c3fbda7970a832f3b67cdf0c74438d6f5f3c39774
║  53948654595f21189ab9c747781a2304763ec97143e5b446a185c970d3ff50f7d562c2b6bf6390ed90f472f134e6788404d590d358dc0e007b37c349337c2578
║  9dd93280fed1a41158b63fd9f0aedbaac5a1851471584c8b22b4a61e118106b5e491ab457a1f37802c505e81f9703fbeaf0631208a3e4f8dcaa30156b0807ce2
║  f75f805f18b2cf9264bf0d982a421b65afd29c8293bdaf18e5544a63a9ecf148d8069798a6fb7d669a3575d014bc11fe2fd58e1a0db22f54eac01e4ef2b40c71
║  e7b496649e7aa93c9bc0c9538e61013bca7aac71744f9f24f7ed42c9f8c4b9fade8fb7684458e884efc2c3b2a8c7ebc5270b1ee36093cd16fee4d523a6a95157
║  7d2f0b16e50e4b6430618084a0dd8ada4326ddd705418a3c8cb2a99dd71748f472951f74c8d4a3bb495fbba7be05ff76f81f85442e714eca8f2c11776e51296e
║  e86fb85a892492b1a4c0efb4100fe2bac95b367d99022bada43d75d84948f9b62883bc8ee84dad576d67318ac52458999a8ca3270e448466a3b2cbdf1f09948d
║  f54b521d74f99d57ba17e34d76c21bcee52774f47a2b003a6eaec0abc08cad70827bb93e80c1cfa23b624f2ad5ef95192271fd8ef26c88d85249fb4a7f1197be
║  6ec5b42f4b1ffa179bd8eaa23c6cff9e66a495ca11a4a131bb17bbb445086d3d8f1dea2093775b2df2040b9d6537639d81922312ef7489feb8025be17c82d8b2
║  6bb164df44933e292abc9ecbfbd22e6508a5baf47b803c5fe467fa2b1e40b55c39e6253ea59e1b7f936650ac929d03524bd058ca146788a8edc819de8730adc8
║  27ca3ed533c1869ddec2cbe8b0aae10227aa0321be8bfc85e4947bec716aac177a742e61a81ae0c296895f406e140d11f48ef8372645acb994c7e1e490e37705
║  79b5fadedbd9bb08797a69b85e6201b8175a856f33ee1dfa5e00399360ff6eb521451acd3df1024de3e8302847eb032ffb33f0593d776e5ff8b7ce511da0c1c9
║  2458f67f232e9fddb5ac5c9430c65b5c0643f5a1400ab0ad3a0b4eccbd7f2058dc1ca8cf312cb161d7ade2e88e8d6fbbc467d8c36d9574fa8b66279d38c6b9fb
║  65b29dcfe9c1a38fd42116dad0668552465ffd16fb2fb105014ddbd2ffaa71a8ce2de6fe0996e2b73beeed2667ff922f7c5dcbd59407088ac8f397c618caa09a
║  cb9788b2a2450e223b6ce6ac449f461e58b750f1651189fc69a69d433ebcfa6db9a4a250cf0f0c3f92bb6ad1a46617958eef1c20aa74e3e1c81ca47a3c961f13
║  d7d9d0ad19b3b3dceb0473e9bcde3dc6757b4602642fe06a43d6baae68fe9f8a2643b34d2cd60136a8db6e784fef6ec5058810f2740244cb6544b7eaf90ae0ad
║  87e3de59c7cca3eeb26eb0c2be325e4c1b576a14158ce33db98a90048f6dfd3078a88c6397696de148c75cff104378b7af3de7085745740e09f6cdcbc908cee0
║  0fd5ac7837fbda441e2240cf476df1b306622d51a41f101a36c4d70c5a8b9100d08fcdb2e3ef00b7fb8a95097c12191c95d4314969471c24e6a10811da8bc558
║  e2b0542814f3f66999fc7638c06817dcc3535e226401cc49e1152f938b5d48a6bd988e4442303a1097c0f8efff8b857178fd284e54ca3b47a757fd2ff64d4339
║  6f04828585ba1ac7c355cb2e8afe51d4b792a012a5b08f3f21b7fa039e390a7fddd5988e673a786ecf28003e7cb0ef33889cf24ec56bc5fab6383ba91168f8ee
║  972671ed1e8ed764b053be61e1f471653cd18da68e91183420dc2ee0ad4ea9a6b2a30dd9a379e0009fc1cbd5f8a90019f51633ad0fb15e7860661bbdeb3a59b2
║  2394f3814954f3fb2fcae60cba23e52af3176158402dfcf5a9ae84c8596e6f8b8d900314bf1d70d9efc88adebd4215878b5b097f1e4fb4a8d830d97147544a96
║  402e4696012fc37974149c7729ba783ed730f1335e2bffca47f134ea502f0d5d9a3475c08c5ef7042a8ccdfa23ea5bac1f555353dcc58777170734d86287cdf8
║  a0d682d6c881e3e1d08495198dfd28ade96155279014355dd94552ca6ff3917f20da5c78371a6321351bf542fa3bcb55609603df46a45ddadb930b2a54e22fcd
║  73972e9cab0d2dd6c0a08665ca322df0588190ee6dfbbd30d932ac8c9114ec6fc782fddca0adb0a7e85d5bfbd2febc5cda51932d2bb8c6cdb3238137f865e987
║  29a27869bf96d0489ea7f2f23f7393e97133a377cec729a014f5e2e6eab817fc6e7227d22967599d3b25597160e2f96e6b0a92a86e688cc38e4b5937da97cda5
║  00041e1cc1931fc4e1fd982691bf8fa29530a35f056e6b6ae2f36705ee4663b09abda6c8080172214df0f9717870212a875dd05f8e60017e47056a9618f7a93c
║  0fccd7d10b50791956ae2e39eb3db1dd77124ae230512598ddb75d07654ec56cf9898db206161d195c4a4624049f64f8177b9f265c8b461a865191bc8bb5620b
║  738ee5a9959db2806671f7a2feca982a4a3d1d1ee286173cc322727a4bd1c51bca7894581308117fba73079012b41db36d8eb8546b622ded52f543eb06fa0f7e
║  f87811d45db5f3428b20b0f85e7ed8c3916ec680a9018af7f0735d92e1b30900268f6f6fe8381510ba01bfed1f928057f293e358127c75418a5a708a7b435805
║  854cda7060ab6464a3e9ec81833630f033c20a14746aec78588dfff4b2d9fddf2d0d0d35478a39ebe2749eaab701885cc187866b3072c7aebe976ccd0321195a
║  8dd6ee6d9a21ec82d1e9ebc1452bbd0d17941da6cc473c2b08dc3eff1a09a2675926780785bac38c6ad0f6f87e11860ca7f57141073a43d7a729c563cbd1bb51
║  f530072064b5b0e1dadd029ff313c469fecc5acc8c48be68f5ae95743a235eb2862c64c23b0f48d109b1b4a3b6781fa08bf5043dc3313a7e4bddb6c7d50ba4b1
║  519c67d10aa6936ac8a575eb4faec97f0ebf25060241ea505b77476c68c55001d1fef4c8c380c473f385ae0ac619670624d446c34a0b95d80660fcee16bd6b42
║  933b8da34a8a1ed69549662db145f6300f7f0333a44f81c84189edfdeabd6e4d5b341ccfc9b0f354b0e2b89ec77dddf782a28e1a0402e018390be198c9fdf991
║  d3400c0641febec5268dbd7c0b292dc0388606daf282809532968081339311d9abbcc2b1e61e5ce46a623bd46c75a5198fbf085c06c2f1e381aeef068e889ed4
║  3aef06202c29fcd0bcb5e6b01692c4de21948386069eb9359b8d06baafeb89aedfc29c678ad49bdb010b8101b51c26b538cdf1bb311ddf016184e0d603d353fd
║  9c034946e2adcbb72ab67f5f5c1f884bc00cd2ca355bb0a6c610c63719e8020da85457bf40d3eaa86ff536a7cc29662ce10686780634fc6e13d1213f8dec9520
║  6cbd1d46ae9425981ad661e3ef6f33e322af0c92fc818e8a37aeaf44f5c64cf42529ad3203733a7e275018479730a0d34d112c418f7d74147e944c404fb1f749
║  b2ce218ba54d9d12486f1088d7c6346774f7c14682516f6df450b3dc35c8dd0ba100b53899c884ac2365e16873cabb18cdc11255fc1825a3dff4506c03ffd910
║  4c34615e06e4fbe7c4e4aaa729ff350db2d143c7f412c05760a47c413ad52f3d6e98aa1fb6b1c99119eb9fd0b933a688630969e876c1aeb1d27cc4e82b786070
║  9fe128ddac18b2fe2ed64cc3c4f52807d5b383114618b9a068417f55b2396f0e5e27e2649d0d5fa6c7b44e69803271b87f3ca47fb9921a9395bc0bf3ef4d11e2
║  078179ec30e6750dfaa886a76c69f86383f106feb7ad6402cca6fa8aa78315285ed9132f435f1d27e9a96bef2cb9e9c215e386395f0ddd2427054ab0d2b9fc2a
║  8ff22e92f065a70a15ed27fc6d3adbf8b7704e6bafdbb983d5a571fd080c56618c21014999e08803f133d66192d93168e219dfae1af3b92fa0a0f48efa766026
║  35fd0de963c158058a8d3ebf434648d80a46bb04f86096157325969f789e6067eafa4dc9e78c85dbe8fe58e2c41290f1f0e58b12d48c93a095d53fa9f59473de
║  cda9b94f1c25d158b6ed52704e9ed56a6b098c8e76a67062657d1eb6fba08f5986ede17265c83fea83025efc817c7a8f8fa617e30ea1ac3c8f52dafd867852e1
║  c89da7880f2a1b70d420869a71a87f58afbb1c288b07b00739f0d027f12ab1ebc85ae2c3bb9bf8d45d0ff8344e9f92e1fd0f17e1ea9527d424f86a5dc9785321
║  5721d7e9d4826d6f06ac19ddba66961bcd007427b88f89334d27eaeaf4bbdab9af6d66565a39d0adeb97db3fa1bb12f2566f2acddc99f81a62cf57bd09a0dd11
║  d5e11589841a622b840dbc502f08dd13d228b073419a2e94fc132f0c94a60b7bc104e22b0be0a2aaf3579f7c7fb75ff37595d87405b9588dbba02c82dfe752e2
║  07a2cf6cdf2f03bd42122604855d77dc0484cd374f4c6b60c300f4339d107a9494d047b29069f90182a8121cefa0664dd53a56d5db020d880a9ebccec3e984a6
║  f310764f0dce292389d7b1a2de6cfb94d74afab2a8e0dd3e9e2b8e83e29be7c362aa5e34b633dfde14ea7f7ea834d2bd1e50a1b5801efb9c3422bc7c09b645c6
║  5a9f3888ce2a52e5f9cd75d964a6a776ee1d4808fb22bbacf1be79677bb4c03058d6782cbb107a5d6c994c0c8c453d0d1e2e62c14ce1d1353a6db711a751b870
║  bbd070eb464411d99b6affb1d1322040ff125e31ac3cf18be62af015977d935afdd1011b12714cb975709288328d3efd402ec39b6b4a9b9dc5d817c925034b9d
║  93c2276df9361ec499456999064f87698626d0452b5fd00ebff78e9e1e5f4f40a611f4f3135b70809552f3fb08697f114283a0a135b762652e39861405a9cc2e
║  68dca0a95776487e7925754136f7b0407b9047151d2995ed227e31441fb3b29811798eef18d7b598b7af13c222c33081c0c97b68679602ceea1ecb33d528b21e
║  829f00f420de31a389b9d5783831a53b68e59f457ae41b2fc05981d7c1aacd692709e02b345f47de18686a2597567260cee2e09a5c83f27329944d746f34c8bb
║  aef5a2cc5cf7b453afeda4668bfa201d45626fddc19a3da1314d4559dcf9c6b0d55a06a142c65b23fcec990780994b6d10c78768adf045904946147eeb7e044b
║  6284554bb1f07db9d98d0ba2a80f597505dbc30a474cc7966bb576b838c352b8f3485e49b3de669c03970040b78386bf9c040996b0bdee80bc35fcf79aff3e8e
║  ca01360843f574eca79a3eecc3c2f8fdd571acac12fe069f6f307b5eb0225e4c5dcb897ea2b782a67a33f4e279db6d49f195cdfb80cc8055936f30654c1788ef
║  22043025d742bc1e5050dd8d7af5b2fe6dcd7c56a4176c1b7a16c716ca4a8b4723d43cdf60f3cf330de5c75d7ee6861e13c245a9f4b4f5c2f78a68236c0560a2
║  788e46b6ff37f544ae221f6b4e060c03bedd3aca5da695f5ad92ec97efd9af726c88db72c759ab4dbae9c012f2daa8dbd23f6448ad64869f001430c2a2de8f49
║  6858b92a771c8fb5e3af396fc9c2038ef64415699b2684a043a1fde5e19d8ee2419dad387e203ea310b744444f1836ced2dd3d018badc57456080fd462e0e0af
║  93be39108538840785cc4cda718c8db19e9b39c69ad6b5aeda4b58671d9a07411e5466b469db2061bc3a30c95aea8fd1a6ce8821a768d76b9a46504675a45388
║  b3aaf11b1b2bad545e8b78478516821e5604c281ce2bdc62cfbd23d2d53a863f3606190e3c96c867bdfca03ef5962a68c56e90137678aa73a84396da0bf66a47
║  b0426bcf541d64da2dcdf41917e181c7cee05628905b80210d9f3488caf5b2515354abe5bcbdad508ee40188e8ed1896bc3d3cc090e0476c916e546dd6aba0e9
║  29b5c2ddf5132e3d547cb8f6fa2a3150ccced2d7e1454ec51cb1d5e2e3f2133a4c526c81a3f8131b2933758da2090e3f487db7babbbff4000000000000000000
║  0000000000000000000000050d15181e262d37
╚═══ 1 ═══╝
*)
