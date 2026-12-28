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
