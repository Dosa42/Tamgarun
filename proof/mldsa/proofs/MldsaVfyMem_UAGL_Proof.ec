(*
UAGL ─ MldsaVfyMem_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* What the verification functions know about memory: the places of their global
   objects, the parts of the key and of the signature.                       *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaRound_UAGL_Proof MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaKeyEnc_UAGL_Proof MldsaPackHint_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof MldsaKeygenW_UAGL_Proof MldsaKeygenDbg_UAGL_Proof.
require import MldsaUniform_UAGL_Proof MldsaExpand_UAGL_Proof MldsaChallenge_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof MldsaUnpackHint_UAGL_Proof.
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaVfySpec_UAGL_Proof MldsaVfyW_UAGL_Proof.
require import Mldsa87Vf_UAGL Mldsa65Vf_UAGL.

lemma vm_out m m' p k D B a n b l : fr2 m m' a n b l =>
  (p + 1024 * k <= a \/ a + n <= p) => (p + 1024 * k <= b \/ b + l <= p) => vm m p k D B => vm m' p k D B.
proof. by move=> hf h1 h2; rewrite /vm => h j hj; rewrite (vec_out m m' p k a n b l) // h. qed.

(* flags                                                                      *)
lemma nez_b (b : bool) : u_nez (u_ldrsw (W64.of_int (b2i b))) = b.
proof. by rewrite sx_b /u_nez; case: b => _; rewrite /b2i /= ?W64.to_uint_eq. qed.

lemma nez_m1 : u_nez (u_ldrsw (W64.of_int (-1))).
proof. by rewrite ldrsw_small // /u_nez W64.to_uint_eq W64.of_uintK. qed.

lemma eq_z (x : W64.t) : u_eq x W64.zero = (x = W64.zero).
proof. by rewrite /u_eq. qed.

lemma part_at m a N l o n : bytes m a N = l => 0 <= o => 0 <= n => o + n <= N => bytes m (a + o) n = take n (drop o l).
proof. by move=> <- h1 h2 h3; rewrite (bytes_part m a N o n) /#. qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87: the objects lie in the 108800 bytes from _vfy_A on; s is the stack
   pointer inside the function, which has 96 bytes of frame                 *)

op [opaque] vgeo_87 (g sig pk s : int) =
  0 <= g /\ g + 108800 <= 18446744073709551616 /\ 1360 <= s /\ s + 96 < 18446744073709551616 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= pk /\ pk + 2592 <= 18446744073709551616 /\
  disjN g 108800 sig 4627 /\ disjN g 108800 pk 2592 /\ disjN (s - 1360) 1456 g 108800 /\ disjN (s - 1360) 1456 sig 4627 /\
  disjN (s - 1360) 1456 pk 2592.

lemma vgeoP_87 g sig pk s : vgeo_87 g sig pk s =>
  0 <= g /\ g + 108800 <= 18446744073709551616 /\ 1360 <= s /\ s + 96 < 18446744073709551616 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= pk /\ pk + 2592 <= 18446744073709551616 /\
  (g + 108800 <= sig \/ sig + 4627 <= g) /\ (g + 108800 <= pk \/ pk + 2592 <= g) /\
      (s + 96 <= g \/ g + 108800 <= s - 1360) /\ (s + 96 <= sig \/ sig + 4627 <= s - 1360) /\
  (s + 96 <= pk \/ pk + 2592 <= s - 1360).
proof. by rewrite /vgeo_87 /disjN; smt(). qed.

(* address of _vfy_A                                                          *)
op bV_87 : int = to_uint a__vfy_A.

lemma av_t1_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_t1 = bV_87 + 57344.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_t1 at_of /#. qed.

lemma av_z_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_z = bV_87 + 65536.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_z at_of /#. qed.

lemma av_h_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_h = bV_87 + 72704.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_h at_of /#. qed.

lemma av_wp_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_w_prime = bV_87 + 80896.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_w_prime at_of /#. qed.

lemma av_c_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_c_poly = bV_87 + 89088.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_c_poly at_of /#. qed.

lemma av_df_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_diff = bV_87 + 90112.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_diff at_of /#. qed.

lemma av_ct_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_ct1 = bV_87 + 98304.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_ct1 at_of /#. qed.

lemma av_mu_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_mu = bV_87 + 106560.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_mu at_of /#. qed.

lemma av_w1_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_w1_packed = bV_87 + 106624.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_w1_packed at_of /#. qed.

lemma av_mw_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_mu_w1 = bV_87 + 107648.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_mu_w1 at_of /#. qed.

lemma av_cp_87 : bV_87 + 108800 <= 18446744073709551616 => to_uint a__vfy_c_tilde_p = bV_87 + 108736.
proof. rewrite /bV_87; move=> h; have h0 := W64.to_uint_cmp a__vfy_A; by rewrite /a__vfy_c_tilde_p at_of /#. qed.

(* t1 and rho in the encoded key                                              *)
lemma pt1_87 m a k i : bytes m a 2592 = MLDSA87.BytesPK.to_list k => 0 <= i < 8 =>
  MLDSA87.SimpleBitUnpack (bytes m (a + (32 + 320 * i)) 320) 1023 = kv_87 (hT_87 k) i.
proof.
move=> h hi; rewrite /hT_87 /pkD_87 /= MLDSA87.KArray.initiE //= (part_at m a 2592 _ _ _ h) 1..3:/#.
by rewrite (_ : 320 * i + 32 = 32 + 320 * i) 1:/#.
qed.

lemma prho_87 m a k : bytes m a 2592 = MLDSA87.BytesPK.to_list k => bytes m a 32 = MLDSA87.Bytes32.to_list (pkD_87 k).`1.
proof.
move=> h; rewrite /pkD_87 /= -{1}(addz0 a) (part_at m a 2592 _ 0 32 h) // drop0.
by rewrite MLDSA87.Bytes32.of_listK // size_take // MLDSA87.BytesPK.size_to_list.
qed.

(* c~, z and the hint in the signature                                        *)
lemma sz_87 m a s i : bytes m a 4627 = MLDSA87.BytesSig.to_list s => 0 <= i < 7 =>
  MLDSA87.BitUnpack (bytes m (a + (64 + 640 * i)) 640) (Params87.gamma1 - 1) Params87.gamma1 = lv_87 (hz_87 s) i.
proof. by move=> h hi; rewrite /hz_87 MLDSA87.LArray.initiE //= (part_at m a 4627 _ _ _ h) 1..3:/#. qed.

lemma sh_87 m a s : bytes m a 4627 = MLDSA87.BytesSig.to_list s => hbu_87 (bytes m (a + 4544) 83) = hh_87 s.
proof. by move=> h; rewrite /hh_87 (part_at m a 4627 _ _ _ h). qed.

lemma sc_87 m a s : bytes m a 4627 = MLDSA87.BytesSig.to_list s => bytes m a 64 = MLDSA87.BytesCT.to_list (hc_87 s).
proof.
move=> h; rewrite -{1}(addz0 a) (part_at m a 4627 _ 0 64 h) // drop0; apply (eq_from_nth witness).
+ by rewrite size_take // !MLDSA87.BytesSig.size_to_list MLDSA87.BytesCT.size_to_list.
move=> i; rewrite size_take // MLDSA87.BytesSig.size_to_list /= => hi.
by rewrite nth_take 1,2:/# /hc_87 MLDSA87.BytesCT.initiE 1:/#.
qed.

(* entry j of w'_Approx, before the inverse NTT                               *)
op eT1_87 k s (j : int) : poly = basemul (ntt (scale (incoeff 8192) (kv_87 (hT_87 k) j))) (ntt (hcp_87 s)).
op eD_87 k s (j : int) : poly = rowz_87 (hA_87 k) (hz_87 s) j.

lemma hw_e_87 k s j : 0 <= j < 8 => invntt (eD_87 k s j &+ (&-) (eT1_87 k s j)) = kv_87 (hw_87 k s) j.
proof.
move=> hj; rewrite /hw_87 /MLDSA87.PolyKVec.invnttv MLDSA87.KArray.mapiE //= MLDSA87.PolyKVec.polykvec_sub_iE //.
rewrite /MLDSA87.ntt_mulmxv MLDSA87.KArray.initiE //= /MLDSA87.PolyKVec.ntt_smul MLDSA87.KArray.mapiE //=.
rewrite /MLDSA87.PolyKVec.nttv MLDSA87.KArray.mapiE //= /MLDSA87.PolyKVec.smul MLDSA87.KArray.mapiE //=.
rewrite /eD_87 /rowz_87 /eT1_87; do ! congr.
by apply/Array256.ext_eq => i hi; rewrite scaleE // mapiE.
qed.

lemma hw1_e_87 k s j : 0 <= j < 8 =>
  MLDSA87.poly_UseHint (kv_87 (oget (hh_87 s)) j) (kv_87 (hw_87 k s) j) = kv_87 (hw1_87 k s) j.
proof. by move=> hj; rewrite /hw1_87 /MLDSA87.PolyKVec.UseHint MLDSA87.KArray.map2iE. qed.

op vAh_87 k (j : int) : poly = MLDSA87.KLMatrix."_.[_]" (hA_87 k) j.

lemma nz_e_87 s : MLDSA87.PolyLVec.infnorm_lt (hz_87 s) (Params87.gamma1 - Params87.Beta) <=>
  forall j, 0 <= j < 7 => infnorm_lt (lv_87 (hz_87 s) j) 524168.
proof.
rewrite cz_87 MLDSA87.PolyLVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the objects lie in the 69360 bytes from _vfy_A on; s is the stack
   pointer inside the function, which has 112 bytes of frame                 *)

op [opaque] vgeo_65 (g sig pk mu s : int) =
  0 <= g /\ g + 69360 <= 18446744073709551616 /\ 1360 <= s /\ s + 112 < 18446744073709551616 /\
  0 <= sig /\ sig + 3309 <= 18446744073709551616 /\ 0 <= pk /\ pk + 1952 <= 18446744073709551616 /\
  0 <= mu /\ mu + 64 <= 18446744073709551616 /\ disjN g 69360 sig 3309 /\ disjN g 69360 pk 1952 /\
  disjN g 69360 mu 64 /\ disjN (s - 1360) 1472 g 69360 /\ disjN (s - 1360) 1472 sig 3309 /\ disjN (s - 1360) 1472 pk 1952 /\
  disjN (s - 1360) 1472 mu 64.

lemma vgeoP_65 g sig pk mu s : vgeo_65 g sig pk mu s =>
  0 <= g /\ g + 69360 <= 18446744073709551616 /\ 1360 <= s /\ s + 112 < 18446744073709551616 /\
  0 <= sig /\ sig + 3309 <= 18446744073709551616 /\ 0 <= pk /\ pk + 1952 <= 18446744073709551616 /\
  0 <= mu /\ mu + 64 <= 18446744073709551616 /\ (g + 69360 <= sig \/ sig + 3309 <= g) /\
      (g + 69360 <= pk \/ pk + 1952 <= g) /\
  (g + 69360 <= mu \/ mu + 64 <= g) /\ (s + 112 <= g \/ g + 69360 <= s - 1360) /\
      (s + 112 <= sig \/ sig + 3309 <= s - 1360) /\ (s + 112 <= pk \/ pk + 1952 <= s - 1360) /\
  (s + 112 <= mu \/ mu + 64 <= s - 1360).
proof. by rewrite /vgeo_65 /disjN; smt(). qed.

(* address of _vfy_A                                                          *)
op bV_65 : int = to_uint a_mldsa65__vfy_A.

lemma av_t1_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_t1 = bV_65 + 30720.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A; by rewrite /a_mldsa65__vfy_t1 at_of /#. qed.

lemma av_z_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_z = bV_65 + 36864.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A; by rewrite /a_mldsa65__vfy_z at_of /#. qed.

lemma av_h_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_h = bV_65 + 41984.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A; by rewrite /a_mldsa65__vfy_h at_of /#. qed.

lemma av_wp_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_w_prime = bV_65 + 48128.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A;
    by rewrite /a_mldsa65__vfy_w_prime at_of /#. qed.

lemma av_c_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_c_poly = bV_65 + 54272.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A;
    by rewrite /a_mldsa65__vfy_c_poly at_of /#. qed.

lemma av_df_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_diff = bV_65 + 55296.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A; by rewrite /a_mldsa65__vfy_diff at_of /#. qed.

lemma av_ct_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_ct1 = bV_65 + 61440.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A; by rewrite /a_mldsa65__vfy_ct1 at_of /#. qed.

lemma av_mu_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_mu = bV_65 + 67648.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A; by rewrite /a_mldsa65__vfy_mu at_of /#. qed.

lemma av_w1_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_w1_packed = bV_65 + 67712.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A;
    by rewrite /a_mldsa65__vfy_w1_packed at_of /#. qed.

lemma av_mw_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_mu_w1 = bV_65 + 68480.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A; by rewrite /a_mldsa65__vfy_mu_w1 at_of /#. qed.

lemma av_cp_65 : bV_65 + 69360 <= 18446744073709551616 => to_uint a_mldsa65__vfy_c_tilde_p = bV_65 + 69312.
proof. rewrite /bV_65; move=> h; have h0 := W64.to_uint_cmp a_mldsa65__vfy_A;
    by rewrite /a_mldsa65__vfy_c_tilde_p at_of /#. qed.

(* t1 and rho in the encoded key                                              *)
lemma pt1_65 m a k i : bytes m a 1952 = MLDSA65.BytesPK.to_list k => 0 <= i < 6 =>
  MLDSA65.SimpleBitUnpack (bytes m (a + (32 + 320 * i)) 320) 1023 = kv_65 (hT_65 k) i.
proof.
move=> h hi; rewrite /hT_65 /pkD_65 /= MLDSA65.KArray.initiE //= (part_at m a 1952 _ _ _ h) 1..3:/#.
by rewrite (_ : 320 * i + 32 = 32 + 320 * i) 1:/#.
qed.

lemma prho_65 m a k : bytes m a 1952 = MLDSA65.BytesPK.to_list k => bytes m a 32 = MLDSA65.Bytes32.to_list (pkD_65 k).`1.
proof.
move=> h; rewrite /pkD_65 /= -{1}(addz0 a) (part_at m a 1952 _ 0 32 h) // drop0.
by rewrite MLDSA65.Bytes32.of_listK // size_take // MLDSA65.BytesPK.size_to_list.
qed.

(* c~, z and the hint in the signature                                        *)
lemma sz_65 m a s i : bytes m a 3309 = MLDSA65.BytesSig.to_list s => 0 <= i < 5 =>
  MLDSA65.BitUnpack (bytes m (a + (48 + 640 * i)) 640) (Params65.gamma1 - 1) Params65.gamma1 = lv_65 (hz_65 s) i.
proof. by move=> h hi; rewrite /hz_65 MLDSA65.LArray.initiE //= (part_at m a 3309 _ _ _ h) 1..3:/#. qed.

lemma sh_65 m a s : bytes m a 3309 = MLDSA65.BytesSig.to_list s => hbu_65 (bytes m (a + 3248) 61) = hh_65 s.
proof. by move=> h; rewrite /hh_65 (part_at m a 3309 _ _ _ h). qed.

lemma sc_65 m a s : bytes m a 3309 = MLDSA65.BytesSig.to_list s => bytes m a 48 = MLDSA65.BytesCT.to_list (hc_65 s).
proof.
move=> h; rewrite -{1}(addz0 a) (part_at m a 3309 _ 0 48 h) // drop0; apply (eq_from_nth witness).
+ by rewrite size_take // !MLDSA65.BytesSig.size_to_list MLDSA65.BytesCT.size_to_list.
move=> i; rewrite size_take // MLDSA65.BytesSig.size_to_list /= => hi.
by rewrite nth_take 1,2:/# /hc_65 MLDSA65.BytesCT.initiE 1:/#.
qed.

(* entry j of w'_Approx, before the inverse NTT                               *)
op eT1_65 k s (j : int) : poly = basemul (ntt (scale (incoeff 8192) (kv_65 (hT_65 k) j))) (ntt (hcp_65 s)).
op eD_65 k s (j : int) : poly = rowz_65 (hA_65 k) (hz_65 s) j.

lemma hw_e_65 k s j : 0 <= j < 6 => invntt (eD_65 k s j &+ (&-) (eT1_65 k s j)) = kv_65 (hw_65 k s) j.
proof.
move=> hj; rewrite /hw_65 /MLDSA65.PolyKVec.invnttv MLDSA65.KArray.mapiE //= MLDSA65.PolyKVec.polykvec_sub_iE //.
rewrite /MLDSA65.ntt_mulmxv MLDSA65.KArray.initiE //= /MLDSA65.PolyKVec.ntt_smul MLDSA65.KArray.mapiE //=.
rewrite /MLDSA65.PolyKVec.nttv MLDSA65.KArray.mapiE //= /MLDSA65.PolyKVec.smul MLDSA65.KArray.mapiE //=.
rewrite /eD_65 /rowz_65 /eT1_65; do ! congr.
by apply/Array256.ext_eq => i hi; rewrite scaleE // mapiE.
qed.

lemma hw1_e_65 k s j : 0 <= j < 6 =>
  MLDSA65.poly_UseHint (kv_65 (oget (hh_65 s)) j) (kv_65 (hw_65 k s) j) = kv_65 (hw1_65 k s) j.
proof. by move=> hj; rewrite /hw1_65 /MLDSA65.PolyKVec.UseHint MLDSA65.KArray.map2iE. qed.

op vAh_65 k (j : int) : poly = MLDSA65.KLMatrix."_.[_]" (hA_65 k) j.

lemma nz_e_65 s : MLDSA65.PolyLVec.infnorm_lt (hz_65 s) (Params65.gamma1 - Params65.Beta) <=>
  forall j, 0 <= j < 5 => infnorm_lt (lv_65 (hz_65 s) j) 524092.
proof.
rewrite cz_65 MLDSA65.PolyLVec.infnorm_lt_polyE allP /=; split => h j hj.
+ by apply h; rewrite mem_iota /#.
by apply h; move: hj; rewrite mem_iota /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaVfyMem_UAGL_Proof.ec ◇
║  kapsam ─ 16464 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  bac05334e9548cfc9857b5d20462a621457f63a4ec254aa730b729b5ab4f7ca99784e59bd7720580467b62869136d8b7f547923fd89bd6a0b8a77acfdd893809
║
║  97cb4e158bacfb7349870b97f039fa04101a0c63f9524520f3887d39c9becfb1d543892f1e700c4e130f63d856617750c4eff986a49794a5143f815c6dbd64e7
║  51ac0aa15458dc75cede0af55986dd30a267ed51376f5c6f0080e5dc145c69829b441e7fcc2b72aa33d030210fde5c8392cb0c0486c32b1ecddef490ffe7845a
║  daaf26e9be58f0a565f1542ba90d9c412417ff5e3dde8f7df1e306ce2a8dffc9e4abda46750a9d593249a2e5b16b53afe76eccaf36aeb4f9f485ffd85d9eb582
║  b7acc74c8026341560405c9ebccb95bc5b3e806633a82b4ba80ba1998fbabb0e8276d50be39c51d74a4c763810d44f2d2661652839217893c09526c506fe1aaf
║  b49e8c0f773b1939585e8a5edbd41639b7f9112d44dbf8f84a7d48a8e64c9320dfaca71098cf47ed2405d8d1dbe24f9511dbd7bce868b7ccb60a6114887a16a8
║  872b476bcc7392459b84ad53586068d14b760fb5af27987a71988168828c03fc893bade87b78e72ad87795db4cb63bf7d341f0454a8df81d4401b72710031e24
║  f2efa1bcf82029bb37063d8ca704f9418ac93f652ba6e7886d6115f76a19d4cdca16ce4aa2f86255a83a05be3761351ba72800767f550b97bc53159664cfc843
║  0967294ecf5cf8a5430049224a05b3232c6bdd99c37cd1067c2d9247495706da0a4e03bf6ef5221b0ae5f6fdb171439df8223dceb9f3a4115779834698432e77
║  4782ffa03df9c53941ab36cfe73da819e0ea08a2fddb301e8c491dc3103f2c529c3ead62e0d724860e4aec224466cd3fad21de207964fe1d1e0bc07cb39509aa
║  f5feefd8d890f56ac3c7f8051efaaea740a5565aef5510775292bf20afeef0e69bbde225b001df1c96074a3127a8c03c52e1ad74e029275bf3e9963232a41013
║  17ae62c41e150b020c4dd228c440fc26421a798f3e238409678a1863c0d7c0b0f09b67a48e88dc2eaf10313700861a7b7d1179cbcd3efbfb417bcbb19104390f
║  1287452ae44119f6dacdd52ae166136b6bff8b311cbc65f9bf12428141fc5b56f1251eb94d70ed0ac9b202488bf3668543ed9da423325d0e0bfef614a91f412f
║  6317c37c03d70ffc5c78cab823855894cc0cde217b65886676e4215119955f006ff98b6b658a757adbc3a11490b91eb7ecbef691fbe870b82e66f7e4da241549
║  4e9acbed9032f25b9d284793271744c9ab9e4b393797444067d04c5783b3cdeef931cdccc94d847131df0c39fa8630b8be7fff6d79e0304e893fc8ae7dd26a3b
║  c7c6a2e348693ccf01c02ee371150668f0ade3ce74ed4db3caa2ee5be358e1e709f21ee5f427fc9f986e0adec92750d3b7c0ca234a0dec4808d4d20fc6155d5f
║  5d80d464613979422a52632d1c3b24134431b53fc5fdbba37cb261581c556dac3382d665a3f91d95a6015f1e32c86eacf7725d6eca882793c2650fd7fccec86b
║  c9fad9be9e8ae68fa272cd68176d2042b949799f520cf40d3f547065caf53b041d342e01bb3c68eb72b5a95ddfe553593918d6e8fba0867eb5fed6e4fca7ad01
║  58308bac81268d70e425875097265dc19a0ba5218cee18710f0307947107f1adc6525cb1ae28b37afb73c25f6d8c62f8643638c787d50abb5b0a5e9048d4f4f9
║  c4be1316ec8b1162daeb2e9806f89bdf10609e58a92d46d96e2a4a2341aae0ecefa552f0d807280e675fc9cb37853a84726c77a72f67219472aab307ffc186c8
║  8f33c13c9f1cbe8999b9d00668b485e925c72c005ebf1776b299224449b88c9ffa62c67a03814f9daef8b0630a7a601bcff05d41dc60e343a25abd5e08d00411
║  617a65480a8d53250ecc0dbc8de4283696923c9a2bde1e1ebf13db4d12c2a2b7649f05dd7bc6e6b762cdf28fb3d465c1838ac2e05e224678695167ea8b95c4b6
║  f2bcce62dbc9fe74d3acd72e65fef38371820af648cc5d680e2ffb7760b253eecd3297c119d6cff99107a2302231009852e3bfea11e800407504400f44a03cbd
║  75de771e936a0b223f71153cc2ac8c4daa5189a8929759baf8e37993664c663c163becc2b1b489fd2b34436c5ba7598c212c350d09851cc96cfa8051eda2b176
║  4b8c083a1cf2958405ccc902c1d51f40bbb33a85fd57b0b00f723a91dc192bc567e0f568f16a5482fa499df5b5c3a1d2c23b201c3a023a6aa020aed1d78faf55
║  79bd2d6ee30655b0df3ef4c591954fe17b5054b86538802d7ee37df01f032935e31810d5dda1686faf220ee3070d851da88b4eb1e00b063777f0e2ecc5bf305c
║  cd4e73afba1ca92bac221e338989c2bf7dc16d025bec5df27facf28d9228c744ebd0073dc7cf04f14001f913c9f44fa96f6133a2fa471cfd913676037af974c1
║  6d59477857b80f84a9604332cfb9292abfa95f3b5ae6976dbd028b136f40328f17c7644abfa522d8045a5276b80b98a834cbcb19bc67fb5f363631412e699dff
║  5df6afb6b0b798629136790136a814f9ce5fd59cbbca02fab31eb4a211ea8e976003dfea2a557ffe1a9cb29ae1ab0ebefa7701f5d0089b667d04ce38be9e279e
║  7f9a2a2a0f53c09b44e1d41ba099e0a112070b824e2b62e293c541846e2cda29531d38c98de4deb9251c29c29c735384dbcaf6e1c091198f0fc9694b8df6fcf6
║  582336059a0d917b7373e2fe7e88cdb84acd6247086f547210bc44712e9611103ad10017413f9ddd74aa30219da4aeb89f61c78381071343192bed8df603e6fc
║  76f1597433d10b9e66abb37c2cf64bf80aa77fa591c9fc32225a6bd6bdcceff8394ecfc9de2a928673de4e0e55800c6ff9c9252fa4263bdea617337f80ec6a44
║  154830342665f95ef7474cd602adcfa35106ab27490f9ffe3c0bef0efbba2a8b76679e9973f66155aec3153398673770af035845457138d4fbc27e794440ab1a
║  e24b72035b3701d5599071e528cba684f0a9bce3a3e5c995ceb1406cfec95dbfd9a2152d930b044e1787ee6b5dad5c95ef319b3f1e343922b206b58c1f0b12ac
║  30baaddf7de61fde6477e58ae874b3e25a9512556193b6b948219fab609410a814dedf4fef6ba13d870226ec9c428506da6a1b3c17ac7e6bf037a890c5dd0f27
║  33fa86697c0226fafa3467c06ac147d930080429122ba36c38a78da22de0675d924dd194552bfda325d8396fc3a450e5286eb956fe95a869d331a155c0cfc92e
║  c4cff2573e6f3a2a5922e0d7cdc2ff85a28b3fb4a1c003922959f2f1571691d256e00692c3250ac723f848eff97eb3b5cdd89257383f34395f4f52ea330da432
║  62b7a6fbd063af9ed3c4c8afb5499e114e0d756fa4a08b2c38f875c3256c8c0bd1823e798cf8fa47081c4ad2bcea6653a5551f08d2bf16663933b4d121faec68
║  8c4205167ff42f4f75e2641597fa2a0de1bf628a12826bbbf50223a3f8d62060e78886c751442fe8ff4a294f4d7af1322aaadd751809b24177261c209ed8c5e9
║  195dc189007c1fc7e0af63b5ce8b744677eac059e7a4b64bbe5ccf901de0d1d7948f7c5551f7079d5e7cc17dd44054c22b4daf7ea634e933d9ff29b6ade7bd36
║  3aac77a5dc68d77f6b8ad9a79c1d1087be637f9090202355a407fa542fbbf00a5c7d2a53d6ffd0d8de68a72e77318674ba67dbeaebd028cbf148ed71c8556cb7
║  7cd0952a11f62f3e07a1d34989ce33e224ff84bb78c496a2f498f05e77143d5e8dc95a00fdc8312504925ab80af595bd9554e44c3b161c02f125805bfca42b36
║  26c4fa568fd072fc313a317affa89347c6dd445b73c2110a344eb7f2227943130926b58e43da7843e1ebe99edbd1455ffd9c61541724993a9b61dccfbd2f67d0
║  2dac1e22b47b2e9c20aea61b5a7b1365b288310173180ee06642e0e8f7a4f23575a0fdee6347555aebd98ff21874f31e35cc341654bc469eb2d9a61913248f4b
║  28234a1ca716ff49107ededac3ee6d9d42337d7a0b64933cb9c54d37bc811e51d1c3d0d5a0cf953690bfe2bacc6610790c372788f5b0ec11adfb129305b3fd28
║  d24d3daf9f81f2e0a9260dac70f2613649258dac27b1f3427ebf8fa6ead7475b639c9830832d40137d9bc517177255fab310a13674a5cd7741da61edd3ce371a
║  eb2c9face306a800fd9b4c6d4d27444395142ba9e0cb8792e069849cd86fd7cc62a849141167b9cb3c06f023de81b46d6e57fdf4e1ceba8c8f57f2da3d2fc525
║  a857d5ebf46a22d97a3ebb3ecbce912764d67e667e37ec3632e56ed6be1f282a3b50fa2428b5e8c54c3982153971f5a6c05e22c5dff2905e573dc38d38383b35
║  10c801fc339d62004e5a3c27736e0812d66089b134cc6e2fe2d8518619ef2810e472978ba5895c294cbf602dea581cb44fd571c9f1e0f9b4e4f60644c0aa777d
║  5d004e1fcaee3fa5d16a6d99a3d98e58a99929ebc933561a1e74ec19245416ddd9e2c7b980395f77485efa0f34122636101ad18b2110df921ca62a8338717abe
║  38db0dddf9f4ef0c5f5cdf3478380ce1ececb3831cd86da88c1d2a6a633b2e4d4494ada38c58ae3b5b365ce20338f8af212135df46832688d8eaf05855d4b2e3
║  d2cb2592602c4790e48cdd6fd80dc0d4f92d6b193083020a5c9c6e5a194e4216ae3d5af6a17b83706aab3d4a553a120e3e1a4bac5c6acc02c6965f6c7fd143ab
║  973bb788939f67d6a03ac8f35b544e93970f37be089bcd9590e074cff0c99a029f336e406c7823524b041f8c37d6b25179e164f92ed70040ee7e40e57af67ca2
║  f548896f2ec5ba14ad46015a3bd3a04703c0f9bf43a64c6a4817892fd9c71862130c0b33f8b5b8adb9f12cab46dbde3436be0dc68212fa2dd245d87fba291249
║  5c61de2f0e84f8e6c517a9142042b8b8e926a12113c828c46f7c0e6d4468e872c20f7cdfb336269db7652baf5c31ba609182867d92dbd3d2660c463cc5455bd6
║  b09f8ed348bf5a5d4159bc4816e06473aee966ca0bacb6f31be4aad6bbe324b18c2b87d9324f64266ad4e5a2090fc2f8572c16b371794fafbbb22f2e6bec6cdc
║  9952697c94025817be8c8997a8ed675189a168e4802873bbe33667c7863652b9c5e918a3dbebce7de16fbac1683946b669e74288d86da014629e4170e92a473a
║  1c194c0cbafa2377c4030b4851095c23f8ce56869e283efc43b71bf1765f447419b60acd45bf9465a9999dd1b0f1c2bb74b084349438b9668504ce09167ba69e
║  3b9868222e7714cba5ff1bf7625fef8d62e6d7c357c9942d1669d726b634bb8e8a93a7e8463ebe0c6136f75cbaad114a2b676b74064d798e902f3bfc371fdf73
║  219adf3698ea63f30c86c30e1ecaeaac5398f11a3c11463ea2aa7bcf50f1cc5620511870ebda9a925b5c51631f23c37802b81ebbb602c17e926736f5d61fdc94
║  401f8090e9a72ad1515a6f438a2649952a939fc6076697e110833b3934ffce075e02743f07a2b7a4efae24baa2e1594667212f525b137a0ffb233b47236346c7
║  89b5b24dcad69e2df50aeba272ee7e5180c77d215bc0223331b9d5583751fa1e4378edd8c330ce9aaa502704b6cf7cd12b77c81db058eba00d89f0dd1b09c208
║  80e50716fb74362693b33b2540cf5de64b53b2ce1a99779580c8b426e06dae9fe7e9bf4db33cac6d2b690e549e768261afe3f89bb042f5146f712479a05002fe
║  50826c1d31fd0ebc90d854e1a2f855734718f35ecbcb8c21a0c4c7e37f02075dd73dfecfc297fb615157e633059cc019035f4a2d3b519891558d046a8765e8c6
║  3be9bc9b0eb986f715c37b6504a5ea7200f8b2602e8a28226d90ba66bb69e98a1d4e2cd9ae23c991104c3430d5f21d1532ad815f030edf77a653eddefbeb6327
║  5e55dc64685e48e38f8a5e1961707da7b4f791a5183adc2fa6c49e8ae74c25106ba56bbd2ed9e754616e7d58069f98b3ee1c203ad815b43dc8e0be903b82760b
║  2d22fd3b7c98073746316474242033d3154b8e693a3f5ebd26b27208a131871225f916e4ec8412af92cd294b79421b73ccdec299841e5187d93602b1b5fc9c5e
║  5e54893949055b4a2bbbfe83e2d8b056d9cbfc1ff4833cb18b8dfb83c79c64980c2dd59488f8d384ee55e55bb80bdfff1ed712c15033b26ba7d5f879cc4e406f
║  0d96b2b5574e03844a67ac883fe1e95f6bd51389b3601d40f3cb852206e280341448530dbcca2df262dae1bb33acf17d68f664cd87944b09d841a043d894b02d
║  5378fc82b08007ab72b8ddb41f9ff093e0972ca9e84cc315b8d538e5f78c1fac4f8889f929438db4cfebe50ade77d870a9138156533f44c4c913d56c9e0a9225
║  0735f8c575766a0940c99104697ca7ed9af7ae484d5582722dd033b5a54895f4ae380a8c227e7f0b85ebaf1b8ac0b7983540d177c70ae3c40c689bb7b543d607
║  91c25b91020bc1a50696890fb07945bb1851711f53b625d5cbbf47014ede2810a3663fb4c2025008e58ed593d2c4d2bbc26c6e6f971d88906943e8ee9d05cba5
║  378091cbcf116365a1b4b8c9d6fa263cb0c8e6484b99a9bf104f54585aa2ddff92969dbcdcf51e9497d5db07394d53627faff800000000000000000000000000
║  0000000000000000000000050e131820262b33
╚═══ 1 ═══╝
*)
