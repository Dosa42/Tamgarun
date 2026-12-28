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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  abe3e300086bfe6fdec4292a6e83e85decb2b07213df9874525b1914d2d9e5c26f4c99a42f51eee58161b49a399be91100df31fe5ab021a3bf76ba2da4d7a50b
║
║  395be442c5ec37752eb4f7a3ad267ad2d2e78b9ea477ea212753c538f03cc462d5aac522e41cc7fee983ea2545c831fa174f2495a2865173f873dce20f75f2f1
║  c68a1f012f1af66fde2937938dcd64fdd20e41d8f4b68fae5cd59522a2b19ca3438a2b6ad741c08268e7c5601033e460953e2d4e1a6df1ef7dc7a3a03b458f40
║  38424bc442ed23af7af76e9e6430f6db1b470b6fa45ec46fcf67cee9143a9b2db6a3fc4d78ded39e43476c9d92cb1e32aebc40a075e01031d2bafce48d5c28b0
║  f359c0a8da0ee43cd3570430322991fc937f947778d70005265986b61fc36661a9ef67cbf992c251d3d9a4d30cce7877b0fa7226398a0162ef304858de722289
║  e0a5aaefc7dc67cbc333fac88e925f93e068f773718bb95db4f9a42906d16904a478425ec3687f53d208d434f3277409e3ca4953792e0b5573c832e35ce078ad
║  f345282655f6b229986e1a4add6e557ef0755f5b0e6bf9b9d7d34e1a71624899786d700b6c5684411c4eacdec8953187669c8b678c8156b5ac1ce3c50ef55fec
║  a168ff08a6730272ed247af841a76e21703ff04147e32a0c4388d122316751bc42a2d3b6a81721d3ebbb1aca4da323d5c3cf87ad40dcc5aa4f22f065266b2678
║  975ec552d98635d7dbbad22b89e84dfd4c9367afbe03ba31e5227856a24d783d7bbfd9e007e7525823e1a80465b408bf3328f21bf665443e1621aeadcf697002
║  1b45bd91787e5cb88ce3e7d22c0bd15b122f141f03c82caf7fe94a8fa39b64fc9cd140836874c343cdc89d5ae8208773b11e18e34cd3fde3d01e8c7cb38a7c27
║  2d11fb8c0e1bb6453a6bee7eb9017a0f86b8871f316f11fb96ad79ab5f796ded719c806a926fa1446e249f214c5ab705a8128b86dc96f77963f173857e4ec3ce
║  8856d8a72d6eab82f17811436da76a6ec88c051e55336362f22979864b2cb48c0b4a1d16f5e30a4695847bcd7af47323d01528c198d50edbc0f4a18d43f52fa1
║  602215a99535c0791b2ef648465ea34e323a4785da0bcac0a70f8671665c7da137d19ac98f29238f0b4de1c2fb98ff323a25df537948139bfd6c90712b1f7b50
║  40f4699794ff4dbbc21128d2e854d17ca208d72d00f2d08f7c2ff42ae8769d00b668220914ba318b80dd93236f8e0782b59dec0eaf84a636cc2617e1b8fab187
║  7da41a5409ba2e7c35bc120733db25cd0b6f09429bad4c426434481fe93030d175b479f8525377b65c55539959f893b0f2cd05ab75ce39b394909a968da79bd7
║  c6166c6e34e968b16ed6c6f2ddf8c606de57b52c752f9abd37560d71ac77ed97c0c0838f6166705e0487cd23c0262c74949c0e231a185465c200431c7f30e598
║  a0734281b565a7416a7de21280575b6f1ef46574bd6ff79c0be0c52a76af545294bc80a56c8e7b0af0cbb71b71070ca6fd33598b469249d2caf9bef98833f9d9
║  e3add698f746a7cda5d713f992dcf4374bee82e312a36b7b9480991ead4f7bd0d3ad5ed723f5878c59e02b23ca14bf811b612ff61712c59ad3b62a6c7241ebb8
║  0f1c2430f0f5945cf1693bb25f2e32e307755f3d5d39e559835a82902b0ff325bb84d870265d0aaf17b2d05be31d7a7ef0674f78954816a9210c0b9b33bdf5b2
║  f34509280066dc4f9c83f2e85a1f40090a90ef9788faf7700440ebb07eb9eb4e56801bcd675bdff2d70ec938a798dbbb412e7f95d4ae37875f6ae36db836b497
║  8e2b3a3ca296caa7af15f66e47f26ede4b82e239533bcae6b2891ab63b7f976f14fd8f881138b8dcaaa5f37d034b4b5942c7c97eea7d30d5163a18626c895e35
║  89c4bcd72df9e7c8b8a3498bdb39ec2bc645b6d3801a4ddebe99f6423a7d8f693ba38d4d87ab5b96c1028626d5affecfad4c56879e3917da3ba091903cfc93d5
║  404351c4c91604ea5822f06ba92121924be575cfddaaf475cbcf4d46ad09c9f97587399722125b2d956b6d0fdac9cd2dacf3958c695fe50b8b83ef58b292f4c5
║  a90b8026db5b1d9715d050c9c28f3c26ffe276a11dfc3c52b9f8c2fce89c31adb7e87e87eda32d305d2e9974e1eb9769392f469de5e956b81985cd039c88b409
║  56e54677f905f6cde2396de41dddd318ea16d5bbb5d86e97fe54a82f53f4e49ba851544f964aa1101ab7c5be7df5935100c6a44a6877f0baebd2d4d455491299
║  6fc07fc52f0f501bf5a58a011999161698c913d0237f479ba06b9899a632b17bf0312d5ec4c9809d6dcf8430ad51db674eb36fe24c98671f606fc8f306d22a2d
║  5bbed69d00326c66fb9bb0e646a5c6016aa5ad17ba31e8e15c24b2c20a2a54ff19039a29c48dbe5ccb53d821802b89306c01f15788bbd7e60d427ce0b07c9547
║  54f9665a8b564b888057f35f9009c4d3b01a1b846f43bc3591f848f62b6d26d0c3fab41c352d132845a6c7bc5289dbb3fc78f900880fb5a10376c57e9278de0f
║  99572c49bc602fea82af92a2aed2f8ca44231f57e7c197ddd9de5b2db5a5289dfa2bd7ecf3fa264b17a557262b5430b9281776543dfc1a66dca9dc57c05dce5e
║  a98bcf99e7afdc8210bbce3f4de9ebb8279109772116c507d34c70763f69e7a4ec7a11f75150c8f7dede3ce9e444c1b819dedc0fd4a79eece04f0bebdd739c09
║  4c3276e510a6d89653a5396b72184b909d4f5d0d2ae619fc1d22234be4569f4962c308a01840dbb4719bfa9fc37fb72fc7ed32103a05fb7cb62b81f2731f900a
║  340ba71a6f53ea31f1f23e1ab096486be9d1114d1a8d3f110446f05c74544e27925bb65d1866e9fd1772a8f738e6950b1b9dc0e45e3c9c1e935d44b315cc5209
║  b15ad3ae9772039f81bb3b156e202ae09b5f8ddbc4ca839f57e77970f864f0f611447c793f068329acdab8a569d9dc497d735d10bb385db22403a69b2cac39ba
║  9de00f893c31550341864b46af0ae898277c081e533f3a3cb55a996b35cccd984da49c9eb06e8bb2934a5fbc4bc7ba4f095bcc7d9e63bf33caa5665bc57e7157
║  c23168f27602c2b630563ae7f23aabfe744293e0198725982291bbc4584c2092f965a2906cb47efc065b3860df986a9a1d18022a58b49322bf146df5acfff70c
║  42a56bf0d0a475b99753f4fd104bd83520bf55750ca47d7eb6a7069a556317d9af2284821c74303a5d0b3d08c130aace0f08a902c14dc690d71cced803bec470
║  39338a649c73bff5b16ea7e9017868ce9264bfa315f574549053a9f434f4051ba57ee7016bb2bf7d642ee45488e84b192243440f54a5115ad8e41218def98089
║  b7f28d0ce440d02e30b54359d4b88833da9a7e93cd0cfed808cfa58dcfdc8853011d4311197670d9bed4ff6d1617a5a7fa43de9802e16574b4999751c1174400
║  b843f00c137dce6cea199991d95a712b8d86204362d442c4402717f7296cabd139dd711fd6629c08e810b4a4ee2d0adc6da2ea17fb5864bc77e863cffc967c12
║  d7cb6e7f163a4cee3c5072c2d6b82dbb522ea4b1ce5d11c8f4ceb94ce39b25ebac0ee390e1613f0aeb8cd1bb3da0896921d13e3bb83147fdfb85c4ac778ee41c
║  f91e7d30a5e328019b11153c9e76a2c13acfa1ee5c4c28398ecacfb68691f40f6e53ba654459f0de3b2b6405733a330f661db7fcc311a0a1b5ac25f94d513148
║  b2e40f1f0b00657f6ead9635398688a6831ac31404072288d2c861b27eba5475a77d4d64a549c559a446603c528c6c1127b4d26f7ab19ebcff57c8a7959b5be4
║  a7a08a7e901594de54450342caf3a8841fb45a518a7fe075412dad6e7537bc1423003ac828a81512af9f3394f2f8d6f5b72d1781fbc41026674a5300b4b4b903
║  67ee971cdf6185804b6d557f2b55bb4746564b6e123e261a3b18c4d2bdca9635304a0201f7f54732cb1794200c8d1d7aa4a7648b111875e63c36bda0b365f7b9
║  bdf73da00a81d3d46bda5eb4e1cb1e2331a5896a92bf69807aab09780a89532449b92edd559a2c5ca93fe086bc4daec505b1d202a1fd4b13bec67514fd8f6dad
║  e829ec0c21b8684c0a6dfb4f262a15cf9444d7444f87ceff1b9f0a7aef187805180e851aec247b5845aed78865f4e2f3441fc2b16f8efb568f3b74c7f199c1e7
║  b03bc5ff59f03c6c062250f0b23f97c31dfd371b495b3ad8a6404512889af5b411ff3fd82283ce00cb6a635e87db51af9714ac73ffc34ca9650cbe569ea780e2
║  f7d7df5a6cbf1bd04989f8d9e6c7461e5ce16eec7b13a26c410292682acac12bad706126d35f2159e23320bd187cdce95071b0685fe292f1f16c9748826c1ec5
║  a03d09e2de00f5a3790c4d789c8e7e0bc7b8d4ffedda0f982c2c0d4b6decc523158bbe19c27e4fb3ced4af925dfd2f45e23fd36dd429ff8cc46f5cbab065a2f5
║  e06c013e0061501ed8d58e958d3c81c7844eceed6dfc690023928ab93e334415951c572d0535b4bcbdd96ced11d27be5f27f0c3f252b832555928f9e3d869c96
║  ed16d6b3b9304b344b090b8f0b856c9d12a070f42a8e2698e563753dd8a84f18b16867e3548c143754411121a6cd1a0d35877727ec74f234afecc0302915207c
║  b567d3e4655383d50549ce171accd093c79f878c39ed93517628753976a1f55a5e8440375e3f5225324a10f576cacd89372ae765d10db3f513c741491e206e65
║  7b3e0ba4a1dbdf47da09b665217e117bc549dcef05f9b7c429b5696faa7c6d635e68cb8917f0f183e56633e700bd3ee2fc1ead4cb6fec63df32f7c0b4a11d565
║  444f6c2b32d28ca4a34631502d1ccc38f3af6f09f8c3bebe39d3fa1e1970cf909ffae2c8edf9f424eb1893bd90e048577b44020cb2699b5ab01a235a1dad6878
║  66cbc4a4bb7983e65b63e36f9b8b4b065aea41e9b456b2bdb8d0bf9ced233592dae032972f8d033d32016f5e730a4d999d7bd371d0fecc27cb4b6037ffad6a2b
║  372b2730e7ac38229e79f6eba8e266f9a64efdb66fd29c19eaba470e03aacc90109188ec9d3d64e0c1c0f2c0c1eea8b088a393590aaba95db58a4f360afc7f06
║  dcc93c9dc7b704774771d592737eef3c7b12ff78ab9ef77ad7cbaeae1d73160fc7ab0dbe7969a1d8b23301520a589348b02464cf218306e45924d86814a97ef9
║  4fd69fe7348afabce62201d25499ba801bbcbc802db7a91ff57f5c2676771d1cacd53d9cc371d69f61dd774bcbb6ee5fcdfd3c0581e7044695098abdde437137
║  e2c059f108ed58e02c651295f260a78780d7fa0d4a95d08094b29e17eaa96982720fc5214b57b2c63e59f3945fd9412b9e548adece3a46d4264cf99bc7493c50
║  7090360fd70c074b121346e6c346727922e373a79a8c854226e898a6ce60d219f382c891515ea0362e3f3d7e59d51d1367f133ac6117b30f1ad923d58bada0e2
║  97089412a17a875f9295182dbc3af92046f5c5a3dc4cce18b5991e667581cb5104f86829697628db6e7bb18e9a5dc88a6b050240824701096e73bb2f96e258c3
║  804b59d1c643d37bd29ba15395088b5ce41a8167fb57ba2737714d1cd6e241c00a3fd7cd6fd120aa2fe558aae651d2268f2d28f36e76e07c5e5a59acfaf20441
║  ca3b1cfb9b1f6df4007c5b23596f95d46ad7e25f53d55edeabcff8da968b3f2204fb43cec90110a5123f984d345e7aa9820ea9b1058cefa0891c26c1ebd0a301
║  c2a05c9fdc06701889b5aebc52ea18a82d649b2ddbd05bcf28075d0dd4d6c87d8d30d52809a80a9125ce438f933dbd393589aa8520457c1a9753eca4560f1cd3
║  16cd2de724760d450dbee8428618f70d0a16f29e008551df38bd4f9f91a858a20eca8ec66d321e449763629d0fa8bce0e4eb29bd049376363a09b37546a25e22
║  942cd6671bcf296804173dd953beaf6ee0b504cce3d95b06d75b0d5d81958864c23b3968c7bb4d5fd3b9dc23b13a6ef086a788d874af84c905f3e5ca6853e941
║  91a70048cc055a92ae13e74fd926686486dcde3a2c7366eaf5f30b3c2852702779d4e698f375543b3b1ee6af048643de2ef4d2dbb8f714411c1899d460737208
║  d7b759b50a90fabc4c6f6b46622909e182d18a2ca0f759e4c429e346bd43123d17cf8b56901fbf4164d31d1a988c4c88b04ddc0c218cf6689cd07cff3fb82798
║  bfd6107c6907580d68cdea05c3b4fe885fdfb0a054f9529554ac7ab571dfe7bbd7f33cb7a40741e70eee9ff31823d50d3eb9dcc48e7bd5b43710ce1cd1c6b7e7
║  fbebd93a1a8af58677113e8d858d67b45278a1221d0ce7775de7b95177bfebb548382f9fec6c61247412e996a5f0ed4eb192d334d04935fe383c14ee0258e021
║  acb2c19945f27c71955f81a668481e08c54675774028301b749f951d7d7f7cb04fc86b79f56847c478e8dbf50007fe5afac9fcb484136cc098739db7f1405684
║  d6c872352c25adb5cb8f5e8669f021e3a4c30533e8f0f67e6375809ba5f70e8b0f7fa315e316c144c4e083e8482d3a4611d99393f491f1657ffd6098fbfe704b
║  1033609096f1fe14272e3e6a8081ebeef994aadf044650759fbcf1f61234638a9396a3dd2739515a6f878db4c2e6868dc3d2e60a29a3a4ce0000000000000000
║  00000000000000000000000711141c242e3338
╚═══ 1 ═══╝
*)
