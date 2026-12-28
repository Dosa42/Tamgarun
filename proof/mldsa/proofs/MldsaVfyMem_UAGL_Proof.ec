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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5fc97acae312266eaf6cb11262b900fc2e663e9beb0e567dfdb15814eaef99cd4e37612c95da69e15fbdab29f9498e12084d6c31ff9d0bc81c0901385a8d2c04
║
║  3fb4a5a2671a0fd26dad6ada5a49b0ab89ffd3e66dba0698dc5b1659fa56d9ae830358622cbbd4a075a54069abd0399d218a40e90196115daed7ec7e4ea6acb6
║  4aa22a2335ffc011d4948807d7755dc74822fb4511d18c9f8b58e0735b0bfd7dcb1615c577f2b384f42c44d4cf1f7223dd2e9632ba89aa4823cbdd266ff82440
║  dc5b0bf25fd05bb2a755d650db984b3a35cbc988277d32cee77d70518876deb28368b9a688af1f8c9cfdbb59a9a56ca973c8de42f9ddd83510466c84d6e5647b
║  d7a50b9d5e4ef52a8afd49d0d15984f5206abb795a85672ed41a4bf484b10e1e0834d2b8b72c8d55e72b2229ec00155781fea0f4b1a136d02c0f862fba82a319
║  dc614664810cb312078d3f17aaee764ca3089cafa77251e1e67387e040a67bddc5a7b79e853ea82cc4d8dca3d81c3080fade7011a211eade61269b20ef8d6e2b
║  0fd193124812d0474d5b009cf509bdc462f6f7e3d874b0974ec616022274c04fb8293c136b21067bcaecb8862cabe20f076ebc2d29e74d980713c6493f583348
║  f375e3aabfe3c828c157b1eb4064d65cadc2b5ea4c53b64ab8f7fe5a32c6fde5209a4f9e65a224759bb9c1eccebe3862c68064661ecaefa3de055c6e5ca33afc
║  c2e19fb5899df7d516d1dee742041e40d73b03017219ce3a596e7c2aa534b8454f3e27ea45cb258e2a84990640998088961ccc2de88b98faef1942ebcf0005e8
║  e2be5f7922510bff9df91a60742795cc5f19bdfa1d0aa17583eeae3e54a7980f26a6364d6d6de1d5bc4a8366e13b48856b1225357bb922fa44b579e25f5e5d0b
║  5e14a87fd33742e077c244a90e39814373d35743b2adffb8f4fee5a73b73032824101e929430cfb9d01965635370a5c4152bd7e5d71a5b064722b0a3bf97c69b
║  0a6a808a56cb4c2110973ffc0df2bb402c8c0dd7a1a9359b96ef89fc70a59df2788c1c5d33dc111bce5fecc3b9e4ef6cba9965941b9ceaba29b1a8a649d92eca
║  11d0bf6f9a36a976e21dbbb4f0b663fc13a02869be98689b7b848118a917667fae3e72721abeb5ea4cb6ba7400d2476a26dcdd0e462705ccd19f2c8cacce9665
║  538b68dbd8c676666edf1e2dee843edebef65bb2db2f37e5c67b7cbcf7cd18e6750d21400e6f8fce8125a4caf26bfebe7b30815fb9a8f6e973884fdab28a7693
║  515b7a27d3546b1fef7126de7339b6d0bdcf17edefe899264bb5b1bae437e986279e277a9c6dc44c4b4c3087ac020e3ed5cace32ff5661bcd90d8a6714384114
║  ff1f3b8a356d826978453adaa589f7f9b4f5eddcc19eb4fde66f14c7ebf647d7ad5fb44e97cb3dfc35f58e3b2f6ff29e7cbe4dd2168811785d3bf0a96f957d5c
║  d77b3677d5ac263cec6e5136b65027abbae3745e1cc71221c1dc80e591ee2b55b9e82c120e15ae1b04399062bddef69828c1778024410ff9ffe215b58764206c
║  3edf0ffabbbd02a005bcefdb20430b11f4484979a4cefec97bad6870d29397e797ae037a763bd4ac9f3f0bd2ddb1982e04c45aa91e5ca99f2295af05c6f62249
║  6fa9057b11cd0966399e5df9ed506e9d476a0090ca1ec125c680e84626f3c29d60a1bd83e2e8f706e5a6efad01311ecdd61ce7e6ffcad355af29ae1bc23d5426
║  512390645f6a38ad6824c3f353ddc1166ca5caab6d87f9b8f761d47f230ff737505c0f7397c189537511d5b96ecf20a998faffb6a4ccc2a65750ffeb91d5af68
║  5ecc7ecf65b0ee1152a00418a5bc8444da69fb72af3074c3dd0f98f5a41466054bf4086704a709120e2a1ea59847da164e4edbfc15e84eb93dbd37574950d7e9
║  f142f77fc2b63fe45127f47af585e215fac1a48ff6249b140a82cb7570913760bf3be5a89708852cd7388a93b39f0bb7898e6a571b70ad2dcbb1b55c5558aeed
║  e5a18fd9864420ec4473940c77cafc9c276984ad9cf8f5ac15e88635bff77402c7c09538519852cd8faf394180e4b5b6c94873d0e7a9aaca2904c1eb5feb0b43
║  4b4e4fbeabd37eee5ead66846e50c3cbc4ed9817612bcc34e8570d2da2b3798f4a4d47ae3331d1fd3133334e8cf83b98af514a106c6dd2d4ec517f29f2f4e762
║  2242880508b10d777abbabc2d47d6e6259020b184cc602b948fad892d701b1e61914731d108555d081b14995a4219057215582c5c4ff2e237de4b07c06ad3d28
║  995236969cbbf62058596ced9e22b7a88f0e53994b429df81c18a9b36df79662f1dad38a5661269e54ca9ea7cc124d13ac3288bd71f72dd221433a3fa7dcd969
║  bc86f05e8b5595d7f236d8026ec2b5cb16c7f0bc9d38663325442cbc8139193cd655b171de9f125610494cf6c0b6d7c5e4f4f8b45ac23904540d4fe5a9b3a91b
║  39935f2c7e786ba7b9baae092e824d2a874afd681338ac7e89cb4ea7b90d7a39e40d99c38b5dd7cd98ba1ed9636ad2abb47ee8014e3c02426312845077bc595e
║  f6d9c27d742201431007a68daa1a4ece1181946854247f9bc7376e2ef3fa5c909a34ce395d8b55abb3b1d5917796382c533cadf7aa4bffb01dd4d1ce085484c5
║  c535932643caedeabbc4899f0857fa2724ec0fea6e78afb06203e0fa7a0fcd9ef2bfddb4233697ecba14659a95fdee1c08998f61682df9e4add290554cd705ee
║  f5d30d9604332998a5800f8377684462e2bcc15228ffe7a9edcdf37c4623f0014e9c9607a8c82c39d839802c92cdbed44e6214b0709ecb0c0cad6498efb1c8a4
║  6ef731824860bb42c1f137462cf782108bfaa71c7a60533f4f0167b17ca7ce72e751b2796a9b8679ef23b6476eb81dc864df971c9fffd86b415313ea37cce7af
║  912662ec68761df8afd049546509df2038ba14bb6abf447ae418422d91d2aefce97223dae20b501f2f98871874ad5aef802452ebefd3871a0185427a31c96623
║  871bd82000c82d79b71bd1da7b02fd038d80189fa2dcaeb45865f3c8f104c8d1ba9da099d51539e3e1d10888c354f1f589d35959769bb1d698de755a10170dfe
║  f84208b4cef7fbd8308e29637a085fd1a9db6a485440aa3290dea8a52477e232c51c81905d0f2b3e94417c81782d39f7fc695e23e6a89cb69910f0ec9a1604b6
║  496976b3a41988e98c4c3d32a850980bbda472ec646ad09921532c6f470d57b4a15a9156ad60db44b7aa5752d55e80354ff9334492c55872f5a4f2b870f95492
║  096c0c624ee91803de5142b36bb999ea03702224829bb5738df57cd949f7151fc425ae78338c4b3ce953822246effa395eb6d76565a02d48b44e58957ceb51f4
║  921b418826d573c11c0bf1e1cd11529f97efb893a6047b9e8be36b0f0e90a6b2f9f3ce480debda19246dab9c5df7147ea9a0c3bbfba3155854d528289b556aca
║  87cf5f9eba17e3a4cc19848bda5d288562007b74ba2595b0ef34047097948f1e5e1f0399c5b3d1add587f3e8844381eae2e73a81dfeacc0050756ad0d565797a
║  a1d9ca099e8b25379c87dff11f919f2e2775d27f416a9e263e78b1936259ebfa4b71c87e65901d8d3f83fabcfbcb47a63937c5cf87802c9ce92fadd36203ab70
║  8e8b9ea782ab698395527c6df9365188f255b97a955ab88067326b608d1126a6d6e38d934079324899b5e696ad6a05e7a96590a85ae14c5185f5b5881b7a4dd4
║  9205005f1ca72abac4506cd715e5d78d73e442894860523a47ff3cf4fece43fca6cca721c518a19461b58e1695a52784d63ce637b8f18079787f352b242c28c2
║  d73d47ce077b635609ba9acfefa9bda7ea2a4594bc5f1e23a941675c3178cf4a3946da950dcd8ee34107b6ab3bc14823bf3626c942e09c77f2b7869cf9d90320
║  39e1bedcb0bf96822c0be87baa267937100b7818240d1ac940232aa92799d999c38f5590f01dca5f09128832f1e4bce5aa253ace8b02b4c20218c751412ce4e4
║  1c06b0f63e1a1628a92516f69bff4e6668370b5b2a48ddd9ba573f3af46e9ac61b5d0a53a1e134da9878f03660f756bb99149efc149e44fa2ef875eca5d80764
║  497b837c302d1370354298ada066540b7e8003e79d90b8a02849504869bb837caecff5cefe57ca2d4af0995be747474592a4d1d0ecce6b74e13951e74528cef1
║  b8cbf521c82029c2dd33f0a4e15c47d80fa26ed9ad795474082a8d204e9a6dfba5e91a40ae8a8e5f4e32bc5da79065994d1f24d993299f25bb898115d7b4d06b
║  a28da378c457a1e56e60986a297ecef22e901a7986bdc1c332078be424fc01cf2faf5d9f494952261f683347ac2cf0c3d723397cf115a94a7ed1672c0bfd99ae
║  097c111d1d85719cd3bf7e3a9413d59538f620c9649335f167f8bd421505c0cb05725452e3f0ce1aad26e3392efbaf4695b909628d39ac8419b4820d92db451e
║  99aa29bec57c9c799857e2151a7bb3c84a620011d1ece3512b38ec53b9572b7d755ab1c185057ce801772843e988bc0875101977af41b2b13f28059eaae83ef9
║  8d15ac149c86836425833696cc2c0f947ae320e8c0a0831a418e13cfd19ed730e91693b1c5d03c9632149c906d4b67007fad0c741e7c2f8db7e7bd03ef839fe0
║  e4cbdec9c55534d753cb4937bf9750399370d1fb7c09c2d2651506f316613fb8b72a2e7b569d26613c70d448e44b2bcfeaab5b3a398cb14b2ee0ef587102fd49
║  ad575c527917b3c461b763182b27fe4455455b25a3aae65e7652e111d9c683a36aa038286bbdbd745a9169a9767aa7ead8d8a08822a31ed9df32ff3a0011443b
║  4d670fbb96648e82d241e4bea41edae303ac984b206bb56bafc071903e85b729e04a0445ba0932eb2fe950e3bf112697af610be3695054c10e6340357d60d259
║  84cdcd8017cd27a3e117e40df42e34ad23eb73bdd6980be03f2420435437ad5709a1ab637f87d8ec19f803e8f45f878f9d1485f1af7ad007bb7febb3400d3c42
║  05fbd3f25966bc3f5c5589b95462183ee9d374e177cdee8b6ea8c24462661a5fcf7551111126b3321e94cca1803494114f430770413abe9b9112f926708d1057
║  0b030cd222000408de8ffc81447addf2794fc46bb32a1d672f251bf29b4e519a9a7fc6b4099f43e77af6ba774741c1cfaa8feac1dd6702922acda450156e6f93
║  ee7cda5525b9df01395c2950a2a7bf2f3dca5eefeda598f2983913704d8650b77dd0d28474afea9badf7773e4293aeccf2601ef40213367a4aee48a0eb6f4afa
║  81324f6bd40c9e4d30671b813ea31ddfe54396fbf2d60b315d049ac5a07e7536f21256d6450ea90d0aec1ab3828c13ec0d89d6edb8c93f278898ea07a68786db
║  f507e20684357f2a6cc1f315092073a4e02e8b34d6eef177e68012b99289898b7b1d595527601e1a3cd42e5d3a939c2b77344c5b97f46232f47b918b8046327e
║  ba395e61be82602cade58847da879a76b1d3078ee2d4ef46ba0e3fd5938dff6b6c3b57a1c6f34ac4a54d3450e19604103e50c018c2656702f5a2306e003cec29
║  2433bccd8d63c793058ad7b8563e170819e74c9a5b2ead54245f70a1d2eb52f4c4f6d813fde6acaddb6d569026d5319758fb6ac36d6fadf2bcca9244884d1a2c
║  426e2f97f0ce06f35f7ce9bd5b56cfd9ef5b9b94bf483d2731c59bed0edfd7827e30f328149f0ce8c6b2029aac1f1d8c8569067b1af52d4f6b6eca7309c955cd
║  260f38cf778476f8323af9ac25c89c13cfda5a74bc72941dc154ccd2cb74c937f4cac822dbcecb6377d512e7a803fbb9f7941c779fdb007a96e642936fe25da9
║  dfcba2cc7f25502f822ebc03217faa7a7c54e474565a3c529828afea767da12fe60a04243e21f11cd2cdcbc056726cfd5c610d22698dad4749642c747a4bc34e
║  30607d11e6beec91183c53bd90d8ba6312ba9f6956931fc2342476416b47da8f23935ba970e7554bd2b4ec379928dc04f074f99a1e4c68a733b112a4022b0615
║  b00eda0a5f0f1155738aac6dfe3b777e1e25e38c983496381e463ba7cf77abbac92450b72737f8e3e144d54d607af5123d49cd7acb6afe872177fa43426a432b
║  a1011bfbc54e997adbb5b655554b9b3fbb7faebd424418afa35238ce380c31401aa75346e58c31e4037774d2e018b42230a82653640de4e5991263816ddbbc49
║  c1f111ee219ab81a2bff960b411e633efa1050dfa9eae863d61ec76e7032898c0008b31563600ab11c1c2fb8f014a3df3277e8da495cce089383bf151b1e16a3
║  958bd6ecaca61f494b4e26c9f31c4ad3b56b2a06ceda140032b645ebf4e2e212a29f4e2df2c8cafe9252dffa41db3819375e3c33a7aa68169e5965c2e6214163
║  1e53ea8753e88982c0a521a6396396f759bd4145a401c22b08a6f31c768dcea0a3a7482f635cc73ab978136f5d793ab9f050a579623c32faf35d8b62b094bb9d
║  9b6851e95334277d28863d6316a163f01f0c785072448deb456041ca51019df4bcdd8081a1ea309aa9f6c95d3ce8bcfd38be6e124d39d204b67e83341b233069
║  002857657a8a9ad8eefc1550708dc6c8e92c494a65819edc35536c749cd70d1d424662697195bac6cbd4092dbdce4d7bb6bfd0fa0a1e4d6abdc0e70000000000
║  00000000000000000000000a11181e2a2e343b
╚═══ 1 ═══╝
*)
