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
