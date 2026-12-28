(* ML-DSA.KeyGen_internal (FIPS 204, Algorithm 6) as a function of the seed.

   hs           SHAKE256 (xi || k || l), 128 bytes
   mrho, mrhop, mK      its parts rho, rho', K
   mA, mS, mT   the matrix, the pair (s1, s2), t = A s1 + s2
   mT1, mT0     Power2Round t
   kpk, ktr, ksk        pk, tr, sk
   keygen_derand_*      the procedure of the specification computes (ksk, kpk)  *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof.
from CryptoSpecs require import Keccak1600_Spec.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

op [opaque] hs_87 (x : W8.t list) : W8.t list = SHAKE256 (x ++ [W8.of_int 8; W8.of_int 7]) 128.
op [opaque] mrho_87 (x : W8.t list) : MLDSA87.Bytes32.t = MLDSA87.Bytes32.of_list (take 32 (hs_87 x)).
op [opaque] mrhop_87 (x : W8.t list) : MLDSA87.Bytes64.t = MLDSA87.Bytes64.of_list (take 64 (drop 32 (hs_87 x))).
op [opaque] mK_87 (x : W8.t list) : MLDSA87.Bytes32.t = MLDSA87.Bytes32.of_list (drop 96 (hs_87 x)).
op [opaque] mA_87 (x : W8.t list) : MLDSA87.PolyMat.polymat = MLDSA87.expandA (mrho_87 x).
op [opaque] mS1_87 (x : W8.t list) : MLDSA87.PolyLVec.polylvec = (MLDSA87.expandS (mrhop_87 x)).`1.
op [opaque] mS2_87 (x : W8.t list) : MLDSA87.PolyKVec.polykvec = (MLDSA87.expandS (mrhop_87 x)).`2.
op [opaque] mT_87 (x : W8.t list) : MLDSA87.PolyKVec.polykvec =
  MLDSA87.PolyKVec.(+) (MLDSA87.PolyKVec.invnttv (MLDSA87.ntt_mulmxv (mA_87 x) (MLDSA87.PolyLVec.nttv (mS1_87 x)))) (mS2_87 x).
op [opaque] mT1_87 (x : W8.t list) : MLDSA87.PolyKVec.polykvec = (MLDSA87.PolyKVec.Power2Round (mT_87 x)).`1.
op [opaque] mT0_87 (x : W8.t list) : MLDSA87.PolyKVec.polykvec = (MLDSA87.PolyKVec.Power2Round (mT_87 x)).`2.
op [opaque] kpk_87 (x : W8.t list) : MLDSA87.BytesPK.t = pkE_87 (mrho_87 x) (mT1_87 x).
op [opaque] ktr_87 (x : W8.t list) : MLDSA87.Bytes64.t = MLDSA87.H_tr (kpk_87 x).
op [opaque] ksk_87 (x : W8.t list) : MLDSA87.BytesSK.t =
  skE_87 (mrho_87 x) (mK_87 x) (ktr_87 x) (mS1_87 x) (mS2_87 x) (mT0_87 x).

lemma keygen_derand_87 (SIB <: MLDSA87.XOF_SIB) (RO <: MLDSA87.LeakyRO) (xi : MLDSA87.Bytes32.t) :
  phoare [ MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, SIB, RO).keygen_derand : arg = xi
    ==> res = (ksk_87 (MLDSA87.Bytes32.to_list xi), kpk_87 (MLDSA87.Bytes32.to_list xi)) ] = 1%r.
proof.
proc; pose x := MLDSA87.Bytes32.to_list xi.
call (skEncode_87 (mrho_87 x) (mK_87 x) (ktr_87 x) (mS1_87 x) (mS2_87 x) (mT0_87 x)).
wp; call (pkEncode_87 (mrho_87 x) (mT1_87 x)).
wp; call (MLDSA87.ExpandS_correct (mrhop_87 x)).
call (MLDSA87.ExpandA_correct (mrho_87 x)).
auto => &hr ->.
have hl: MLDSA87.Bytes34.to_list (MLDSA87.Bytes34.of_list (x ++ [W8.of_int MLDSA87.kvec; W8.of_int MLDSA87.lvec])) =
         x ++ [W8.of_int 8; W8.of_int 7].
+ by rewrite MLDSA87.Bytes34.of_listK // size_cat /x MLDSA87.Bytes32.size_to_list.
rewrite /MLDSA87.H_seed /= hl -/(hs_87 x); split; first by rewrite /mrho_87.
move=> _ rA ->; split; first by rewrite /mrhop_87.
move=> _ rS ->; split; first by rewrite /mT1_87 /mT_87 /mA_87 /mS1_87 /mS2_87 /mrho_87.
move=> _ rp ->; split; first by rewrite /ktr_87 /kpk_87 /mT0_87 /mT_87 /mA_87 /mS1_87 /mS2_87 /mK_87 /mrho_87.
by move=> _ rs ->; rewrite /ksk_87 /kpk_87 /x.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

op [opaque] hs_65 (x : W8.t list) : W8.t list = SHAKE256 (x ++ [W8.of_int 6; W8.of_int 5]) 128.
op [opaque] mrho_65 (x : W8.t list) : MLDSA65.Bytes32.t = MLDSA65.Bytes32.of_list (take 32 (hs_65 x)).
op [opaque] mrhop_65 (x : W8.t list) : MLDSA65.Bytes64.t = MLDSA65.Bytes64.of_list (take 64 (drop 32 (hs_65 x))).
op [opaque] mK_65 (x : W8.t list) : MLDSA65.Bytes32.t = MLDSA65.Bytes32.of_list (drop 96 (hs_65 x)).
op [opaque] mA_65 (x : W8.t list) : MLDSA65.PolyMat.polymat = MLDSA65.expandA (mrho_65 x).
op [opaque] mS1_65 (x : W8.t list) : MLDSA65.PolyLVec.polylvec = (MLDSA65.expandS (mrhop_65 x)).`1.
op [opaque] mS2_65 (x : W8.t list) : MLDSA65.PolyKVec.polykvec = (MLDSA65.expandS (mrhop_65 x)).`2.
op [opaque] mT_65 (x : W8.t list) : MLDSA65.PolyKVec.polykvec =
  MLDSA65.PolyKVec.(+) (MLDSA65.PolyKVec.invnttv (MLDSA65.ntt_mulmxv (mA_65 x) (MLDSA65.PolyLVec.nttv (mS1_65 x)))) (mS2_65 x).
op [opaque] mT1_65 (x : W8.t list) : MLDSA65.PolyKVec.polykvec = (MLDSA65.PolyKVec.Power2Round (mT_65 x)).`1.
op [opaque] mT0_65 (x : W8.t list) : MLDSA65.PolyKVec.polykvec = (MLDSA65.PolyKVec.Power2Round (mT_65 x)).`2.
op [opaque] kpk_65 (x : W8.t list) : MLDSA65.BytesPK.t = pkE_65 (mrho_65 x) (mT1_65 x).
op [opaque] ktr_65 (x : W8.t list) : MLDSA65.Bytes64.t = MLDSA65.H_tr (kpk_65 x).
op [opaque] ksk_65 (x : W8.t list) : MLDSA65.BytesSK.t =
  skE_65 (mrho_65 x) (mK_65 x) (ktr_65 x) (mS1_65 x) (mS2_65 x) (mT0_65 x).

lemma keygen_derand_65 (SIB <: MLDSA65.XOF_SIB) (RO <: MLDSA65.LeakyRO) (xi : MLDSA65.Bytes32.t) :
  phoare [ MLDSA65.MLDSA(MLDSA65.MLDSA_XOFA, MLDSA65.MLDSA_XOFS, SIB, RO).keygen_derand : arg = xi
    ==> res = (ksk_65 (MLDSA65.Bytes32.to_list xi), kpk_65 (MLDSA65.Bytes32.to_list xi)) ] = 1%r.
proof.
proc; pose x := MLDSA65.Bytes32.to_list xi.
call (skEncode_65 (mrho_65 x) (mK_65 x) (ktr_65 x) (mS1_65 x) (mS2_65 x) (mT0_65 x)).
wp; call (pkEncode_65 (mrho_65 x) (mT1_65 x)).
wp; call (MLDSA65.ExpandS_correct (mrhop_65 x)).
call (MLDSA65.ExpandA_correct (mrho_65 x)).
auto => &hr ->.
have hl: MLDSA65.Bytes34.to_list (MLDSA65.Bytes34.of_list (x ++ [W8.of_int MLDSA65.kvec; W8.of_int MLDSA65.lvec])) =
         x ++ [W8.of_int 6; W8.of_int 5].
+ by rewrite MLDSA65.Bytes34.of_listK // size_cat /x MLDSA65.Bytes32.size_to_list.
rewrite /MLDSA65.H_seed /= hl -/(hs_65 x); split; first by rewrite /mrho_65.
move=> _ rA ->; split; first by rewrite /mrhop_65.
move=> _ rS ->; split; first by rewrite /mT1_65 /mT_65 /mA_65 /mS1_65 /mS2_65 /mrho_65.
move=> _ rp ->; split; first by rewrite /ktr_65 /kpk_65 /mT0_65 /mT_65 /mA_65 /mS1_65 /mS2_65 /mK_65 /mrho_65.
by move=> _ rs ->; rewrite /ksk_65 /kpk_65 /x.
qed.
