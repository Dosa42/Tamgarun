(*
UAGL ─ MldsaKeygenSpec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeygenSpec_UAGL_Proof.ec ◇
║  kapsam ─ 7031 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  615ae5a73f43f416eea55e067db7a071b4ae474ad349a736ad6c9188f7fb2efb4bceb9ea0b0e6188ad9688f7114e58cf8674995d37646c65de42db1f4b786d0f
║
║  682d3712f0b2cf5aabf209fc243c8589ceaec35182d07e0dc0ffa40f28dc1b5e86b84848a71892ce17bb9423cc2354c41fea56aa39f52de9de6bafc095ed9431
║  40d091f2f088644efa572cb8c03ed0458244b82e35cec5f4c06a6bc83a919da022b28c7cb62d6b1a9e41209cd9b5ab1d89814eedc5c4e7bfabc9a5672314e12b
║  b9661931aa67b512e5e4883b0cde6625c55316260c89532c7d71ccf915e313715f39930685a1ec613e1ebae19b6c76258556886680924bc5c45703ee6674d507
║  43c69e39ea9417e88a0fdea383a8e948b57fa8025ff3d79a0404fad095f2f05a9452b1f2702fe8265f232baa4eff54f3f7a3d3f6b41f94be2c0f776f8feaa4ac
║  81e50c539841538d3fed5fa52f1ba56836138e43682b08cd28db0a7156dde6d62d7e1c3cc386410c9b7c7826c4195947f9e44d87541ef37e3bcb004f7dc9d799
║  83bffa7ac03e17f5e3efdd11871d2736fdbd1242a9dbcba1744ed708f37379cb6cccd3066ce1f2d7af1588a7057bfdc068e162856e1a5e62f3ffdecdd20efeeb
║  911829dba7b5c3127f4664252b16f7bce17cfc9a76ec5dc5dfb982a520c1338fbe036ada73aca05d0a34491e12f1609bf8031d8738cafc28b10cb168a514e39f
║  c9e30777cace89125441e8073e3e802083001d1b3d1b2a3560d80833075b19f1587f81da820f503fe5e1b97c4233b4c87e86fd368420fe5780306b344938a405
║  c9431f2d236f0930ea996a9dacee846ade3e86241b461a8ea64d00a4e0fc17f4b6d2f0f59bcd8338211625a102eca7613581dc58a46bc11f5232d05b0e54690c
║  09b461d0444b5e940d71a2c4cc42247e98ed628f648e33eaeda7b229c5c2fa1539795a444b8ed23956763de54cfffc53106523708c803c511a10ff24932d140c
║  e648223fd16fa4f536082947e17e7fa00c3d04bf477dd1ec35d36783f3cca7623526cbff84f9b07070d48e3ce92e1311c733388012ec326b46b6eaa0a35609d3
║  9a20f4811b1afbebc1684a10e0bd58e2c3293f77d2ee504b800acbe08caa21d31682c72f9f8d39205897fb634d62b9e4dcf802e1dc9161c43db9494b3ee1bf7a
║  f30a408ee91b67f924bb8ae8c2cc1f632fcb0da1010b924d67205bc5d39953c16e05706991c555789157c02e910b1e89975ba5ff61bd335feb8aea29775c6503
║  037adaf08b56d607d62feb6387e3c661776ca8dadd3c5dda47ecc5996b76573836a853e2504f1340ae08177b3ff8fa219c117621b7d2a3b0de284a35e196f0a5
║  394989aac0e99fcc1abdfc3ca21fdc9590b1800e737f0398997beccf45e0f2d8a46c6e9616310a9bc3000841446541177ffc315d9949e189131bdeed28064b32
║  2a17b4f368cb12443f64c8bb7ad3e64c0343fc861eb7a9a38f2de15721903e9ef575de7726b0ad3d57bc10539c3e60d0e2d0ebb6c3903fca33218a163d681350
║  6c20a409766a40260ac37bbaba8970565d3051aa4cd839e7ca38602d216c95e6aee978706ba2ca02c498561800db62f77773578af06957dc9e9d7c5e6073197e
║  9013ba6524570d7f055922fff8203903baac9ce88799d84bae69e90442f9b05f18a4d0194f5f80dae812016d97bd5969a5798077980c5681d45dd08a1b476b0d
║  a665dc92e80ee9247d649d20192e112baa85626b8782c470b1c04a40c4fe965e5d44f174ef8ddfbd2ea3c5b1671a957d606e9492222d916a8d463789f9e4b5e2
║  a5c785733c163d3133d49703f8cfac67a4bdfaf699b42dd00c6cca45259aa84c8583ae9ef4df040caacdd516bfcbf6120d0a75d7431067c334c9a098f4c6bfcd
║  f106cd7128b04161bf979deb6c897820c7665493a3aa3a9a3fd8861d719a72fff4689cc1b55adec545d7166f13386678f80dc359ec757974509cc3f747856234
║  b64f88837d217e0b956ef06ed093dfff390835bda20846a7c2d3150ae126a2bb850c74d9bab17e3b4c38c3211475d490c743d931240d2b781ba30f99ce47b3b1
║  95bf6d46ec2cee2e48178026b61500fdd2c4d198c58b749d3a7f73314052aac832bf6a91de084dae24bfaddb604a502a508dfabfc4d5435583f888bbb919e772
║  6ad7fd71de08a09fc87d61858c352ef343be03033e9c854e3d0577929929bb504ea4c90d34e1bf1686ed85fc4e87858a8a7346fe5ea5e7a3f294f7f1e70c82d3
║  2d4dd4d1f05977158e5c89dc0eb735005690395bce81fd688389c69b6e4a9a0227cd9ff3dd1523dfe9b7dd534574f03e6cd8bf63595d1ff8040ee421f2a299e3
║  fe66dee6833ab775828d289b6204fed1da38d91f4644b136366f77af313875e77d46a045efc21a5db5f63ecaf25863dd11e31db3a586076960d968efa70afcbb
║  dd558f891b993922d84a311feb0c3c525114c0fd1a9c126f8e3266b644d864168d4a2ad0fffd6c7ff19b8258b8e29e39c214ad2a730284093770b4cb51a87ffd
║  a1b3a71657021568540582886fc712828d6b489874166b18cd7c249bd2b15e790e37e8f5f5e80739d76af69b224b1bfd02640772cc28bc4d0ce8ffd13400dd09
║  7f3d97ac4a496bc1a816e9041e4c1139541a66b7e87cae4acbe7036c69d94984e4858023ee629957939e37e4800174ca18ee2978c38db3af8a96a991aea84817
║  819a3e0fb465971976ff7d5dfc48273003dae5ef768fa5e1f710e36d87fbe14ccb4b99b7d6546bae42a142ed9c1a0eb26623c1eac689190d4ef37d4e098872e0
║  505f22231e95c777259a982c38476dc3a063a70bb7e016c7a05ba9d188bce64c232e5f104c682d783037dc95eef57911a323ba342de3e1531d4ada6b7e935455
║  d67bad6f9b71c378403717d123dd8b8ca81a9fd47ccbd3a4099e07bb93e93943ed1f505706c9da23cbe4338a7c184178238297ee87a8d267d55d3376e524658d
║  6fa657acf689355eb8205f1d5dfa99812ad6715e629b156c9d84a2656c403f085950cc4d6416da1cd5345ace7b7aa40f719b9fd71591dcb22803ccdc122e08a7
║  21225a53d1ac9cdb2bcd6eacfbcd6d511195e158e9924665320f585b6d6f9f68390a57641622e04cbbd738a5a7eeabdbb231ddc2222c1242bce646ff0f226000
║  9dd3acd688e5ebdb7f32265fca08c160a567ae4dc5b44d1490ec8612ff434c2bfb6477cdc022490bc45d1f73ba399b08ecb016775055eed9e4a50ca2ec23f4a9
║  8b2a7589eccaee1ffe48c831c519b21a65609297e5adaaf77904f41a84c0ec254c49620d7cad3b58a11a32cb9f2125b16dc9969f89de5ed9bd2b02973fcffd82
║  31fe84406988a60ac510f5224f565539a238346758c373c223f3b72af7e73be801344480275cf6cc3b111275c99051ee34b932812985bebef02cd981fa2746ab
║  d879ee90d98f80b76549c1f485dc05f6bc8e86da02d8016e3f15f230997e059a3f285fc1c6ae234fe5498ccee756a36171bde354071ce7b9ddebe073a6a5aeb8
║  e2667c2c4ebb2e1b54dc9d1a6e60da2f21b09fcda5f0e10cae22674203ec72207acd4cb2fca28ae7cebea15264fbb12c0dd1b4e95bc2e443e5be3e77d5ce96fd
║  0fb7427fc34c370e3f5f1fd095fe8543a4db8717bdc50c12664aff85644eef545ef3387ecc678e2a1467554324cabbd542a5470de238264db05b2e6b9674d436
║  e54c3389b73eb89385aa7ff7c65d0a4d36d051158b2764d41f792171e65f621dab992cd7c385b570720bbe3a7d3b01f0e7bc88687290e5de7573d6672374125b
║  0b7c396a3c55c1b4ce368688075149db9e19610e855e8fc6249e363ae6afef37676ad6cda9b8d0faa568938f43537c208c50765f22da4c21d90a5b20a774d05c
║  a0a5d1adbf3acb7f63cac5c62cd64651e787f12c7642f26b43f6b2bc3f565d770e2eb97a3a41dba6cefcae61411151ff7fd273a01ad201c18a46feefae869e4a
║  83dc66be79b838a9c4c849c29f90e16073e04abb7534b5bac8585975d5c23618b12de350d4b470c8e089a778759d148794ae8b3ff61ad901e042413b74a84e05
║  ae27f9d88ee6b1098a7e668db19a36748631a3e1ac85e01900ed98c2d9ecab5e0d88ebb724c0e24b0106160763c2808f0bf2d9ee76d9b829bfc9988a1d70b05e
║  a3365e90e5aaba28bd09cc44a888f7c0741df4bd9698bc097f4ed0f8608de2f6a6c0eef3a723b72ae989b288808e2c0c4e3d2a1745f5805e1ed2e049f6ac750e
║  8f4479750fc2de394823ef4d7365d8dd00718d7ee3103228811fbc653a096908de54317b6428d6986ee3bffeaea245f9b4460b7cd0893de9ce8b44867a999a3a
║  e913da62a1ed53ff981a0e24d89982f41f944361f571385e8b5c70cf1eb7273d2664e8ffeebfd4d8494b805493f30a63b285358f6d1196b5978c07c833345bfa
║  38f161baa9fd57d31c87b8e112c3b0a81a3e7b87a1fbfcc315e524749cbd1b31fe569199e23010afe9c11f91e1441f49dfa5a25c24f7538b063cdc8caa3e2b54
║  795ee95a661f56adf49c6ca1e303e35087e604776fc388ddb09334dc00dc8fe664a2901b6e465081cc4264c71c3e46bbc9e7ebf808f733d077dba7d65ea61d0d
║  2b74116cb94a822bfb5613c38a597aba7d6de6e58b48bf4f540d5d01e27b2b2f5fa7b0e62562a479f892e25741a9c98bc9e52b26c1913540f685ed5580965a63
║  57cd227ff29189e5cf4ff464887e8206b80db24b8db6043eba4378dd9d142796080b3dd4c4c02bca98916bf02743519d528896be5b8339adc0010765eb4088cb
║  be9824fb62466bf11daee3bb2bd5d0cc363bf483d469c6a002f0fd5067f7516c0528de0326fb6a037c7caf80a52d373d49a3ec4c459fa3948460d0aae8807217
║  0e29d3289b286220dc706646e87fe3dfbbf13a9d5fe1531e4599b3ce969f1bc45d83e847fcb8d94107c9b1175f02ad026d01e7a51316cdce446b15c2a8fe3349
║  5416b2f11a9f249fbfb8ac4d00be6073cd0421c91743b75679469185f823279b6ad648b9bb34d5bcf3320ad5ced4db46300afb202d415b1d65d778cd5d29836c
║  9709f77e7236c4db9e5dab31b53468294aed850b6a479b54c21aca31f3349c85b8b66303a746fb751c1408f4b7ba171bdb41139d2449295f1e5e90704bcabcca
║  07ef3d015bd74448dbcb5c0fa0e86d6d60a389e1342420eadf18c16eab4ad7d1b80b4e6850b2613c32279b21ba6802be436a33c60379851650649cdb2f669294
║  face9a4f64f4907133a42e43a07685c3b924588d4aab716920f41de4353ac37e6e3aaec56f79bdc073b834d71d82e000b472fb42c06bbd51e3dc6a84a14e8a90
║  748a32515368260c1e8182541031b4dee3e2babfc44a5b1b39013b29d6586e66a0fcf0a4d5716e278cdf7552b29680dfcf9cba8bdf6bca466d184ff3e629045a
║  0ba4d737d3644e0914e4b3255f050928b113756a7924023b973f96a2a16fb653f788f7dc5758d2c1e02b8bfda4f9df23387b02af8633f82d4ae5c56814f2cb44
║  3e938ebe49f89ffbdfdeb3ca1a0f5a16bfe1bc3d1db35cf8bdeac680f1ba84ea50a905a7f5d92061b6db1140538389daf984228ef3cf7aefb21d975a7cfd845d
║  0635a10a2ef8e0f4cbd6b46a1cfc89fdd59ee4ea9839efc546b7cd1994327ee8040e0eb227cdc2c2105ecbdb5c6edc69bc1254d1384fd7c4bd106ce79443b178
║  778f932dd90aa7569b53ff9d4a2afa08b0926d62fb25197559424bb4810a519fe0b6c6cbb34a4a531553d7ea885192a3d45b013695b4a6d96d3790c015acd608
║  64b79e0b8fd95ad1ff2c5eae95007073fe8e984fcbd4c3e86330056ee6456603631e9f8f8632ad8b07bd120655732ada7bbd79d6bf80f34292461a606aee12cb
║  312729931986f216c1628850e870ac24d0a5597a587a599335d79c96bd6815c5c2f25030b6fb15659c9910529d541db465f38bcca3038f0a6747dcd941073c1b
║  5a766c721957aa080c786119465af4a973429856d6b6bb9ec734ac5a22998baed4ceaf65c4cc0a7226188a204f21bd342d6ae558a9803ae2f89f65848fa4ad27
║  3371d9768f2422e04b3adc2fa37be182e0987d7f592f8ebfb10ab4b7031e9ae57a07a254a9cf380354de3d6e24d1e37872ed4e9e1577f5a90a00d38d2515d938
║  5fc04a8fb489148b7407a00a988aa355fe613d1955104949760b4a2e6768d167595a9eca416d127c86b0242a5830c9fe6d7e7bf2b710f4ccc388563ae0dde9b4
║  807fff3c6634616a4ea89dc92f897d9a5e3c0130167de24bf2c75a2d763976830761795628f01b14cf4e729b2cc8c8610d8ed6c577939a4b547dbd449936c8b4
║  3fd949b7456489913c96741dc965517ccefa411e0d3db9a82fe277ac7e6912a18294aee9145ca37a2b06de91acb792cff9404e30a568a0c646b23ac3e94b808c
║  b4ce44826a715adf9bbcb33900cedf99182ce988fd482a72865ae0ceaf2ad49b509c513c3aff661249156c4571b8bfdfb79ef6fb52154628172411a0609b6a3e
║  33788991a1a6a9b3bec8384d747dd0034092afe01e69777c8f909c9da3cf38797e8388f30d2e486ca3f0052d6c79c70115b4d3f7000000000000000000000000
║  00000000000000000000000a0f141e242a2f34
╚═══ 1 ═══╝
*)
