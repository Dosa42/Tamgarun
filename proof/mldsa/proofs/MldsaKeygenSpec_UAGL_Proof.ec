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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8fbe9845b9816b6b1df086bd9b4dad74494f90b8b64a77981d9e19cf5985fe7a2c80c1004db2be750ff2ec911eaca38c6713eba825155c93bb604ae00975d809
║
║  1ca11de71c247a09a52c7b991afc1504c92300e99bc935f21468d404001c836524daae16f753639f3c4e7cde564ae7c3e106f00fa9c1b57f8175a6237762d4bc
║  629fd7f243f68d5266ac333a88f9954b4bb64a6a38048ee18b2b1dbf982fc1e4932ceab26a86ed93f74eb2d122b9169cbdce8067c49db6ee2379a6394d692526
║  22bb308ad466d62e3633948227711070f65c8453906c9f4cfb70741268f79f8fabd98a3b5e1757d21ac2ae2e05f261bb1b0247dbfb0d47b1d67086f28e9750b0
║  5803d1eea8defc6671913ea9217a051639ce35259865d156efd1f4c3ddf4f7699dadee4badd07089cf4acb2da1a9529a2f750ee1cf16e35514fd3644477a863d
║  d62da94059b6cad0cdb701d2f76636aea8a8dd6fbafc2d80f1810bff855bd81e2563b7224d8ddf2594cb418aa8cc0a877e3623e51acb02e35e66901e350e007e
║  6af734e84ca9cd2376c3007d912c8ba78806882f0cc29f34f3e612ab5b92ea0a5a251cbf96da89e29691afd79d0f2a9e72d9bce1ac22defcc19335743151e72e
║  b06059cffaea5eb49bb95e8d3f1f9f87ee286605062629c7a5923944961afba95c215beade9a3376a3f0c9e36af80965fb8c65904fd3cb2470315dd883da6a23
║  82ba8e38b5260b9e093a2a642d14ec9c2c069ef986d725405db1e4cd5b79e40b2dad3fc800786d2970f76fa89cdbea4ba25432463ae3669463ad95e852824247
║  12112030413353dcb80a0ee61cd36a3712e01191c94af4887c60221e0b7e3a7349cfe78ae7fb4e3e9770fcccefa8804fd428de6f6c1088c985645781a8fde1a5
║  6b68cb8f2240c4a691fb2fa4fbd62bcce20aa97c8ee706429263fc3d0850e1046fc9c9bc82ee9a7bd33570fef66e55a36179194b4ef523660a1ccd380b88543f
║  694f8c1a05933ca59cc0d87099536dc4aa7bc58df7bececa4658c5bf5889d9d8414f11b31a13faa93466a0677457f39e3d8512783911117f73e901cbc658100b
║  8d33e3227d437994e97f698a05adb540d43f506788d4302ce31d02993f6638340a76e6c9c46f9f4f201cd545c80fc80eb51f038353a68e49bb6d3f3f5319c7d3
║  0d52bd46fd16d41b62b8793ec6445efaed5d2625b93bb566673531d8c7802eba26bbcc59c5f53c8c8b6c29495013c03fca11e9c53fa68651dbd818ffe506ca4d
║  0d839860a12031938958898968245b818c70cbc6ed6d1e9067e17992d180a954d9632f7d111aa365b9a034860ae02f78998bfa28d8c378a625ec96f5c9e6218d
║  6687c8c033818d911e95177a3a2e12f708fc3b34271788c4e0e1eaf9990d406b25dea18d2c648c5b788f5e98d21dc617bbea3ba85cd6c4a8a668747fb47f7f4a
║  8aec3ffa966fe3edf2dc25963a207ab71b3240acda6bb0b2bbd3ac56c4ff75bc57ddd81a3762a72365de345dfe10ce9317792b3fe82c361e90db197b994befb2
║  1eae927843389a0620269e0ea7126262662dbe0d0d3c6fc077d82543c56dfa8a303ab1fea2a348284fd3f86bb6d1cf8e6fe34e26bcfb2d8a954dcacbfe0bbd54
║  8157be065f8c4e79566c645565e42373e27e7bb1b8561af69cc5d5e9c62af763f9f05b88932567bb2c6fdfd8cb7de7c4dcf3951d2871c23435ccf5f32c1585b8
║  fe2a905621c5e4538daa2e71ce2948278fb657d9695f15b31c22e060a1023d5e016c23931de973b5f98252f78061563948a4d1f520e9d10050eba9f1bdab288e
║  5207928bd3cae63b3fc359e63e1772dfe553da870a49e86828abfe167da9e044fc503d71fa07d1829efebeba984b1df68bab62c604b855a768fc814f104b2b5c
║  61a145f4905605e8f335a3665a333e9369f7f1247d37301365480e2ce5c0ea58f56cdb84eecb7b5deed52235d3a2fea6424adccb39b17b4fc612a1a833257b9a
║  29576e8b9527432cce311bfa18b39da3742d741706ee91933aaaaa78b0998fdd3d215565126af128d59efdfec963ea61bb504c52f68d7ba183384f8ac85ba60f
║  1245e6cda8b5711606ebd705ee95edb06cefa1974462f19dec8ef53b0e6dceb0604b5c1b7d9e26d14f30f33b5448e13355ced3812a539ca37134bbeaf7975a3b
║  80dc14b6bfa23c527a0501f10dcac8b389ebeab88fba4b0548cb7ed8f061c616e28c802855a0704952b43c894384597cd0beff0acca6251c6d62c0faf7790fae
║  18ab47e8bc8adf0e15c50485d7266bcd7c0cd1fc3c9eb5df560bca01591ffbce6dc12d8e4aa8fc66563adb3d430564264a3d7b7dec6a827fd0740cf1c7f80bdd
║  fed45e4eeb2d45df9a8cd3fe3cb51f80bbf1128e4055d5fe315187e221b8e215fe3250b02f71def2351f803be9f69d3f425f53d0cbc36e05a4e9b707d885df05
║  30046cddb569765f4c2286a68210838de25fc98bd4fabf5d10a284efdd6eeaffcc0f6e43c117109cc399d011c7ba6435961208e22975148c0ec29fd8e1b9ee63
║  51634ee9fe03ec4b827bfa298479a7ae20b00784c4323e45e3dc308907ed1e7098b096450ab8d71e16cf0d079f2ce0d648d7ed0047d59b920c7c73db2bcf2d6f
║  13fef06aaf534afa8beedf6dda449ead06574c8656a76f71ec7db3c28fc116ce95a2b319cc32dd63b5873a707c6444cf9d3c1ed0af4e1aa97248c6c2050284df
║  32ed16d2f9762c0252b3371e45d10725ab0dc01250425f81d5f2a2b3f2c62e666a982edd76f8e9f3e73a20ebe98ac3cd16de81cebbb1d193f7abd15b1d44ab95
║  556b53dbf0e6bdae2ed012ff09b6532b2c984e75ca10921a7cedce4e00ab7e4ac60f37d23a79a3474aa1a308e6f3bc7e3e289e46948bf56e4b2dfbb6500c4a73
║  71729b787fea5f4276ce3585eb5eff6fdc5c815f860e968168bbfdba61cbb99a0d7d22f387f519a69efdc4d3ac8d03c1a147ab4d5bbdd2df636487144bdc535e
║  da9240b0d5b63a49343dcc04b761a3e3e15980dd446a4a6c5467c5aea24ffe68c93c66da54ecb2db57266bbfe7f0585fc76b44e0056404b969a7a65f4e66d499
║  aeab75dcd81d4e7d132ee241d5643206d2b19514e09081f9ec721e76065edd09c5b70cd91d777476a8f9ff54851973c441895a5472075c9512365af9a8f6e5e0
║  b2eda7726cd4054e8f5da1844a5053d2852bdbd3bbbfb1f2b5f33e360f16ef52baee8563bf6aa1adc13075d93d81cbe5c5a31cf3a81fa52999be6ede8c492abf
║  4eceef08805b16a2a6e812bb6f39fd3629f790c1eae2938b4b9cbc05b24887656aec4fe8cbb7f462ea9f91893002c07c6c978947b0423d0e45b87d6c7aea53c9
║  51d4231a29582cdc0dca198aae698d4239bf4332a64d56b5059afb479289af5b28461d3aa5e428dd0a1dcd1c48c5d8faf450b48ee1b5bc020257e3e30c2e9103
║  996f7fab312bacf01308633cb0be82835b1793d2ff00ed59a5b4f72584c41a672483c7638926ef3e4d27b0f70a22f3c8d20899747f046255b232d0c95ef7d5cc
║  c853e16b5c89d35d7b08c28a1cb23ac97d8aaabf0353fb78396e803c438523c2435ffdf76c704319c76e45d016f5c3e8e544b1fb0819b9161e0c93b18dbf3364
║  41a190c70e338953301013ab7bcefa620159f5e0b93e370946cd64e30a19f6acd1770588f688d79a060f23c110d7b9bb644f7328d9f089364b975fe681eb2a30
║  886ae9982266e0f6690ae88ff13f3b6d4968705f777c1c8f207e47f8796a57dd598721cb4d2f2476f7f55a1d3b1970893f3392ecb3e96a4cc0a47bc5df8a07a6
║  b4ab9e4340e3a518b96255fe16a0c9aa99384f1d3f02d61d1f325d1d29bffb9c16f1edcf5e46e39b5fabff8bce4b1dc82518dde70d246b2866712e01db33c562
║  61127f16021c1e66371fb2b4c97105a41b8bb67e8d90a2f007e895b617cf24f2acd3e7c4fd99533a986f23a7895d22f35bd3fba87361852eebd1dd8d66c7e4ac
║  2592bcf429e2b57479e17df0bc59fc40aaead78c3472b11054aa66098b778378eda6d0abb6ed9d68a399302e658d412a53f25ae800bce643f12a80628830b66b
║  9602792961418fc51e9579f9657f1ca1017bb6380f26bce617b7f66aa4cfe5992df87e9922f90b06ca4124bfc1e53441a17233740398bcc802d61a7f4044de2b
║  e7d61961b595778bd425660293f345e50f828be0ff5681bc15193575cb307192a078e1d48c91c1fd756bb926cc7371ef149ede1cb5cd4d4aea17e5f63e20ef70
║  f8694012652c2431a8ff7af45e5115f6dced86e8184a8c771e63f052c6310f3083ac98e36634374de9972df97b56a9e2e76754ff407dfdc4d53b72cb0f3f2b0d
║  c7fcc935f0caeddf4c899f8ab1d5306ac4c6224e8657cbc2ef69332f21343785f6fe4b74df3180e945c005c45089b554667c7af636b95abc2ad3707e496b48b3
║  2bd9ea7a9233b986a4cb1d9f178f39b6a34411855e40d1d683b93dbbbeb738b23986db770c7aa318ba229b14c6d6992e5f72e5cc1f1e0035a0972954e2dd5b06
║  6f15a529597514815b27c24049974fc2defb81e72e2898300674a813aa2f9d1512613e7a5c09e351a8596f0281bd300be2ad663d1c50070e9dc1fec91ccefb34
║  cbce4e77eb2524448f36fabddfebd729e37a75f49ff3054d3f3256a9c270e9fa3c8dbebe5b48040da2ce610c7c10597c2eec2469a67a3163f1507e5dce9431ab
║  6c824b284cea676dc00ad2d586081c00a230e248a2236a9116ebd68a48f4a32ee62d91c53a86b65c393946e5cf81a9afada845cf3ff9ec0cae86c76f7a57aaeb
║  05e8151f1cc8e10b580d7e8feb44286e358ca99620fd48af1d8f7c5326aa5112b174899de1d7968d893d0605ec35a9538bd62c4c184c586b4f4e7fd64dc05f1e
║  7efd3e7b400e7734ec63a73c10447fc07e44942be459c3e6376dd9be3b12e0a5d32767d9680385f81f0acfe8b9d723936859c134bc5b6a93394a0a17c63573a5
║  fbbc94505b362239fcd4d6e912c86ecffae4e87de64ba2b90c38ba3ba690b9216d2aa58564a564fb1f453213df8477addddcbd180948b7b6cd479e37421c6f0e
║  0d64f2e0d2ab14a1af3adddc45c23b9f6ffb55cb1b0ef306095002614d9c9512b256484b985ae665c27e7b15485ca50e94cfcdfd98c49a7a11cacd28acb0ecb2
║  afd1151e0d9b9b72a47531396758df3c5c6f65072dccf9102b80405107685f89f0f1b2e80bb0d8c950805ce1010853fb05c585e172a11eeb8f54429e99220bf7
║  0a91f3dd5ec93e787821033670c253b6b6dc195cc43aa4ec62406b48a00f5fa21b5554510dc49bb8cd8574a56d3c2b9bf2b191bba26e2bf254a43bb69f8cab6b
║  85f4f8bff0577cdbb3fa9c801129806e64108b4bb8039d1cfcbd89cfc5355fed2cba6986b1fa78635c06287aef166ffcab69194f8ff09dd56b5aaa1fdb5a4b08
║  d54b18c01a0a2bf7dc926bc6611a3db000ee5a1feb8e98a11d6f31adb7932cdc2e835521976d60c145220943c6e6c9553096d0d686e0879a79004d5f7144a9a9
║  ccb587bf246c7562f6648442b29b5d9e73a33bb39641644ca5660020d2ffd5a5cdf0c7c63f35de7c1a82e0f509493e24600143db86e6f29726d380a4bc42b9d3
║  b081e2911464340d9fac5ef87dcfb072a4a26f26f94227406f0f88927d0071a0985484187fd61e71cef06ca81f88d4cc1f14b0f3bec699509eb443f8effac770
║  f56eb03ebd2bc02a3e70535988a7152644a57c76f51adbcea8c9711ccb65519981d681014d88d915dd875bd9fdc08a387278f46a9d51df1365104f9573264b1a
║  73e084dc3b79022a066883237a5d6f909842cd62635e6fe123f983b3964db52ba41469ad5a6aaa927a44073fba08fe49dcd1dea694d18955e46e9cd5a3969f19
║  68337e4bb6709bf15d5d534fcf0db47e396fbc0aeb83b86ec360562b64665a12fbb7473a9c521fc26c147423df72fd341c1a36d0845e7fa9f142d6e682b78bbe
║  4e1e59df4cdfb1b40c82b2fe20e2df37c0ed0dae8522abf1bba5fd01fa2285b5095b3d40f9f6fabb9000d9691c7a39bee47d1b4c2e0b3490fe0a55eb2cf7fa5c
║  d83e38f1932235ceb520adacfeab10da6c3311c00a5ba0224dea6362e42e31d336ab44b4cd038adfdb476cb7448cff945c50a63180e053a204633d31982cb5f9
║  d07043985449f18d24734bbc3c4ce8b90ee285891e8ebcaf9629177c65678bbc05b5595a9a1e0e4039dfb2fb086e28fe8c86b84778b23df05deb53f95f00c971
║  d57cfc4edf38929a3dcf7fd7daef99fe44ec417809a38eae8e8af234d53a52aefa40a8fa5fdf549de7f76a51eabdae8d28095ca74a4718ba7176d425989ace43
║  32e2ff7a4142258020b86758d37eaa77ab4dd9850ab4a17f6b858fe1b8ad4504c9784393e48d25e8ea4651d7b47d70bdd7f0d6bbbce43915b58909dd6dd20459
║  f2f85ca056e1482260b9eaa7b6a834a9ce037f779d41aaa0c933138fe5a4930cfb19c313d939aa8357dde6341b31f3c135c3ca0fd57764f4bae97a5648289de7
║  305b7a869fb2e224273d707da6b2b6ccfd020a0ff35560757a7bbff121060d3d508cfa1c4e53697fbddce4e8070d2497b0b4c0f8fbfd00000000000000000000
║  00000000000000000000000711151c1d232c36
╚═══ 1 ═══╝
*)
