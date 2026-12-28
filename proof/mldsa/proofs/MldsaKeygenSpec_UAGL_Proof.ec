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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  adc928c8faf30c5ba262d55037f041fde8cff56b4419411d95b0fec7ed341116de0bf5e9d784d1231747d2216214482ab9153931ebce6af1dbe95a9d30fa4106
║
║  4d4cce8e49edfe59d0b850cafe08c5225d77794dd81b627e59752739f2ae8f71e0159640be0c65cb37d07acba90e7e9bc1b44e7c2f52ebc52428d47c2bfc733b
║  adad66564362fd62269d59cdeebaa6fa7466d23a0bcfb0d4415b1eef364b02d52d9ed550dc99bb0e4c898557f756f817587c475007265c535f26c447965024cc
║  0fb040403d75a22c34bbcf92b65e3cf8fef348ee36235b0542915f65a906625c34ec90cad87e3660d7b9e44de9a585cbf1c825ed3ee4c41649c21b547709defc
║  c714bab43982c168f1899fd4faeba63dc9621392213e833a3770bf1636c0506fd2683879c7562d5874d03590ad092e2bb6dbf57366000709f51e320217518a56
║  0cf54ae401abae59e4c3e0d360ea6b83e80a54d485688a794703ca11127e28bca34f420c4c1eb9c65b98057d449e4eab21eba3a04bda5d3e8e201876c4f6714f
║  1f234e35762f4a2a7ce5d107986b31630c251beded8c89e87b1e0588f2a2119acf862146eda4b1aacf46e253d7b9bb4e3c7fd6cfe3a2f876b2a32c9b24b8d911
║  d99046ead7ec2863316321cc2142a95d4624c904610c657c95ddd467a218e6597efb45b0092a56c4a8528379783390b1469b9954d48efe7cd060855c4cb79ca8
║  cdd98b54161309be0ed9cab035685c29420660cfa0243d03dedcddd60baccec76121677b294bfe7d5c599c4a6149b05b5e6bdc021d864b275eb453884ecd9411
║  eb987114fc3a0aedf261e7496bfb1deb774ef7d52af0c97a8bece0158aff429f427eb073f861160127929924f66256f27cc84db4aed7aa44ad65a7225bbba229
║  23808de59a169ad5084ef25569da931a0b76c1ff1ca30faf76b41580414e46ad0c2e1ab623b736097a73e33ee01b75b4be4eb6f27cfac6d3b66b00683934df8a
║  e4b3f25a3eb1bc317b9fb43f1a3cb850667b9bac3159928eb520b2e00f784a2f1904de2fe40da802e4ea716d5cfd3fe4aaa1d7c3de74a4b0a287b476c581d6ff
║  196ce02b6e214d28914a4b2b7eb5bc0c2ad0fa9f164c072b7d5bf2237a9b38842f0fe6440643e0917d78cd0dc3105c6ca80731025a2ebbcad62a8c40ee6605b6
║  24fb4ca8ef8b4c624367aa328b372158121ede4cddd5c7ad11a5a7676ee3521d5bfeac8cab0a1d41e2da7b3c09774d9b892fc9c98b148aa5cdc05ae0faa60ff7
║  2f1ec15551bc22845f9eeb19c70a19ce2f7c3cc2771bba20ab47a1d890f19f495a6776676a6480997c347296944661ac01b3d829b77f622870580dc19589479d
║  f0195972c5822ff983ab2010baff71c2262a932794b1da42219759508e640fd6a349f837edef35446c3f0326b9cadf9ad444335de7f631ac77b671e45dab37e7
║  313c67d7775be7c7fef258d320379d20cc95d5ae2ff7050b9d4b471cb41c2d57afee3f2909f7b9ae2e2fde1827cd8d765a8f33b562d8c7ccc8cb4e82311119de
║  55e96ba604e457d5a98d99a932b0fefe192d63d22302fb2af53f3d3043441e4766ea53d517c865c838ffb7b9ccca3e2a8fd557340f11f562386a834e2714739c
║  815e8f64d3556b24830432100bc3e77687dc7da90c84952723148c405b42dffa71ef57cfe3cd431ffed15cb29d3f48699203dca3ee4c065fa737dbd8ecfb39f0
║  b1dc781c5490415991fd01773efe123998f3a43568e7d5679293bf351176b2898b505ceabe58e5ac648a9742e39223de7bde0504915e39e221b78ee0ec36fdc4
║  20216194d093c6e7c9affe42ee32d75e62d8091269d136f0b92ad72f5da33ffe86402bce2b000240598c200e8bee438a3f1aba25e1df4d1855af6848e03aa76c
║  60830da306e94228eed74fe5ef898cb99804c5277f821d27d561864a4ec4a266c6433f0c079195dfc6c5f93ecc0804925e5faf83531deca41ec7f2dd111589e6
║  05ad7ffc5a234ed4f6de6e52e04d2b6478b5b2ba9c49eee684332277ffc4470fdfc8ddb21c217c18321d27ee7122f0baa44cc2fbe8529be0afd0ff4c3778882e
║  b6d5eb71d5bf66046cbf9d3ffc990a9a109cb0a4447caffcbdf5d104284f3b99dbc00fb34c12b1ef46b6887e94e95049c343dc5c3d277032ee7d4fdc7e63b642
║  448763b5de927d25c66bb41e67c25cbfdee851f79a35f2ab682efc6b7259fca7da1ce3c8b83352f4494610dc062dd32aa8a656c40ada08469085829ff7a656fc
║  4d2d972670d44cc66c45ff634efff686f29fc437742b118d43ede0cfa53668b1c9feda8b6f8686f7a1f02e1545394dc0a7db6e0ec82989e7c8dfdd5421929a5a
║  fae371cd1655e3f687eb8f01f4a736a383f0b3df7b2df0772d520fa1ec6335d4f176a35fb71ae23467038d5ff91c8e52353439ad85624d5f6fdcfb5d9e99cb5a
║  285f825bfaa3279a7a9d0b1bbed2183dbb8fdce74e0de89ba7eee96bccc70979f4d544b2f3c6205a6ff114333499f1ab237e342214bb68e3adae5b8b4464c7f8
║  abf36ab360af307cedeb3e58f1e3e2f12352f660dc552771af3764f3e3d0b6fa4b7eef128e21db1751e9259de5fb49dcce5317c6f2a33bc2bfb457f7beeb8f2f
║  2c7e45495b641212c71bf5fca1fc422b27c78ded6180b4c3fbe6f182858186b600ff79158b734d1e7a6a8360f77f3c25df325afa08ff80ce501b7b1564879c8c
║  2b9014a131dd628a9c88611cdf6a2c882e40dfa8b86ece74d4f4640d6bc130fef65c693f75c21c0e5e1fdf87a3134d35ebaf50f10f2d2ce153ce811179edc6a5
║  a1ccc7e8170ea48efcdcafdef16e47d346723d19a5d4a6079763d75ff2fa2031ae36e40fb0114505e16d12d3e4eb140b90515fa687bb7065c219b453371888ef
║  d299d8d7a6687589e4207a5764f405e420d5eb8a85d29734bfbd586662e22227a80fde20deb4c9c9900ddd2737cc08128ac78be537c7ddbbc18964841d537c36
║  c1220c1f2b18e650b374f6104a474975ed758f2512b392917d2242a9334838ee87e4b26cc1e2bf6101a4e510bc9098b21a91569476355f84f7accdf29898b990
║  eec3b6d2200f8f1813e4f694a0437335239baead30667e428a509ce70c886b6f3291e3a2a1064700f8e2851a1d9cdc0a8e01f5d1ca69fee537d7bd05b193c833
║  e27ab679ce884774b029f2b5f7732848a5d70e716f90bb3aa4c9adc6c91b62758f5acced614b85c008c55c82fdfcc5a14e64f6036f5ad1c92cc9d231c77797e3
║  0652db650be489e3117a80bd6e651825c88d105a45c552c9e7b4b86c693515d5d620dfb6571b20cf17c6e24558798a9ca4c7c196d988e20d863360edbafb4b38
║  3f1840949679a82738335ea47eb2cbc876a6ecb4ba8d569062c6c9559fa1df3beb67c849a3c3afb4a01b163612abe2f3652de7e9a25a251d07e4ae3be20a507b
║  cdce712167cfa58f57753229f21803f78025a400dc946cfb0bdc6af6af71b2a64e323e6ee49712536b70d01735827ee7fa4b74fb6f9ab3ac1971d21ea6e0b2d8
║  1f818fe982aa2f63e9fae04d5d6b9629c5bfbd66b257d227c464bdd1c171bfa3016849e806c876cc571e304e9609bac4bdd0946369bbd7cdf62bdc9391397276
║  170ede968c158d9bb02eff558a01ac46af2ade8b8c16fdb1bcd1ce450c8adbe908f73ce2635a28e3dc6990ed597a186f20b57fa46f84204906e25d71fcdd2120
║  c74ddb83080a464b3c74d70a33cf645962770ee19132afd7c7a696e1b3dc6a830885e419d7f9a869c2e592d0984f9a85340cadb12dceaa800fb9a87e620bf040
║  b81c5e8de214245f86f0ba5272aec157f1e453fb2b9aabe2529d8e8cf9392fa7c157fab2867381d46ea7972f3b862f5d97a2d1f44028e6ba8d9bf7d60d924c7d
║  73e6981074af54b4b5481314a22ba3f024201f5e10c18c65e4ca96c5be6fbf2d1887c4faaae9198dba8b0126a88ebf2d5033e73b2cea22e9b22219bea14b09fd
║  2d56434f843e9f3a439f3ab95c391995d8a7971430f154a645f0534aac0fdee47a1aa0eade33a6881008231706de08e5e62ada779c6716f88b5251f52680fb95
║  74e92ffd5958d5a113f9c979844f42b82fa45af3947776db51f5f9befee80048a0d7c31076efc9208dfd4bdba606def7e70f86afdfc085259c552267c9477374
║  dd7f7496865d2b30b9be273b1f74f658dd12317e872ba23c3d5a01b69aad83e6101e7f7ce2b8bedfae3fb1ef546f4ca30d77a0f42387a350cb634cb547f0b4cc
║  f04c4aab72add8df9639063ea4306dd9d7beb92158ffa9e46b4a3e1a865118b21584a1bf8b8a0407d1adbfe08c86f5b3c2411b00989d72be7bae2430e51be9d3
║  37370be5669e0da0abe3edbf807388fdcdb9c0aa50f1dbb09d3d725d9ecbf2b27b48cdce2a26813edaefe5fde1b8e2d4a3a71fc11bded3bacfe4f63bb3a16f8d
║  8552f1fa85cdefa67ae2db3f7fa5742dee52b15149c93b94dd71b75ad018afa596921f232041eaa269aeeeeeb6f7f705421eec0d45f51755bb9ac2460031883b
║  4e8ee4b8b6543e94053723535cbe3ad0b3bc945e4085b715114993fe12c24c72085b6250080288455334b989e46109303ed6cc66be10d89ece1ec6718a56f469
║  564bf3da56094ad3e0b96ce6eccace3deffe5f681825c231d86f968fd12fee14516f53e38e468cc249f6c8e28a0922877e5e7a5d8f348d4b0fbb12c6b2a9a225
║  65bd7a104465c1aa8c4b064c50d1c299c042546ffb25581767945dceb4e8a0ebb79aad2b6805823685a318612e0c72c2c8061d62f7db63dce64e400997718f33
║  98a0af37d529d296951ddb853a0f900b1c835bef6e8b320ad6d697e6ff1676222b43d66abe3c7c6e820b9b71226ae5b6e43365a9be616bd38bcb0ea1e827171b
║  3c23122f70bd8f354483623c63f3b0ccc01051ec33bbb144dc3756c83656248d0fd54d1165292432234bb729b0874ebcdec52de3a1b4a8e025351fcd5b8c650b
║  674c891311f5fc72bd93406dd3287918180608e4fb24dfe186bf4832d45d1eb9683727c796aae75eaf24c5c7a4b9347f0fb389235b9389579123c20a21ea1ffb
║  d10f09ac11d2e09095b840a2358ccbc0b979fd3bda31d773ff4d2ee2e57157ed7bdade0e96eab0cbc558e271e0d5bc96bfe7a91c9081de76e9a9783a4c3c8b50
║  29c743030c641aa82d6e1e5514af281dda4493fd9d90d7db1865edf13affce302b06904a094a51da652e8c4528f31f01861e3f3fb175abb1d06fdeae598f5e60
║  3cec21f9b9c35a4c37a78623c701b8751349b3c2bf9405983f5b16ebe117691c5597ae3cd589c56b8b97cece63f9491ccd53c461f7e7e463becedc108aad1492
║  d798004847fadf7dbe914c6b594169392057805652cf51b5c1144a041519c213e1a58e7982ddf2e22cbd36ff0d828b4d0ba77f0f8e9fecb233333d86d80b7cac
║  4a4450cf12f5a2e88c8ae3df4868bcff09f42ff1f2372cfab554eb210b5703e1457f93a1468622a4c516ddb93c2dbf8acd201dfe87c882276496985e423643c8
║  98ac7243bc8b8933e8f72fac55f8a0150b1e54f0c9d5805880530f9a82700e0b1b256812ea69654582ce2d8bebbfa3ca2f992dc3573ad23b0cf91ac849f6c8c3
║  8b03fcce713d46149569355b1a42e5ad2db2e7dad7e07803ad11746a39e5917540fb764ba5adbb82699428eccbd19c1deb723cd7b360b1b9259ec7c0cefdabaf
║  337f2230ea003226092c52a4b2c0256aba4e485a27f8ba364d52f3a42a9398b9b35d87f3abe3f4a420eaec3bbe2046d0576b853363ad84268b35f8271167eb31
║  aae0bf62be74cde23051ecea44b3af61876204b5e78c8fd1b00c84640639e9df30dee21a98449ee8f384b57f327eaa042ac3d6e7efc7857781934c86a9416702
║  154e5e082006ae78c894581d6f5e70031dddac5d4a38b16fe81f9b63fcc0f97b411fcf65e9619546e1378fa556993219db818c317e6b4b05ecfd6547e280a805
║  a850c9550db1c3c44ee877a763241838f74d4375dc7c565f4c02dadfe819cb8cc571b19300a8c1e6bf9b56e1a7178dc6336e19842d3b71b841ec509e538a241a
║  181b72259055e47dc4962e0cefa00a8e2fadac312672bfc8cbde4efb69bb9e11475af8a989cc8bfbf08844b7f940d9e2241fa65a65caee9041091b49f8a0c201
║  8ff36c03fd56a669994c6fb22650e670cc41afed7704b62747066919fca86740f30c70f508eaa98309e2daba41a3b291c22a5f854944728ad0d39d924cead1c5
║  2e4ca4552c6a577c676c4d02d5cd71846cfccd4af3afa1cec7b719b33c46da57eac36647af297b1a278170d4159d729118e41a62facbfcd4a3657d3ed3e61ac1
║  f548bf229a32f938910f971aa6c573fa1ef453348c6e8416136bd71051a881ba9e2c09d74950550678249a9cb9133d1c9e7de3a9d069fa6bb44957200bb7defc
║  504e7d8e0719399121a689df19e29e89b3c1d0ae07eb19214d4bc08bd18a536912300ac2dac5f0759a602a6be56547ee06b88be8dce840f51959eb1954a7c582
║  274e5e61b9d0dee1e2223792be06202d7995b7bae2f80c91bfd2f818365966747b8ba2b5ee5ea1a3c7e66de80e354669b0bbe900000000000000000000000000
║  0000000000000000000000090d161b252a2c33
╚═══ 1 ═══╝
*)
