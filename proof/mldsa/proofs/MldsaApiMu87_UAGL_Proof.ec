(*
UAGL ─ MldsaApiMu87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mu = H(tr || M', 64), the hash value of the exported functions of ML-DSA-87 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaVfyMem_UAGL_Proof Mldsa87Api_UAGL MLDSA87_External.

(* the state of the hash function mu, 352 bytes of the global objects        *)
abbrev G_mu = bA_87 + 163136.

lemma at_must : bA_87 + 163888 <= 18446744073709551616 => to_uint a__dsa_mu_st = G_mu.
proof. by move=> h; rewrite /a__dsa_mu_st -/bA_87 at_of // /bA_87 /#. qed.

lemma tr_87 m a k : bytes m a 4896 = MLDSA87.BytesSK.to_list k =>
    bytes m (a + 64) 64 = MLDSA87.Bytes64.to_list (skD_87 k).`3.
proof.
move=> h; rewrite /skD_87 /= -h (bytes_part m a 4896 64 64) //.
by rewrite MLDSA87.Bytes64.of_listK // size_bytes.
qed.

op [opaque] mu_in (p n : int) = 0 <= n < 4294967296 /\ p + n <= 18446744073709551616 /\ disjN G_mu 352 p n.

lemma mu_inP p n : mu_in p n => 0 <= n < 4294967296.
proof. by rewrite /mu_in. qed.

hoare mu_h (_o _t _h _c _d : W64.t) (nh nc nd : int) (m0 : global_mem_t) :
  UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ Glob.mem = m0 /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ mu_in (to_uint _o) 64
    ==>
    bytes Glob.mem (to_uint _o) 64
      = SHAKE256 (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) 64 /\
    fr2 m0 Glob.mem (to_uint _o) 64 G_mu 352 /\ UGhost.safe.
proof.
proc.
case @[ambient]: (bA_87 + 163888 <= 18446744073709551616) => hG; last by exfalso => /#.
have eG := at_must hG.
call (squeeze256_fr a__dsa_mu_st _o 64 G_mu 352
        (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) m0); wp.
call (finalize256_fr a__dsa_mu_st G_mu 352
        (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) m0).
call (absorb256_fr a__dsa_mu_st _d nd G_mu 352
        (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc)) m0).
call (absorb256_fr a__dsa_mu_st _c nc G_mu 352 (bytes m0 (to_uint _t) 64 ++ bytes m0 (to_uint _h) nh) m0).
call (absorb256_fr a__dsa_mu_st _h nh G_mu 352 (bytes m0 (to_uint _t) 64) m0).
call (absorb256_fr a__dsa_mu_st _t 64 G_mu 352 [] m0); wp.
call (init256_fr a__dsa_mu_st G_mu 352 m0); auto => />; rewrite eG /mu_in /inside => />.
move=> &hr *; split; first by smt().
move=> _ _ _ mem safe _ _ _ mem1 safe1 _ _ _ _ mem2 safe2 _ _ _ _ mem3 safe3 h3 _ _; split; first by move: h3; rewrite -catA.
by move=> _ mem4 safe4 h4 _ _; move: h4; rewrite -!catA.
qed.

phoare mu_ll (nh nc nd : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_hdrlen = W64.of_int nh /\ v_ctxlen = W64.of_int nc /\ v_mlen = W64.of_int nd /\
    0 <= nh < 4294967296 /\ 0 <= nc < 4294967296 /\ 0 <= nd < 4294967296 ==> true ] = 1%r.
proof.
proc; call (shake256_squeeze_ll 64); wp; call shake256_finalize_ll.
call (shake256_absorb_ll nd); call (shake256_absorb_ll nc); call (shake256_absorb_ll nh).
by call (shake256_absorb_ll 64); wp; call shake256_init_ll; auto.
qed.

lemma H_muK (tr : MLDSA87.Bytes64.t) (msg : W8.t list) :
  MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr msg) = SHAKE256 (MLDSA87.Bytes64.to_list tr ++ msg) 64.
proof. by rewrite /MLDSA87.H_mu MLDSA87.Bytes64.of_listK // size_SHAKE256. qed.

phoare mu_ph (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ Glob.mem = m0 /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ mu_in (to_uint _o) 64 /\
    bytes m0 (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr
    ==>
    bytes Glob.mem (to_uint _o) 64 = MLDSA87.Bytes64.to_list
      (MLDSA87.H_mu tr (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) /\
    fr2 m0 Glob.mem (to_uint _o) 64 G_mu 352 /\ UGhost.safe ] = 1%r.
proof.
conseq (mu_ll nh nc nd) (mu_h _o _t _h _c _d nh nc nd m0) => //.
+ move=> &hr [#] 11!-> h1 h2 h3 h4 h5 _ /=; rewrite h1 h2 h3 h4 h5 /=.
  by have := mu_inP _ _ h2; have := mu_inP _ _ h3; have := mu_inP _ _ h4.
by move=> &hr [#] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h mem safe; rewrite H_muK h /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiMu87_UAGL_Proof.ec ◇
║  kapsam ─ 5330 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  92945d9921bffdc6d9fafeed38354276f9a594117a27f289a561ac087e9fd4d0f161030c55fbbf301eb663c8780ca0a3cfed94fdc713f46c26d4147d16785b08
║
║  debb890eed3526693caa581bd16c2696d54b3f7b62d0b5dd43ddc5937695314addeab0d7ebb2aa2418ffad7a5cd974a97f8ffbbed7db8b1fe5153b4eeb7d39cc
║  163ccb411bb7d546aa6d341d57de11a00b144eefcd3174b2d9e36f115c5b4e4e5f06a0386be25414ff0ccc4f2c84c60b5b4811d0e69fa4db481536ecdc76f356
║  b1a08f8f723156bdb226b41deb43d3eed873df32f00badfccc60499d2c3481130d76d468fd1983509ce9ca8b2d4111fdb94e267fb093fe5416296a3f118793ae
║  e2e3583eb5b630c727296825ebfaa94c9e2ba4a843fe768ec46b83409a770f893a414cc5e1f9f9b69624c92c68fd84deac8e2a653c6b6d65d04c338c58d74b0e
║  bf644752b9d3005572c6aa1286f73fd42a2630b5611ecfe1a33d94d42edb69647a7edea1ba947dc569c1f6c6548a32c929511178aad948b527a72cfb1c48a83c
║  dc3febedb389607fade368eba8641246c6ffa0fad1f1a002e231802dc11def55dc798cc5786970f8bf11dddb1b4b19f641402277cf33996183b937aaf6c6d642
║  958e731dea4861384d97ea9f03bfe76895925f3b05ff44850c8640662f4d674e7cf22f3b6abca3dbbc2bfce07a3df43f3b1987d5dd17aa01e78f33435e43cfb3
║  2c0f215e665400d4956c25580c40de8fc4aa7a09c49d0be4720c4e437ed4b1920ae4a8e54377fe013d6d149143691adde0286704f540661eb541e5f13e8b2c62
║  19f1ab9b4cdfb592abd6b1aee9a7b2fd26b73b30e37b24f2abbee4a5f3d16d089fc54452fc9f37f3474afa2ac49c60ab7890a85698a4c3da0b7d4f6cb406bd2f
║  99eda38181295e9ee79fe00f7965a3538551c1b6d1e019a1d04c18a5f4b7b321a30eb4c8541e8b430be2964bb10da6ed6b88b4eab6c2cae97a6d09120fc1a629
║  1bc0e8d31a5eb42959768519031a2b20818ad570bdfb41d812d4447a8c24d36786df6c7cd8b8fba9ff897f6d7885baf8eb22a493528e0b1a84f0cb1e51b8784e
║  c058565d263cec0200e6fabcccd840b69920e60bf27b18544b24e5242666202f91bb497d3f6a505ce422c947561c3bdaf66d4714b2b63b0da252c52022453257
║  e7d5547999ca40d24636299b4c73b56d78816c19009b0175e9c5f8508e990fb4b8bf0823b1fa972de638421b72c11b5d25b7e2f2dd9c0a9d77bf3213a2040858
║  f16a8001eb129c5c5ce788aa8645e06a490bedb7cc76b2bbe8a4ab7e24ec8dade863277dc47319e2187d4b88e8d752491770e350f4cefed984e83a93d64d44e9
║  d5863969227aeca3bb5ebb3b9c2cc91013a14f782e5ed307e304104a74f98f883828984e98253e8c6230da0120382685b8435df7ebd48dd228cad94e4e52d600
║  df631fd57230d1106b00f40cfbec7b519fade844adaa4082bdd9c82fba8f8c2bf69d7a3c05ebdfa21f6101ef003c869eb4812a8b3b0e8917d2a8eeba7bc27eaf
║  18fb10994a4eb043a79737a5e7761adc29e49268c5220583c418fc68193e9843847d3b7bd00acc4d3bec27afbdb9dc5fd44a7a8919b38db940549152253c6e00
║  cd0e59fbb4a0c77bf9abf91398036178b23d39bac363072322abe2dec98be9053c2d2a1360fabe9e2424281e5643b0e69a9fcab7a2b65ba2be3aaf05dfa102db
║  56504d294cc7bd8bc914d6384be13f4ff034ce4fe927f7df7ee455e723d6e1e4c9ea99dfc3ece92d7c89e9ea3cd7df6f90d5c6ccef90b4f3d0c6ab582c60a911
║  97c4ea82d0f633dca8be63e94c1e31fcfa74f528c59b44fcdb4884bd281e609593562b8de4655c804b68ea310ef0f46f7706b1f2a0870fdc4945acf3be96be0d
║  bc95312572cd32df7487be0069a0d2b3992c1c1c95566964c8485b43d1e59a902b804d3d06c3cf957f7a13ed3ef8d2e6ce267ae7b0ac764c92dbcac64c3dceb8
║  f1aa77b088327930b9d20ee3b76c7d800d33747d52f964deeb42cd7b9a37af4355d2030d1479e9e0aec58012324ae8535dd9c69340dc7084d1c292fc336c3058
║  afab408b56c9b03ee853e470cfd0492e0ae8f7a31e57b79dcde0d3c1bcd23af7044fe6046f76bb2c6fc362e3006542f5ca70e3d963abb24ccc683b9cee22381c
║  9bbbe51fd5283e2b0d2b4eff7163f18e0534c8a467628d2c32c2f46ce02b4a3dc829d44f3ba3464df1f6ee4aac03b4fec57ca165afc420174e674ca529ee1394
║  d8cb4bfde156a468cac1513670fde03d231d3a0ae1c7e4be5ee886d27e6a3fd5d07b857598688407d96f0412f516f9a5c2a142774d31bd201cce15d229c61061
║  c8e30c79d7a9ed3c04b6d63dd8246e709aebd9dd910332590de185a533770d7203aa919f408b4303d2dab36638b6fa2a6ae1c5237e1af411e975c375cf01d32a
║  16e19f144ff0129014a8ea2d01e1065fd7f492e9d545b234fedef19b781a8ec54bbdae5e1e99eff043f88c049bace0dc32060100886391651b4c107a5ebb88ea
║  c274607b0bda7329a0266ddcc546c1bb524136afbcde85dd335bca63f7f0ef4c1a5b4887fc7688a6dbdc9440048dd6b59f30b9896a3f8df0a6e2b10213135481
║  38f029390231af9fbfee0197f5dac026f80f4c8643cb11054dd4e6a00d4491f5f6c3d3632c53f73a8a10a1da11b27d9ef36751d32f201731755949273a1515f8
║  7466fd8132102b03889257e5579d89c24356a04bd6d37e21d6e2138ef97eb3a881833189da1ab6f5ef2ee9c3a5f784a180ebd35998dedf239bd682d53fb3796a
║  67f7691b26551402d671d95fd76c261caa41f5d9d49c3ec77ae2f3dd1f1628f7ebe200ba3115807f8cff3cf702ed7ddf539ae4cd4ae2122da8646a478c88de74
║  732bfebd5032d4b14039271c50117ab3c97dec177e7328ab22ac1c3e85469d56098f84c7b3d59e98542862f26ebfdd485f21eb03379a2c4b411521ff8dd4d1c8
║  4eccffbbdfc64b7be88b868883b397c2b4dd77ea21551b9784b5d97f0f7c4a5759c8b6611984b09fa011e11c660a85b234380865660082c27d78c5af932a9cf5
║  82dd454e0f58fc8bbd7ca8e8f28ecb141a8180eb1a2ffac3311b0b214ac2eeb073175cd36c2f0eb085546d9b8ae8f85ee33a805f4a487764d1164e72863b4ae0
║  e88205a26547560686d649931de63e831dc8a3e22109627fd6927a3f56b11d93a33fdcb4d2d6bb817c44504afc238181cd8ad4dd0bdd6fdb8d20cea7df5632dc
║  6c5d6a7e7ec0b78cbb9a655e5fb73156712cc6bdeb0e66ebc105897785edc21fe2a0fdffc471cbb8b65c51f3dc27df913e5126e0e3b04fe867459e2151a28197
║  0409f01c895758291189393f93e7525529b6ce4265008485929f7568b845929ac43e39a1203052b233dabc183f12b72c7b4c57900c76dfef9686d785c612aad1
║  d8032ebe64c00b7ffe27197098b966279a16623b5052f8ebef33255aa62234738b0308cd5c09c34faf8edc9e8ebb10fadc5dcbacd5871feb604c2d478981340a
║  7d7d2fff4db1f22dc1adf60c78c2326209ef3f307c6dadeab7bb96e6d626a99ef91269adeccd1a5265d3d12e370b99915a5c84a528b08b962a1f2880acac216f
║  23b684f3f7d90cdefd928ee032b53f8dd9a2aa7187cd6a069e1ea82755e586878247d6253c0ee5b65ab8082f54fde59211e8a89c4cc9662f72e6758f4e560e98
║  959a74b03a75e867052bf4a6db853a9070b02d0e72f909e69e00e3c6c2be86ba6e3dc7cd8094707e47de8f2fbb2aa2a65d530d8c3c8fde3480cfed525dd32c72
║  b152aece602a3389905a5673c9fb44c3a45ba9a0d01fab8115580822d7ea90ea5ea3743f1f70e012a9762d0e5dd44eab60fea88bd439c97ea9b6663937c00e50
║  061895d5d52c8528db89163f2999fbc6f460919d3005bb050892ebfd41444e6edcfe61b6f86b920bf93e7572d897fe7d61f158a629b6d3d82f2483a5eda677e1
║  3cb54511592f3350764ff5584f10b2d1caa9cc3a5aef478a24d123555c1cabb66850fbcb78dca565d65da07a76ef4c13a1e96cc1a50d6d653ac6548969e93a19
║  4e5a320560f84a295af9a6cb12b1e6e66d30b78298aba6d1e031a17ae72a4a897b212ff401f8e61d6b77f299485a6deb66aa3aae3171394868682557c170205b
║  51c765a93766d65fe2daeb7b93ed29040d56728f41757dc766b622085aee3b139a9061dc06b317180dbab2cf4bdc15435ff7a5665f51b513f43020ab4b2a0db5
║  f97401a225fa3566103ad31d20b5741d25f348fd64ddad7aec1f2aa8d1b11b9930b7626c6f0306e030d30bb79f57bd746d7f71029d476b6d239689335738282b
║  f4f299e9eda6bca3654fee9d7b89034002cd5cbfcba5e9e723e7e0f99f744f0c186e5e946f3c8248bc9d6761960e517186dec3fa75a443ddfa5b2b6c5e49c9b9
║  a948d0441647b2715bab8be6c9312888bfd3894d205a579083d933b601bd01168093d9271fc2c5212ca05f5c36cb611aefcc34d52ca877a3244df5cc462d52ee
║  3ceca7581a5b1ca98969f1098de15f356556a446ede0edfbebe6768909b0c3bb55254955489ba63d49de96ac9f5f95d7ea3bb2d24e636553964eff8b012f7a0a
║  98a5ef946ef494e62525d8a98813eba735f182d57cc14ed4fe61b3d5ddb27da2fd5b7e12c3cd5258c01d0d6b9f4da2eb8b46c02427562a7c855ac7bc988ed0ca
║  61900105918f7f60ee246138a00091b2abc6b300efedfdbffce1c101649403b6ea6a220ea7463e915e199935f9d14502e163564a1c2f0c74d17b4e05317fd176
║  05d3a96341cb12f5da849a1ad4986b21ee491f5e95a5d0786f75c3b04b0c5518bbc1a50aadd311bea56ced4964eec4638bc6662687a4846178604cc87bd7e6de
║  57a37a196b9b1b443b2ec1316dc977504e6e923790133f52ac0c7e36fdc75e82fdfc8768ee6cfbd4524558ae21162bc5db02bc155f01a80ff2e3838dd932c505
║  6d22293ccae6b02ea4c6b40d719707423248f1a7c832c79a06fe5ef99d26d48ebbb2b34fcda6a87ec3bc7b1f8a5bef7921066ff88f87a0e77cf3c2d8dfbbae1d
║  56e8822594ff41de013e3d8ce80d7b6ec3eba68e8da05deae0e22ad3d09d5ede5f7c2c339d0bff599c824b75b75a71ac31990517ee5c5558e4134ee0783a6961
║  647ad5e555105b98d4431838d667102f921360635542745f6e3b8b3be5bce15e12e3d9a3094036e98a1d8c31959a5fbeaca57137b8da3fa3fff182c97c062268
║  0d256a703e9622ec9b071acd0485a97badf55f5de60722471f55fc4fba0150060f2ed6b3206aa14281d6ecbd1f4044b2fcf13ef482b825d76ca0113dc6c87723
║  fb423154421215c34a067c28a55936441161a08da319600785e1627da846908d884c627a0cad1e5386fcf40937ecf9522e512292f380ab1738db04204d86dc90
║  634923cd7e5a71ca09f7a9323ef75611cae83175a5a03b2a4773def9681f70338815ad216f872668aca4570ea8f17c06784ebc86da53870d20bb603bde378ed2
║  b2b05d25f5b9183a74b898805b832dad0873c71ae9983a1fdca8e37f1fe79088d007c2041701c3c4f3ace39248df65de89fe35719bfe982c6dbed731665afc92
║  49e45b0445717f93e553ff15d850d5ad0b1b9c30c3ea908ba11726edc09d4d47a54b147374e9a1a0ccb19fb55fd929fc625a0f0c500926f727163558ee6d0c2a
║  059ce0566b7b291353a8257943b4f0e7eaf155df0bc053a79f212bd48d0949ab854b1df8a7fb95be5d6c6bc810b483441652a284e56a2b6d43deed7fa4ad372c
║  288aa576b1e60c5d4c481e67d593c78624474fb217ec784f1f309cd8d36524ac852cc7f004f1df54016cb3434eb25709a7e40773410b5c0554906b381342c3e1
║  6db40e4e919c5abe05d2ed79375f349f79d7ad1c1b8e4a05d4139afb05597c049dbf53b976a0ed68d224731a0597bf321e041e12277331a5929596612cdcc8e6
║  0581308fd79af451fbf6a4d56016f7224c338d0959e35cc5529d6f281340e685d1bb0fa0fc1549f0e57025b4673bf3fed488b9b52b8eb504e0664cb74f1c18e9
║  055ce3d8bb1c1c81d2a4a5750109f262f592d3ed23efb1365a77b5b36061a141aa635a0a97956ce938d9d55112a1e96e728dea80664be6717b3b7341c9b8b344
║  c9f6185eb0d8fb234b0c88fe6d36d413f9e54882f797c684963dc18b844a3d2861b2197ad438ff0e6ead0a6e23a29a4cddefc47928fcd993e6566cbe08e5b5bc
║  7177ce482fd956303b3a2d086e5c6390e3699d947ab50d009ddc1b73058d5ea8f9823bb103bea1b1024b9c5cf050257dddf99288f20d7149d23409083e283a49
║  0e6f02e2938d3b2185016894810fbc60b4154f7367af1bc7de4f3ad91476f5a702f3d717f8b863b506dcb1d01901fd143a6d8d564da27a14968ebbac469f83f3
║  a21fa36906caba0448b0d0260c1858ddfc55fff9d0244ac6f1bc18b8e9c13400535a365063039f9669a4905abe7ac9847b0be87e62c372366e83bee53ceeb28d
║  133c41496278939ea1a5aad90814506987a9bacddc249305062a3e677a98c7060c1725282d3448828c90a001252b879ac0da138f9ea4a5afcce8249397b1ced1
║  dae10000000000000000000c15171f2b323a42
╚═══ 1 ═══╝
*)
