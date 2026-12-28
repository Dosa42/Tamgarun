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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  dce8fc2a29dd3baf0717fb8fe0f8290f5eb9a1df93ec1ea1f4b11021bc7f53dd2d9cd7f7940528d70d06df4a69f7b95839a8780d4f48ba096f97eafc98ab7b0e
║
║  fffe5f769152a93b8ce782c40ae0e440c36b30977cf5990886dea64ad20efd2c1986102a50b4e5ea3a52776d8468e52317227b2e757a982076b2ee7ba1cd19dc
║  720c25172399a509cad25db639cbd1b384bc9df5bd92b1c2633210f742d80019fd0717fba87acfaabc118468f96bc2d684c0b6fc06ef7a459361988439ce5bbf
║  a95fc48f9d7fc7e2015c6cc3480345ee44777a6f5e364f80848ce5823b0268b3a4659b28d477f9ac07b7e2f2fb12fd29eaed9b616591e411358ce648682a36bf
║  0964741248a436e423b84e8da989ed94fcad9aa890a305764c6d2f690999a430e50b23bf034a1b02bfda244637c2192369e2494b3bc3b04a5600a48a04028abb
║  b768b96ce9d49cf46d147c2fd0a79616b16d8d0d30f4ac8dd51beb4a79accc212070f8a3ce55f69b8321a9dcb5db3855bb23d7202f291590d340358ae39366d9
║  0a089ecc1e8480d519738982f2158ccbf1176c59d22e4839614663e22bc68b0d8f2d2995bbb6093d66151fa19ddb2e00ac0bc8dd21ff1ec9d1f5caf36d0de5df
║  82bf0eb00239f59f6014f22b2b6b80b6ebb4255e57884c96523dedfa91a802b4335158df682ad90734f45035aebbf5dc4c2eaecde20c1ec30a8afccabe729508
║  1cdeaadf49e6f9cff44a4ac79b6027a53f0ec6ce873797e2160583a183275c6cc2382e35e68622dc4d723b2d1f2a3078be47b55ffcb86a57e64d3c9693edbd2c
║  25a6b96965d66ea2d6910aaee98d6e0f405110609b47cb61e5fa33c847f7d3366e004ee5355652cef554dd7dfe854330e9f495947354323f1e6357157194447f
║  76809c981d5aaa33bd9b6e8dabf421e4f300c91134455110c380bb1a9b22854317297e6afa5ce8f5cb95df26c7427482e81b3be9874a651a7188a5c45b215091
║  41ab1419abf4a93dc20844accdb098caa59d6eb308922c8b14cd9815ceb98d18ad61d724d9f63d431f10468ffacebb554b389c70a68fe66185b83caf85962758
║  795bb54dcf54ce50e05502b8f4d79185e9c668a827e8db59a9adbea28bd9a36a2fce889f8933a80a99cec26baf254d162d75fea21f8c1baf871a29656d762b04
║  9da8e4b61fabb00413cc0ebe6ba7624e23a77e3c444c39f2205ef366cfdb321c92d64c05defaeb7f8936bae3b439ab5edaab4c1b08159c3ab219823d2dc23f4e
║  3e5990d0a477b0763622be7fab045e58fec641bbf79490b4175e7520ec96edace3966b0e635e06606e98517022e91aaa35ee886ca334b953b45507577df05a1f
║  7095c26422103ddd4f2e3ce240151d7f07705c20187f807375761b3ccac94774b056dbba25c2ac5cf35e8219c6a819d4b1cd6b0dd25089a0bc01f5cc84c59dd2
║  7daa825ec13982dbee21a2aa35af222a5ebbef710fe7424405cf257f6e81335582a72662fe5a92eaae87398e59513b4dd7e2e6ca19b23ac1c6f623b638f5ff1e
║  103ed70c5dcff6f05d6053ed633c7268f0ff6d8c5a3cf8ca2a215bdf2025da927ee78be5df9f174373f53d3157526ac0a8697b25da49e01cebd7dba66ce3fdb4
║  bcb0eb8f47f0dbb7a962543f1a9d5753d94d56f02aff2108df41d1f9a6fc65642e90cf319bfd53c2fc6c2da172d159b36748037f6d9f269cb74d132f5ebbacba
║  c36dcb6039dc7dea4cc426208be6fbf48a8d99b6cfc7c4ee252c87a01c3ad9b3696e91b861c396bf1c542d605ddafd18a4dcdaf6ad803b5e214348daff5326f2
║  33897986bb2c35ca7c84eaa716d640e042fba414f28dc0c6bb4e3b638d9175398e2f0425b9c77f18be9c448c5f00dc50c9d9b99c6b5aa635eaa79a303d33ae23
║  db28d8b88bbadf7164f97a0191829f98a196465ae43091aa98a60f2e5683cb63f771b5797d48edd7cd93e491043a52c619af0b7d78933a93f2533b19575bddbe
║  52db605d6560add8eb6867bbdf8019d398f6c9e56c83a0d13706d02c34492799d59a7acaae739bb3e136ffc1234e7fe17b8f71fe0f6c63c815d81493103c1832
║  4b7f5456842c9cdd800d0b71c4bf801ab000bb8efe9481dc680fd4d3d8a710790abbb0eba9216bb8ad70d50975d52805fc1791e30711f4637850b4589110576d
║  10a7a64080feed3daf18b96a202483590172c9c21f00d142885062cb0dc7b5ea0477dd9cdb8aa059523f0bca478bb19f9954cae19fcf32590cc59eadfadafcfa
║  927663045650ccc0ce7c340eb1e9cd11e0342a1225c49222603c6cda3cbafd301de21e5ad635871c60bd47db0fa7ba041831f0966828353ce044e6d53b995468
║  48ad963eb33e71ce4525cefc9e1fa537cc4b04ed0082b43ea14ef156b2f7efcd749699f56fade4e1145234cc0cd301443401489c77f41798cf0f5b8fedc8adbc
║  349c10610685248357293b6b5aaa5d2bf7571c23aebdc9f0642363c3da3780b6dd37fd72901e1780f1f04533eee9a2fa22ef17ef54f30135217744d45904dd64
║  b2cda9ec37ed6a72e0eb89f51f8636a2b43eda57b4ae7282b308e79f65f9ce57d5cc472d6607c8d6fc257fc79ee956c88f9d2c1cc862cd2853ad7aea0828c17f
║  766202a4a727b668aa24aa6c2310412e1e6cc699fdbd2827e36e2c0b7f1f6848a846aafbee1b1f27161ac755d90339ebc37b1c78595bd0b30bcf274b052d87bd
║  ee52d165a404ba4c3192964e78fbcbc0b6565c2ee70583087206dca88e5db92d37c76c7e0b72e251c6796b7d5aea9ba869b58961f2a7a3bfe32c840f4e43d127
║  6196a12d80860373862189f22b2636cee7797f6410c5253029786b39576b3aa9aeaaec9a3456727e8242fe630c17b5cd5c83bf5ef593c51521150b3a48d6d799
║  037a21f1b8c7acf8f6ca948358d95f1d4ca25bbce703c57950541567a6687536ad39c6390497b0874a09f3fc8c9c80e38229c332a0ab79580c340eb314bab3e1
║  6ccc4180d6fc1326772281cd82bf4c94f7c650966387a4de46e78b273ecab2bf10db724276012033c4b8baa20d2943033c17fa57262043ecf50bb248da1cff81
║  8c77e43099e909df5396f94a5b5d9b19d1cfe73f67367307907422bf685640d6ee0a25fb37ac089f9173e92abca08f1d96997915559d26de7c1fef061842f98b
║  1212fd76b86c6e50e22b8a1701cb85cb7506cc1279290977368bd09c4ec6f49f3db18659cac3397a98c36a24b0bc55f030bdbc7c9c61a232602416195741beba
║  06b2449b50338dce514ef44086b4679ad22ca42d44bf70cf52cb13aa44581c4b15400a13a5fe24928af4577ef30ac7612c85e921332d9664e1ffeddfcc9f6dc1
║  be9da5497ad49491d53007a56104f6559316342d0518cc3ba0e6aa283b9c2c2c336d0deffa4ff2925cc65947aa0df9ce2dd47893054cab80c8a193873203bf01
║  fabbccb3a5ea6a4215f87719588d3223f500e02f9df460468f13d3a738473404b05d29c36f1a88eec907b9ef2ffb1c031be25915c79346badd02789a5f328a22
║  5ae6693d449e77e7f3dca6ee72010991da040a1ff5e65e33bd8f0bc04119a8a34f706560cd7559ec31c0357ea114cf3c6916b9c2a14d16f8b81ddaacaa3c4e3e
║  f8e20a713e6915929dd16915386677408e2e934b7b3e034535ca1f724b9258d6ac54478ff04ef14cab47541fd8a4de30093f60b15e8ab9f02dbe2266bf4b4a31
║  1275f928c049947c0917ca2105a6e3f15686e99df6fe1e67f5c21929a6df47f1da09430a51597bfe64bdc0a9c9b5a11faa6e0eb6cb39d9739bd79ff75f00c33c
║  9be6e0b6d74fb92d31e964706f770a1802d541f0541f0fb101270f7dbcee5aab8ae986e76bd594d83f3fa6d44e0f971a37828b6999f1ee69fb633a18f054fe6e
║  600025677174b218f2695a8554c03858216d5b0ee8a5a3f229ae3e13e21a952a5e16e024144b23c34bb5a311a40227b8eced9daa71b94650785337ee74f6a424
║  3ff0360efac2f912cb2b54cece0cd51e3f98a2ae56075de2f8fecabf55e4f2f2e2a900a5512af17aa3e4dfb94393c09cb9db6f50ced5f439e8137352e0b87a60
║  36907648fe5cb47e7bd3d9516c5ca4e649d62c345e5839a270c866975ab17435a5d0405f4b29c201fcba54950927d5c4b3fbd0bc148dcb5216a789174be132a3
║  46de812962bc4326acf3e0066ea3fc73bc0623c4d3d4e909ef99a80f1a62c49c545a53201b948c910f3d7bc86ef273b034a0e556c31c32cb734b16efaed32676
║  1c37578a0161a63ba3883a3c3cd7f1f305018655cc85d2452071808e80db0b5ef9ea0b1fe5a98e38af73ae8206b9847bb995523072fb1035fb5219c24139e99b
║  1171d975b4e080647655389f1a174eb4f093897341f8a7c0c7268fe19e4cfce888438f077d8e63591fd180d287c16862387c3103256ef9f476e92d72e967d6b0
║  212c2b84b4390b612a1db9a39bb970731b7aca9a908622072b7a5adcfc0855effd7a618c53b71cf6d594a3f89dd3d7c6bdafe2bb18a545389e4c10a041e4d210
║  ebea1b13ccd8a8a2355ab8d0886aaa4bb27c327aaf020447eafc6b251772246a1bbd859747bda6f908bb30945073cc748fe7eb8fb75345fa65ef8348123688f1
║  e9c7693676acf65dae834ce8c90a9a1a189af9994c98c7f294ad3ed54cbdaab58c39d26d862fce4648484c9276fa232eb444fd1dea8171d38ff0f0de81a2daa2
║  55d054dacba6148b6a6e06e799521161c7dad22184e59d786c21624a1599adf209d8f71a761b3f6c6d1d882c054b813e6752cc2f05c483f553736986f839ed35
║  02501222ff0d597164fe368bce1a90b013613272aa6baf42984c78642d87f7f597bb367b0b66aed6f93c95293aa343216c20a65aa3aed9a2f75781fb59b79884
║  ca61a08072daf70d29bf9bc589e982a4f9e5421309f70a8bcb7eb8c4dcd69d120516856699937af3e290c48cb0e9d0d00dfec4971c1d67d7aa88d7786e0aecc5
║  e1708592df1170556c03236c1843b12d6e5aa43438ec3a17bc393adbd59a2fe319c7ecf93f0e97be0f8172c0840010445041c6bbc7b598e9006c75a1dd9b3b5e
║  71c1ab444935ca3ee08c4fd1b7c8dd56c7beb8a3e6378f9e51d6e6e4924e2e0e1662fcf61a56a484016c29ba88573f73167f0a7394ded3ec25e750e986940364
║  1c27a1198ea52d00ba0d8821f5b2f8b3b04806432ea2f694969398b6567e4ea28fc9348843501b46045b65b53fbcc963d61d1739108495efef3e9fc278d65eb5
║  9238449de16792efa9551f8d8261b1686b8f1c524185fb7b3baac7202c41f7e0f6ae66e3bcb6a4f94e904e9e90cd056f0f8268fcd480a1659a007d12bfcb690d
║  45c62394c65db973bd6fa79e45915aadb49d30b73f58eac9b95c62ef953350f10ad3e7d94d199a10e1aecd69a4e942381dc146e50a61eab2ebb0abc20069af03
║  f35942e57fc44dd0e52c0badba9355fa73b9d84c05e99da2f68bf17aeea04a7a0e26754be9b3840d6a9bfe7c8b35f47e45bcc0b0f09ab34b692cf8b739451b77
║  71459de644455eb28e679cadc1c748f05c373974dcbf4ed25f49b3930ae5e71e035ed7afca962ed9be19e316411bde83da6c434983b1611cac956be3824fbeb7
║  e85dca41446eb508b2605cf785614bae9f190ee10d9aa7394a68c34a32a1daa4bed2aa2b83c45a0843eb318c53b84b9d1f81ffc4532a060987437cc909c77e68
║  c862de7ca0f59521631768be83b90b5e36abb0363e330579806aa2dadda67319ff1aa9c68ea5bcd7656661c64b6699bc8fe6c21fee20b5d09405a94ffcf96401
║  3b0b8bb3fc08465c1d81b188a7d0bbcf546a50418acee890fed618b312823993bde485c0fe17db72ba136d8b286231f1bb5cf24cdea179076c59ede00ca44925
║  1e9d2c04f8f000f546c976ac1623e417232949922bb0966da40589dc20b151619298b46a13737cfdf7f4fc33001ed201ec3b853ac6da71fce153cafeb9680ed6
║  bfba5d9725cd3d36dc6dfbab972a34666e2491ee3625783fc817965e1685622f40cf09ad0f7f2c0b269e1aa4457fd54920c55c40f0f871b1cda4439be6228ccf
║  d005452e8a9b906370ec7599304e7fe516b50a72222ff65f41020491f7dc3c6da3ebee1840d0a85991bc54f633e6bd3ece78e439aa80acba6c8c9de74a47daeb
║  2520ba044e64307bd080521ef2700e8d11dc0aef7bcc44af4dd99794dd24f63ff469e144be2bbd05b9232971064ef11917bbd1f64a5f2656b558ab5dcd5a6aec
║  cbc2ce989d5dbed667051a2676ddddafea58883dc295a382a75989f652f9d7afde40b7cd98481d2fb6667c5d7f08faf7b1af258cf5a038ed31a8853013f747f6
║  13855cad7ef387ef16fc5a40c419ebfb4224e350889ec376c03e08f0d51468ac4bce6aa7859f65600f2a6a3492fc475a2d3aa3ce8fc392c2f1a64613b9d4bc1d
║  11f90ef30cd762adcf485a51bb0eeba1e7bae8e9582eb2fedd195962b806deaf6c93bf4f01a7b34e3d1ef9a362d76ba8befb7170406b1248be726f01edb42b70
║  5268727c82b42d4caeb3bbec010c3562b7dddefcfe0c20405d606170c5d4495b8aac171e25626f9da5a7c40813338dd7ef0508307beb00000000000000000000
║  0000000000000000000000060c151e222b3136
╚═══ 1 ═══╝
*)
