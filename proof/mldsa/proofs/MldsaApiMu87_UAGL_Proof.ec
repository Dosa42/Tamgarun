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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9cb7d6e95ed2c0ce4379e837f0278cb9b669276d0c0588da6bd3813bfc641e4bce531446e0ae4c0f2fe24a6fe6280986ef54a474b7ad195ca3fd09990e471409
║
║  b6ba83c477bccaafb9ddd8e42ff5a7c2ba18e0a94d145d776be34e2cf609f29ddd83e31036020f8b00a9fb4d5ba34b0d655d114cf164caf8fa4b16ac056de1db
║  cce2fb11890b9cb9993475b6effd35fbce882600116048da4684cae6fc84592769c5aeec98c7a16ae64a802da6be18e9613ec53f64b0508e9635f55e22337551
║  cef4592b18eb8150ae7ca1f11fb0b11568f9d5636b4742a32325658094ac1c56bd171039cd46cbd01efb24157b0cc39017f2f3c3ce365ffa6ace09c3939d1a58
║  65c4894d4917528a54390d48f040a96b9187d78ba6eae0aae8af70b4e9bafe69eeb3a1210d92442d3acd33b323ffa9c2e1328da8a2bb28d06abb15efe353341a
║  c08e8fb33766921340aab1eb860157e6aea6438d7c2c81c26413995154513053a19eb551730b9e3633eb648d8c475de16ace6bbd6a1f42d6d89b38a1ebbe966f
║  9c1c458f9758c1ddb3ead71cfb68621565894a36d749d10be02e99e1b1f43b131efab2d5e275bec817a21aa6c62729fc3c826aff268e1a06876d365e6644a70f
║  21d15883ce81ff537a5cdf65b9f437edef3b6ce7bbcb57d51a974af2fb2ac638c57d0b5b7c5038ae966a649563da36309221667917baec95c5eb747334b77d4d
║  bcd58d96f3ad44f10c3f5acb08aad407e442f2a4a3837e97b39cf7cdc5af750f7b23d144aa42bdcee440649eab5c8fbc3f8e29591607d95b3487b676ecd304bc
║  ecaf4bc8bfc619be2b8bc79bb8a72051241a67a6870b06f1bd5d653c9672b7217608f299df4faa0e6a5bb12a05ea0a267e76b26bb8efcaba1060530fa3b36343
║  e3b6217e60fa7b8b00073041292bfd450401ec9fe7aba794ff0393926026fe4aa92ede98ad8ece5c94cb18651afe17d8423d2f668668208ea9f03f015bded58e
║  a12d9bb5a25c8d38c9fb25881cc30125e4c271332727cdbeeb5694930cd0e04ea3d5101c18219aa58e9b61d223668bbada7e5b0df1455115b1e4b4ad3553b152
║  c2220bce25ee8e4f5e80e7303bf6468e9bbc4818d4618d98780e8160e53f9d6c073f804fcf43a3ab0a96c6e3d0f04e2db31854f668d26b31a3a1d9eb1593fbc7
║  ecb91879686ce454056cc3bff03aba8cc38c4d35e7105e44cba7d954e8085bfc09e685cd1cf3cd73da6d8739c5b926fed9fe9d4f9c3ea3c6e13c417e83eab150
║  934a16bf57a55d0549a29df8d5240b706e6fb64a088d9b8580faedcc73670e3120a403ca9cb02c87d6836fbc1d8fbeec136c7c477a50ac98a8f6322c82948d1e
║  11906b59e1743209cc7154637b9b83c355feef2e3b0c099d79c021f1b6562d16ec54ad2dff10be2d040cdac1dc61f53118a1476339dc03de4c58c1df3e4654e5
║  3f137905106d4d6e96ff3b6df175ebd2ad491123d137944646eb50fd06ee588c5c38a4e69657a71f8840bf48cc497681b615d774d45bc8de6de6d4addd4b0d22
║  ea4ea5a87830722724cafc0b8e27f53eda7e8aeefd3f1e24faec617e079c6221837ffd7ca65846d64e83aa3aef5857da95d2fa576640ff91d1ec0f1e0e38a672
║  c8171182051d5c83c7e4b66204dc5d6e55fdfd9da7cc7731461dcb37f452a9bea639af6b1a7ccd53322322dc8b0bd777852474ea5ea39a66210981138e4fc546
║  efaafa1ab4f3dbcd1df3fbd17685714e740b7a85e9b98e6cc61e385d0e27449d2b34f376636ddbfbb729c21ea372b4d2279c0674b291d3b6a2356c4b1d3a681c
║  3b2db48302db9d2c0008c92e51fbf0aa2e2669faee2069fb6af3ddb9961c6842441d7030c50c952b3879ee11660939ec83ea42ef4a1fe027bf1e764d8cf47bd3
║  71df828d50aa99c0638c2c2f2f4b7b837e58a6f444390844ca1b6724a1a79d069fee7b5dd5791684f2880b8bfdb8108fd1645e58dbb234baebe0388f633152a6
║  52c1e5b5b2f85a7ba26cd778c6c459152e09bad9ebf8cce57918fcd0bf6dc1a329d5fb1aa4b394d9fffffd54e60132a5c50bd42627f7587767c35ab18176643f
║  cd594f26a24532bb286a4331ce70a2705303aa4cf76ae923254162a1036dba2c51342b553739c49869141149190334f44b0c798030d595025f039173636ee9d4
║  8179c1d1d540afce87ca22ca358b547aef896712b8451ef63603c7476faf1a34aa5385c881763f42cd4ff8bc72c4499d14392e488610a0c19ef1f6f8723173d2
║  dc8906c57de958387c1d892f7eeb7fc42e3a0e16a1f9b36a9ec119924b9acb996befbadc258ac6d1509e0ca1007a10fbbf048132ba532db9ce4d76a9224c34f6
║  22d1bb7d03e571284025d638c928507733b6afdd27d0f5904a1dea15d160b9a6839132d3bb254d82830dda9f093263f0907342387e0dd7585e723236a33b198d
║  f0108301905bbc8872ed64f3298b609962517af9ca31051a76c21165ffe00df655c036d5550acdc7063464251392fa3c9c4693fcbfbe37f622064909a7f50f3d
║  acdad1da1f64b61bcfa7b3d2b17dd09ca279c774e641f71a069e66f841ec5178cb62f074a2457e9b10465169dcaabe0e8845efb8446797b4a3bbd0a7779fedb7
║  677b254736aa3623f439ecb8c73b2494c852bc280327cb345f6b6d3a465f21d4395bbfc3ec5411c4c348213649d7bcbc51e61371a61d6570485b43d6925810b2
║  90fc6814f889ad870b75429015f5c15a55e18de24ea48b963650c15c47d076d9ed4a11f774d637b58066dbf026d41c370734082869c0d7bda5b7c13c8eb95674
║  2119e8203511c8f0e6f17fb704a2c5fb03c66a3acc456b627ed104ede640e9bf37e5258c47ec218e0775c42a4ad0deb1bc25d039e010bfbc062e277e0da1646d
║  91eff82f10794d342d3f6c74ff253dcd4fdf189955ed2ce8a07272fc22f010de47e412b8d1ff904960a28edfc94c5b68e76b63455bb7e3d8bb5a2434bf2cf615
║  713f36785b5724f2b0143d5f16d90601ff18eba2a26af36c3bcdd009da40348521022c170ac879d4cc5ab4775b31dda56570194c809367e68bc975de6fc0a980
║  60b092c77cac4e963e5e290674064df65aefa4a91d670d9664a4ec0f1edf91b9d01d6a2278c794fe1f93dc56aca2aa8bbf776bdcd26b7dc0dabcec548cea373b
║  e0b7236239afbf30c715dbdb85b090d3c532a046ab5d3b9f0857416c0faeaf7f023c4a40c60313f148fd82924a3a39d3d3b78a768f4c90886e337c08a9eecbae
║  26e27511d8feb1008b1ed787b986a5c667587186710a5594fcdffe2a5b35a7786298bea9cd075088ca99e69ec2591429ec7e3dc000b8e77cdb09dd96fcdc0ba4
║  c3764d328fb7ed8834c52a48eea608951654c02c7735c3af33eaefe1d3469dfbbe1cab2ed820cf83d306d1292c9b8b73c4f69152c4b4270d70a05005dd25d9f2
║  d0dcf0db8bb0237f7c8ad016ccb4e88286a945dfcdbe0e13609435805f8e1ddab70fe70670783db55f186c5b5ae6e36e6b31a5793c66cfa7a7d8e83645b80864
║  f7ce23342cf8696aab951aa5b66c41d8eafbca3326ddb487e74bb78dc6184bb80639ca8615969f52be5df33c5c6d56c854ace476ea270147f432b8c7aa4d3d35
║  66ac3cc16e7fabbf0016c920e5c91108a22c07c3d512a5b7ccfe184586c361c90466bb9c499d3f57c65eb980af748b2443ef58603c14852ef5ea05a8bdb97da9
║  0613fecc5e98cafa3f8190a384faf03aca9cfe9ac27bf61ee9bc528029379a5f34950568e54dbe1239c51d764412da86f0ba8a27c728e81675df0f0b31483225
║  b9f73f96c961f163c34b8cd4687fe11355e77f60f8eba2076c5f94c8e2d71112a9f2c15b02977a93e51302ef0c9bd088bd8330c38333cdf04ccd097747cf5644
║  5a80af8d247dabd8c53699e716f609ba13e69d36cad6342647e008744e49a5af6c6624d33081000dd84716c27ac5ac595f598924a2c589271d61c6631a126601
║  e1585a911efb11414876df810069aca0ef8c5883a720264645f575693f4ce50ec2f66e1b806c6f9b1c5e06db6f5b6ec38fb26bcf80a23a56036b7ad5c6331e9b
║  d2dc200b269729335ccdd943e6ba33207c0ca09d77ccec15c5a17ec84068a46280efe98a1e04f259150f4184ebebedec52299de0e043590c04709977aafdd039
║  5438d80eb7d98769866e051fbb7a24e90a271c1f0b82c02b3487fb50bf872c4b8959243599fb459924f1b261db117481c6958dfd5c2a58efb2ada12c94f731c0
║  57b5c6e74bcc02928c1c7ae2095d1b3a7ae9902b866793d4c78f1688264a0ea96a6009ad76cbd750bb75b78d7c9b3f50747300ac2832185f98fb823d9c0ee513
║  4b22249a9b66e24193c4e56a603b8396c4dda90e38b2bb5775028998b05324358898938fae418c83c38bf788e3fd2487dca9fdb3a1a2eb99a490d90ebbbf1fd8
║  0e20886cb20ae42b07ac3a7e5b8f964fef9ade8a5df0b7dc8696c4abe4b54d5001a542ff71b0cfedd7fc156630d4fca40c1db025ff27afd0ae442e3469f8262a
║  b054f35f44da3f8b09e6e27f1f9d2cd8c109feffcdc23691bf42dbed3445e5ac95ba1247e740674e734161831ae55cccdaf5ddc25662a503d1a56d346f8f4f22
║  799dc24ebc1d42c850122d5be811c8afbf56dd1a5f0394e014c55b02ca6c4e307da96db2afd0c05af4c44f8e8c33fce261b828498864a002bba78629e9ebb7ae
║  d88b582d6e47bb3ca1fb56b904f845fee1132991508b639e62353fa6afe44ab8fbf2030b45fda1b16314625d35722838bd6b9eb00c5d6d7bbbfc48e83820b286
║  b69236a4544e12fdbe0804561fc2498ac2a8036a4cdbf675be0de1908412fe80d901afe37e140b9ca0626197bb736451470ad401a4808d7cfc0381dd3315a1a1
║  692893bd5ec365686f19c9096f3f7c56fda13e005fd170270a965efdf38198ecbf7f30695200a512c0cda9261f9d1acc6f5758e9a5b3bdc5fff0cd563d907e76
║  780afe8eb9777222a69eb73de934b8b940d027f4761994f59b06c9bfd4b22425ef1beb209276a6cf8c535c4c7b4658c72a5540ab944af51d145ec9a58160d87e
║  87c08b638bf4b48f4501aa61d888f6d4312b1fa1c4fddec4157bfae61e85fbab6408ffdbe3255964f2e167c0d9cf1196cb92e23cf584f1f95157628e3d1cb463
║  a06004430992d8570757559bb6f89aca3b29abde14ba99c6493359383b7bcd05d37a0fe98a72a87bc903004b61d237951a7283220726305e44c5660eda90feb0
║  bfd503072cf9f1e6f5f56613ab855b2d8eafc0213678aa9ee4fa887fe061bd1478b138260424aa08eadb069ff44cfeec68f5b34a2cbab4b6ada07bededf25116
║  019e49cf28c964db50593431aa2bfc971424164e0d4b5c3492bb3176902965cf74399af59882d01335bc361dc9a26650bc3a4ad3416cb2fa8fc0ecd0c9887ecb
║  d4caa5227dd2545eafaf212512f7f3f62b6a3fa605fc4defb507a079b90c3088d41a0b91eef699fecca707d1ca4ea6f28c28649a94842bd2a223ef244bc55727
║  17859b658b3ddf0f81899f4eff3ae6b1cf16df08f1142d833ec7657e2beaddbae43496cac228b05cb49438fec6658a465643ef87732f441ba7d485264a8a53e2
║  41a6f24d32a79398c28a654c823c4643198b95d284fabbd97152b001c6fc6a163068d2827a4621bcc0e35dcae358d07cdd170bb8b4ce3f21404f44c1695c3d5e
║  896b2ed3a1e8bd8f9d80668580019deab0283436687a8f0562417662f8db6b07e7e7288eb13784fa0d291ca528a2aa3a949cbe690ce081eba1ede35898998bb6
║  fe0fe596044a14bcedc9621b8e598c47c364992dda2d1e88648460758d6586575d96431bd81f49e67f41a8b208e27240453cdfece31738f7b201c8a92846404d
║  b809b92c4a03b9b82fefc3bc3dbce8e9a3c034017132cd99ae1f4372d1b19e8f3ead761883a7f61b7ac483462e7268d41571c7afb976a2384d023f9d33566282
║  254a01f9ff936a98a8bab680e990e0353ef0cdb019bdde12368f6edded7e4f3066ddd17d8618328979febb9d41f3859d957b80a940832a5d642ef2c868261f9d
║  864ebd6732d76e541d17e46267269f031f3172f1859dabb247802a366ca458423c67a2008047a49a991580e07e22a9d9aee2fbaf6a04f259b111b69ea340d8d2
║  1045c252154c0a4e948b2433b40285c4b10af3abe2dda380663bb9c4ed25e720a2e42d91510b2fb1070c2a1bd4b2e5b6dc56c403c2a3cecea855390926c7f5ad
║  db25dec6d28a0052d5fa1bd2bdc74b1425fc262fed7cddca843b69989d82bcb725a248509e76492f60e6e4e909d1bda310d43dd81ac05127e26053586594a7d1
║  32f1ed7fd79d69dbfe14293e1be326e9592537a9f8ec5cca65c80e6656c11225208f03a78f7c240c25a519d3915b69a163ff4bf54130de903e5dc4933b3f1503
║  2e37538b62dba3c2c9bb5d71aef162d219997eec3e66741f46209ba321a015aa155da56639404e73b8b59b51d9c2310e1d652251ddef63cbc055290434b53b1f
║  192025586280bdd4ed43d9063a57719abcc6e3f00211196f8c94a7a9b0d5bcd1f0f30c1c1e2b959ca0f3015c78b1cdcfefff0e25618891000000000000000000
║  0000000000000000000000090b141e222a3237
╚═══ 1 ═══╝
*)
