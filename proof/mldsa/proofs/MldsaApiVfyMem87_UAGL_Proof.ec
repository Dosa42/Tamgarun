(*
UAGL ─ MldsaApiVfyMem87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported verification functions of ML-DSA-87: memory *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import MldsaVfySpec_UAGL_Proof MldsaVfyMem_UAGL_Proof MldsaVfy87_UAGL_Proof Mldsa87Vf_UAGL.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External
  MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof MldsaApiSign87_UAGL_Proof.

(* sig and pk for a function whose stack range is F bytes: 1456 bytes of it
   are those of _mldsa87_verify_core                                         *)
op [opaque] avgeo (sig pk z F : int) = z < 18446744073709551616 /\ 1456 <= F <= z /\ vggeo_87 sig pk (z - (F - 1456)) /\
  bA_87 + 163888 <= 18446744073709551616 /\ disjN bA_87 163888 bV_87 108800 /\ disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 pk 2592 /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F bV_87 108800 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F pk 2592.

lemma avgeoP sig pk z F : avgeo sig pk z F =>
  z < 18446744073709551616 /\ 1456 <= F <= z /\ 0 <= bA_87 /\ bA_87 + 163888 <= 18446744073709551616 /\
  0 <= bV_87 /\ bV_87 + 108800 <= 18446744073709551616 /\ disjN bA_87 163888 bV_87 108800 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= pk /\ pk + 2592 <= 18446744073709551616 /\
  disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 pk 2592 /\ disjN bV_87 108800 sig 4627 /\ disjN bV_87 108800 pk 2592 /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F bV_87 108800 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F pk 2592.
proof.
rewrite /avgeo /vggeo_87 => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13.
have := vgeoP_87 _ _ _ _ h5; have : 0 <= bA_87 by rewrite /bA_87; smt(W64.to_uint_cmp).
smt().
qed.

(* the objects of the hash functions, the objects of the verification and the
   stack change                                                              *)
op [opaque] keepV (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (bV_87, 108800); (z - F, F)].

lemma keepV_refl m z F : keepV m m z F.
proof. by rewrite /keepV. qed.

lemma outsV z F y : outs [(bA_87, 163888); (bV_87, 108800); (z - F, F)] y <=>
  !(bA_87 <= y < bA_87 + 163888) /\ !(bV_87 <= y < bV_87 + 108800) /\ !(z - F <= y < z).
proof. by rewrite /outs /=; have -> : z - F + F = z by ring. qed.

(* a byte string that the function reads                                     *)
op [opaque] inpV (p n z F : int) = inp p n z F /\ disjN bV_87 108800 p n.

lemma inpV1 p n z F : inpV p n z F => inp p n z F.
proof. by rewrite /inpV. qed.

lemma keepV_bytes m0 m z F p n : inpV p n z F => keepV m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inpV /inp /keepV => -[#] h1 h2 h3 h4 h5 h6 h7 h8; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h8 // outsV /#.
qed.

lemma inpV_pk sig pk z F : avgeo sig pk z F => inpV pk 2592 z F /\ inpV sig 4627 z F.
proof. by move=> h; have := avgeoP _ _ _ _ h; rewrite /inpV /inp; smt(). qed.

lemma ldrsw_vrc k s u : u_ldrsw (W64.of_int (vrc_87 k s u)) = W64.of_int (vrc_87 k s u).
proof. by apply ldrsw_small; rewrite /vrc_87; smt(). qed.

(* the core relative to the memory m0 before the call                        *)
phoare vcore_fr (_sig _pk _sp : W64.t) (z F : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa87Vf.f__mldsa87_verify_core :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_pk = _pk /\ UStack.v_sp = _sp /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) z F /\ to_uint _sp = z - (F - 1456) /\ keepV m0 Glob.mem z F /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u
    ==>
    res = W64.of_int (vrc_87 k s u) /\ keepV m0 Glob.mem z F /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mldsa87_verify_core _sig _pk _sp k s u m1).
auto => &hr [#] -> -> -> -> -> hs hg hz hk h1 h2 h3 /=; rewrite hs h3 /=.
have hF : 1456 <= F by have := avgeoP _ _ _ _ hg.
have [i1 i2] := inpV_pk _ _ _ _ hg.
have e1 := keepV_bytes m0 Glob.mem{hr} z F _ _ i1 hk; have e2 := keepV_bytes m0 Glob.mem{hr} z F _ _ i2 hk.
rewrite e1 e2 h1 h2 /=; split; first by rewrite hz; move: hg; rewrite /avgeo.
move=> _ rr mem safe sp' [#] -> hf -> -> /=.
move: hk; rewrite /keepV => hk x hx; have := hx; rewrite outsV => hy.
by rewrite hf 1:/outs /= 1:hz 1:/# hk.
qed.

lemma keepV_fr2 m0 m m' z F : keepV m0 m z F => fr2 m m' (bV_87 + 106560) 64 G_mu 352 => keepV m0 m' z F.
proof.
rewrite /keepV /fr2 => h1 h2 y hy; have := hy; rewrite outsV => hz.
by rewrite h2 1,2:/# h1.
qed.

phoare muV_fr (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (lh lc ld : W8.t list) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\ mu_in (to_uint _o) 64 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ to_uint _o = bV_87 + 106560 /\
    keepV m0 Glob.mem z F /\ bytes Glob.mem (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr /\
    bytes Glob.mem (to_uint _h) nh = lh /\ bytes Glob.mem (to_uint _c) nc = lc /\ bytes Glob.mem (to_uint _d) nd = ld
    ==>
    bytes Glob.mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr (lh ++ lc ++ ld)) /\
    keepV m0 Glob.mem z F /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mu_ph _o _t _h _c _d nh nc nd tr m1).
auto => &hr [#] 8!-> -> hs hG h0 h1 h2 h3 h4 ho hk h5 h6 h7 h8 /=; rewrite hs h0 h1 h2 h3 h4 h5 hG /=.
move=> mem safe [#] h9 hf -> /=; rewrite -ho h9 h6 h7 h8 /=.
by apply (keepV_fr2 m0 Glob.mem{hr}) => //; rewrite -ho.
qed.

lemma av_mu : bV_87 + 108800 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) = bV_87 + 106560.
proof. by move=> h; have h0 := W64.to_uint_cmp a__vfy_A; rewrite lea80 /Mldsa87Api_UAGL.a__vfy_mu at_of // /bV_87 /#. qed.

lemma av_tr : bV_87 + 108800 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) = bV_87 + 106496.
proof. by move=> h; have h0 := W64.to_uint_cmp a__vfy_A; rewrite lea80 /Mldsa87Api_UAGL.a__vfy_tr at_of // /bV_87 /#. qed.

(* tr = H(pk, 64) in _vfy_tr; the 75 bytes h of _dsa_ph do not change         *)
phoare vtr_fr (_o _i _sp : W64.t) (sig z F : int) (k : MLDSA87.BytesPK.t) (h : W8.t list) (m0 : global_mem_t) :
  [ USponge.f_shake256 :
    v_out = _o /\ v_outlen = W64.of_int 64 /\ v_in = _i /\ v_inlen = W64.of_int 2592 /\ UGhost.safe /\ UStack.v_sp = _sp /\
    avgeo sig (to_uint _i) z F /\ to_uint _sp = z - (F - 1456) /\ to_uint _o = bV_87 + 106496 /\ keepV m0 Glob.mem z F /\
    bytes m0 (to_uint _i) 2592 = MLDSA87.BytesPK.to_list k /\ bytes Glob.mem G_ph 75 = h
    ==>
    bytes Glob.mem (bV_87 + 106496) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_tr k) /\ keepV m0 Glob.mem z F /\
    bytes Glob.mem G_ph 75 = h /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (shake256_ph _o _i _sp 64 2592 m1).
auto => &hr [#] 5!-> hs -> hg hz ho hk h1 hh /=; rewrite hs /=.
have [#] *:= avgeoP _ _ _ _ hg.
have [i1 _] := inpV_pk _ _ _ _ hg; have e1 := keepV_bytes m0 Glob.mem{hr} z F _ _ i1 hk.
split; first by rewrite ho hz; smt().
move=> _ mem safe sp' [#] h2 hf -> -> /=.
move: h2; rewrite -!/(bytes _ _ _) => h2.
split; first by rewrite -ho h2 e1 h1 /MLDSA87.H_tr MLDSA87.Bytes64.of_listK // size_SHAKE256.
split.
+ move: hk; rewrite /keepV => hk x hx; have := hx; rewrite outsV => hy.
  by rewrite hf 1:ho 1:/# 1:hz 1:/# hk.
rewrite -hh; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hf ?ho ?hz //; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiVfyMem87_UAGL_Proof.ec ◇
║  kapsam ─ 8625 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  eb6efd2fc9ddd37d5ca16e8b3a4b467f2c31ba5f60c9c91316a2dd7fff7eb303bd4a962d2c672168137cd77c9f0b262fef277db4a778496eb7ac4b42f3cdd500
║
║  62ffa3788952edfa07a33c974f684ea6fbf1a5e1e3307e23adea9c165e1c1287c1c186e2525cfbcfaf9aceabf21362ad443295c437d4cc9a7ed29714137a7de0
║  5117cc5d58b36eadaa16404033c161a24bb432b626fc64e8d837cfc847b6b1fb4ea6fcc579a67608a7a6e9a0c335cb2862d9148f82ff1bc3c06b0af29b52235c
║  bc6a16f53bafddb4522cd2362d52974610d0cfcaf442a500063ab6868a382d02ac91ead3c0eed47ced85490e87630ec6ccab5e793da08ede9ade42b60b4aa481
║  fae776e2481122bcb93310d2982c1c0731371451a8a7342525c852dc7610f67da9ad9ee91b6d1a009db9931da638faa14caee71014831376bae126d067e9a84c
║  37060350f71272b1db947385ce3615a773c4a21bfb52a944c78343a2e0237b29abcee87ce0cdcb4bd9c3bb82e3e42ba95c01b135487443540685d5f8dc5aae2f
║  7dc77b5e29db20871ab4b697489621ff940df67bb277f04c9accac226ef0b669798f700169a7a9c8d270aca747d9593ddec807fc12147d3b717dbc8f25c83b6f
║  0ff8b024964a4f72e79a1f805ff04c91f88ccc342bd1e96e1353441839e98befc38e32417ccc5b3a0213051da3bb26749b3fee9597815eba315b92f8470b7e48
║  993ea0ff3aa9c6c29b1c9f547d833bb572fdd627e8aefac2e677d18b4c4e36538132f9fb15a2f42a13d75a771aed7bb61ff27f0f3f3edc1cca6a5dcd2c196966
║  b9f15ba4734cd528ee12535d619270e91152a69ecb2f9de6541dbf540145ab9d2cf5e1851a72e8988b273d2c462f29c4ec8c4568ce9a5b244088fcc570c2ce56
║  af22b238bbe6e17441d9256f83276ce3412f472fd79659c3af4ebe48f891ca805bab0484e35cd67493a89c8300b6f85bc0220b5727b198f0b475db3d9a0dea7c
║  9d3f8960bb22c73b502082f5755dba2cf9e85da50ab69207383311019e75c89f663deae23d7c7b8a3899bd985ec76b24a7009b3539c81d3ec2f22a88ea678cd9
║  0d0bcc41bf7d64f1a56036a0ef3efaf9934cab172ae8a769d56c502b8111f61d6e600149296179ce005dcb6424d6ac1034854ae4a35a9c4e324fa63d85eb0074
║  a6ff31fb200221f0bd8b12b5da0e47a492d8ce8ca9170e2f2445803cf2295edea0a788e47c1e489c86b855efdbd2f5229043384006bd19f1d573e376f1ae82b7
║  9648f753268a02db53ccb4ddb3ecf19715f0cfe03df8f37955a5eba134d3e58ab4a7713a6becb13542854f86efc902c1c513db215f1224c1c928b6f0c14b12d5
║  1a4ff0d7e9396bac5bd090d648f8249a7b78bd902852ffbe2f216ac99eaa7416d66fcceba629ad8a0d54b1e1da5909b8514e5341b915a386d6361a9ed1c4226c
║  12a7233fa491912ffa21ad416b72702d4a021b82d7886484cf320a2e0e039b05ce059e18717ff2e296eeca60ecbb9beed40147eb18280e2f8a51de3873282688
║  6dd13a808358c2e926062ca185cd58e5c26c50017b4453ca19f17df1918e1394795458eaa2625b069f9249adab716b4acbb73816be8c541c391c0e51673c7c77
║  f10c66804716f0656e99d17bb7f7eb353f006814b872b293ef33c7a866e4716edd96b83036ee7cd690098ab1701df8f596b5d521e6c580f4a86b30ea093ba66d
║  7d4f9c625b80414b2f9989d22a069cac6621bb4bb85246ce8eb65752a30935fb243ecc67b184defc28ca8dd107fa47e679baf1bbd6e470bf109ee261d3481b20
║  4d5f34fcff7439c12a49639c6b22fd7f5a247f46d74d8ace6b508a6c1b9576919522950f0ac2074a0ac410da883c0d3fb3a1762bf89ee62bfbe119bfdc9a9846
║  1fd3572abbbca14ed01c9faf06b4f9850d1cd6db731dd4bf5cb49e939a317cf764c7887ef2ba950482fa566c202cdd4afd9aebb8b7fbc34318cebf87db4cdfd4
║  314caa752caa5fcd851db5b997f3d60bd80a4f09402de093659ffba18830cbe6b17b32948532cedd5a3cf4add694002516ad6a9f9cc400955711c7de8ecf2620
║  2c245446579c6ecf9727aaa19ef559fb3015ce6f458ab2660bf544a4b0136190012f098b07173fc23e7acb1fdb1a52c7670a28f3da683671e2692ef54113f05c
║  3aaf25f40234a9ea92cb74612d9a65300b374dc1dc72c301569b6b84c5118e1e9ae621757699f3e08b5784fad3611630a5729eb97ca3d00a62936c8fe899d993
║  450aa9dcc0ac7fe1ad59087ac919845cf0178e61ed2f55f73845ee5e79d3861c9748b2913707e3bc3642446d0203702486c68cd0ee226267d5ff1fed7c4be733
║  3031b8ed9a8f37ed916bf51dfa57e56ffd147f42905862705bec67f1d2d1a1a46ef7c120d7f7581f3fb1f194dcbb42ce83446ed899d599c339f22cb1d6a97d11
║  eea5770bd34776cd1bb37948695508daebebcd6f5ab37ed97432236fc0c038f9db3cd4729f0f435f656282ff24cbf5e2961fb52e9155dd25f70f8a349230353d
║  09c0786d857e904918d266f40d6e0b410121577735a1757abc71ab46a265eebe68490b7d5668db18a37c5390a7fda9fcf412053e4b3834d768c75e273ade6552
║  acef583a2d5fe817c4aaa66e3bcfcf7dba64ee6fcced15b2a2288dec82921ebaf103c0c7c8beef9d72d54025413ec21e341ce2b4235484f5516d28589484af99
║  0054d5015b0c6d0f586317c24b9b320415b51c93454fb3260f49564a83239f8332803b230e18687c26d8aa86f51dc08379fb443f4a5a0b7d8014586bc1aefe63
║  6638bef5706791fbc7bcfb64023439cfaec016152f9cff9c3ec238cb13e2b77ff54dc85853046f38659d5f3932356c4f946854964c8f86757cbba1f3d5466b28
║  88483b7f92ff36020bba62f9c5d2f16ff8de92f23590736b56ee94570ab8e51d3e0ab31ddf5b8ff3fe8906e880d2c159a024c761e2a5cae160ff935c37f38ff0
║  3167e4210bf800ce108a44ac3f3b89c6deb453097b4e231730a006df27e1255cdb809751acfd6d4de151b9470b3c3a76575bf375809c345d1b48b5ba62b20368
║  aa21976dd74f5b387ccd5b19d975165d675f4275cf818fbb90b21934fb56060a40a470752b9c3f63b8c2452d13f113d27d222464bb347aaf2697517ff880530c
║  43a52571fe8f2e5df515b1055df001c01657f36258c445aab5e19cfdeb1e172b21b13dfde5d3293851e63a539961a0a3e7b1f5d7ed521e50b917f95edad43d49
║  22a07b1e353a762673c377dbde30f96782182a70b84929561a6be17ba0969794f9a56cb4643af41e0053a8e0e5e688e9e8d86d670c463c445e73a970a97114e0
║  d71dd0a1d02320a4ed6af3fd0373cf96d3e9cc0a8e6676e1b52009901e372e96b2332aeebd6d213a80e56536868ba42c136cfff8c5577af07b14ec85eabe57c4
║  44a322c29eaccbbdda5ab746a302921a39f5290b2aabc17ba82ae0c19bec34f52e458dabb8fae2d31af1ddc62b7f82c0c8d327dd7c982160b3f12fccce935b6d
║  f0a011a4071daeed69ef7aa2363cadd67851ec91c8387d34f6f24a724d20220126df831505e823f77b785725600285d3e5b8354a1f7d6aaf23c1a8c09a8c14cf
║  7539c2adc4071d0fbf35a86bf862454092bf27233abc7b427fd278189e4d5053bab5dc45270d81319ca2722117d8b7ea1b666fff46cad966ea40a9534cf18ff8
║  dd99de6a317acd95c3c1c09ee039baccb1b4a12e84b18cda58441f3b7e9dc54b6361e737057e553897b55cc367a0d875f49f7abecfe93cc53245434733da4235
║  778169a743136a6d5526c8613c66b55a297574a39aad7837e1dcf2d84bb2d51d01627c7f7580228c2406dc6ce47e2f24218fd8f3ccf93b43c8341438c275d31c
║  b8092bf75b8de8636252b3f8f0d38b3ce729bd6ac3f7cb7d786c97c3ca1a64f2f9dae1e30a28758a33959c2b1b2d81cea3bd091d86507a4d1b87c3e7f5776338
║  9cee984cff0a71f87be391e72e897c05fe9c642fd44f54aed79fe69aa1fd63f47c48450af58f53de7317a747c72f794c70d41c190a17e24af28c473d3228664b
║  558f706c83f4f1208a5255c10eb37be0ca4e6a0c7cffcc6c5b271df66df2b2dda2a81685bcc39cf8e25784fbefcafe6e277ec9efd5f4c93a3fa84b7ea27b393e
║  5a251b0918fc4804d7c8c5e7d20fc39fb7f968d9fe6d7533bb2f4d5e7eb4aaafed533a80d05a8afa65f3ca0b37962da5c26ded051d21fd48996675ddddd49c27
║  0e50eb05b3fd0522a2f567ef3aff1a42686cb7236f886242301cf7d0686922fbe6c92a1b8644208fd8c1a60ab2ff1daf76e6405e949e69d60b42f3300757bf81
║  04ddbcd02069e3031015fde44e7cdb8c1b9feacbd5064f7a2b58da4654961aaf840cad09e50c2a1802621cef3a5bf696ecf24b0fdf6b5846b853dc12bece371d
║  348619dbf8f83d4afac7c943001d7eadfdd125ec22a20ac669180f38e55b88d309a7048bb4c58866f8c8de2fed0def0b3e8cd9461780f22fe7f49ed5e14221e1
║  390148ce65f10f1a1c5184564601fa03c07782ac4e2ea6d1a26458a3002de9d2f6c7c74ebe43c292db6c580643cb55fce4e3a451f88c76a1b80481585b18995b
║  ae38d521851ea63112f8d983a6ffe27c6204c441b0fafd7bafb36bf47536fa921ec13343a674dee3a0955a0f4ace7a1e33df65bf95befc6eb0e97d0e53888ef6
║  87c5ece8d8d3f90a769f050f3211e4b729c733fc1dfc48ff883f8e2be0eff4efa2594ab8b1f3347160ba27f873018a65aa58330ebd341dd02f9118304166e3d2
║  461eb2a2afddd4713b261247c70010974e58c1f28065018211845b077b1f9e05cfe7f3758d36c878102912473e5f52fb0fd3ce42615a4b55f07ad6fcb6e15dad
║  04956b3ece6b872502c4019047b1d4623208f80881a102768682aa5fd1ac3b946119312458719c3f01c4ae65d2baa565e56a93647be649f7058c9af92c1acb9a
║  ffdb49b271c8d862dddecb7a7411c3ceeaff63a475a6b45e594b26d0eb5c102dd9006ebfec5cdbda803e8ee648f9ed62d14236c2703d8af2ea6fbff69e0310b0
║  20b58bc330c55fd6bc07e135e9997724550014e9560c954f1dd6e149223ec2426674d32a997e0b28267b543f1d1e9c760387f0c25ded251b88acbc5511f604b8
║  d6a67c6bc4e56f46260025bc6dec6a5020b1d8e401b5f31a711e49fc35015f7050f4241ca6a932df0a552be45841707c765555cbc753073c6a8b9854dea483f1
║  4d633cd3f17e68186fbcc4b603da1845c1a92ce7301bcd5b5b262ca186a052454598ad1a9c421a3253db777b8a9371fb44155f4dbb3718a8649ad8936a0b4dc8
║  3bdb225eb1f69f29d5f31059af698aa13a050334add29604b42e0dd6efbaa1605a3e3125650c57f0e2319a180f5d7a1f91af8e706970068c5fde7233a79fdae2
║  48eefdc7dc6d5e0d2eebb261334271a2a13d54bf205b7d21bf8df6affe2ee2f5b9abb925e32f4ea4783570ed644ad7caa5c6a25f28282e642fe0c8d1277f8ecb
║  1f28aa9764785a390ad91554ee5bd8e8a176df5e1f679671cdde819a655d31810ab2fed2d7107c53af1e9bd59ff0c4be52e4449cb773cee5d8e469a8b9ba86ad
║  2426b152231f4bae4e8f8b5498760dc93c655437f50cfe820ddfcedbd61e6bb57b8108f7f7846a45147748be11d71e8e5217e41d09cd0654d97d7f66d0e4639a
║  56ecd5b59e32cfeba5c97d1ad56c212b99bc2bd2f109f6def81831c6f958a2cdc1779ce719a6382745afad4cd2f88cfe979b592e4852300dddb18492b91e21d3
║  922f759c3e5efbd8fe6f7c11b69078ee6d796f518253c4f6432871a92bb01ef47ec8125d8b5b70f4458c0101b15fcc6dad693e4bc9622a22e41ccfc88d2145a8
║  0ec9845be28278ea5b0018f2c244e164cbd581f359315ced5fd8dd21eacb77385fef58747f5b52c43b1e520aefe48d6b7f46e1bb2f0dc9509f2fe7c6b7120624
║  aa25deec8d5473db568f4c8b73858c7f474c87ce4bc8431d7de54b9cad5737025957b344b7a1b270cbd1267c8be634514194d2659729e4d2ee168d1dd143533a
║  4544b8321ad4fae2479b3920ba36bcb2ffb367a95c8e6ad4661f2bbabe4ba52e3f4f934cf3a5bfbee84b00138a95602481efdce2d3c11be4cc0a6bcfb0d363dc
║  21373daf342ec3d788357c98ac24cc267e53384a3f3620d4f2b55160d57f5e5b77e3809810fb937ab6967714dde6844d525d7df0ad7872c320d46f14bff8bd52
║  4a16c6b546403a87bbdf68a3ee7419a8032c2bcb42a6ce6aa47a366cd4b2d55e9c2d5ae7a2149f2b0c0ccf531e5992082d78d26063b732f82ae4bed9793ee58c
║  a69061aa3bae869493d1044a3c25b89148f08d14defe8fd217ba17d5ec7d712db1edb4fa18d07093bccf304fc99fde13e46d96f83b23db095d9d8c1b3b7e3f73
║  1f9410a561a06619c306c2076b411e47102c08cf36d320d016ebf7e5e625131024fcd17a0445727f87e78bbd378ee93bcbffb0c453098669c8310c6d346f245b
║  3f525aa5f7080d1e7c828bf6397d95c0d3ec2637526981889899a925284352767b89b1b2c1ced8e9ec2e309eafb0b3e4ef3b3d54597f89be070a1e42566f88e4
║  0000000000000000000000050c121b29313840
╚═══ 1 ═══╝
*)
