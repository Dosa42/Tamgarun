(*
UAGL ─ MldsaApiMem87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported signing functions of ML-DSA-87: memory *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof.

(* sig, sk and rnd for a function whose stack range is F bytes: 1456 bytes of
   it are those of _mldsa87_sign_core                                        *)
op [opaque] asgeo (sig sk rn z F : int) = z < 18446744073709551616 /\ 1456 <= F <= z /\ sggeo_87 sig sk rn (z - (F - 1456)) /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F sk 4896 /\ disjN (z - F) F rn 32.

(* a byte string of n bytes that the function reads                          *)
op [opaque] inp (p n z F : int) = 0 <= n < 4294967296 /\ 0 <= p /\ p + n <= 18446744073709551616 /\
  disjN bA_87 163888 p n /\ disjN (z - F) F p n.

lemma asgeoP sig sk rn z F : asgeo sig sk rn z F =>
  z < 18446744073709551616 /\ 1456 <= F <= z /\ 0 <= bA_87 /\ bA_87 + 163888 <= 18446744073709551616 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= sk /\ sk + 4896 <= 18446744073709551616 /\
  0 <= rn /\ rn + 32 <= 18446744073709551616 /\
  disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 sk 4896 /\ disjN bA_87 163888 rn 32 /\ disjN (z - F) F bA_87 163888 /\
  disjN (z - F) F sig 4627 /\ disjN (z - F) F sk 4896 /\ disjN (z - F) F rn 32.
proof. by rewrite /asgeo /sggeo_87 /sgeo_87 => |> /#. qed.

(* what holds before the call of the signing core                            *)
lemma core_in m0 m1 sig sk rn z F k r : asgeo sig sk rn z F => frL m0 m1 [(bA_87, 163888); (z - F, F)] =>
  bytes m0 sk 4896 = MLDSA87.BytesSK.to_list k => bytes m0 rn 32 = MLDSA87.Bytes32.to_list r =>
  bytes m1 sk 4896 = MLDSA87.BytesSK.to_list k /\ bytes m1 rn 32 = MLDSA87.Bytes32.to_list r.
proof.
move=> hg fr h1 h2; have [#] *:= asgeoP _ _ _ _ _ hg.
by split; [rewrite -h1 | rewrite -h2]; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 fr //; smt().
qed.

(* and after it                                                              *)
lemma core_out m0 m1 m2 sig z F : 1456 <= F => frL m0 m1 [(bA_87, 163888); (z - F, F)] =>
  frL m1 m2 [(bA_87, 163136); (bA_87 + 163840, 48); (sig, 4627); (z - (F - 1456) - 1456, 1456)] =>
  frL m0 m2 [(bA_87, 163888); (sig, 4627); (z - F, F)].
proof. by move=> hF h1 h2 x; rewrite /outs /= => [# ] *; rewrite h2 1:/# h1 /#. qed.

lemma ldrsw0 : u_ldrsw W64.zero = W64.zero.
proof. by rewrite ldrsw_small. qed.

op [opaque] keepA (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (z - F, F)].

lemma keepA_refl m z F : keepA m m z F.
proof. by rewrite /keepA. qed.

lemma keepA_bytes m0 m z F p n : inp p n z F => keepA m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inp /keepA => -[#] h1 h2 h3 h4 h5 h6 h7; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h7 // /outs /= /#.
qed.

phoare core_fr (_sig _sk _rn _sp : W64.t) (z F : int) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Sign.f__mldsa87_sign_core :
    v_sig = _sig /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) z F /\ to_uint _sp = z - (F - 1456) /\ keepA m0 Glob.mem z F /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes Glob.mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\ gres_87 k u r 9362 = Some s
    ==>
    res = W64.zero /\ bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    (forall x, wreg bA_87 x => Glob.mem.[x] = W8.zero) /\
    frL m0 Glob.mem [(bA_87, 163888); (to_uint _sig, 4627); (z - F, F)] /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mldsa87_sign_core _sig _sk _rn _sp k u r s m1).
auto => &hr [#] -> -> -> -> -> hs hg hz hk h1 h2 h3 h4 /=; rewrite hs h3 h4 /=.
have hF : 1456 <= F by have := asgeoP _ _ _ _ _ hg.
have [e1 e2] := core_in m0 Glob.mem{hr} _ _ _ z F k r hg _ h1 h2; first by move: hk; rewrite /keepA.
rewrite e1 e2 /=; split; first by rewrite hz; move: hg; rewrite /asgeo.
move=> _ rr mem safe sp' [#] -> h5 h6 hf -> -> /=; rewrite h5 /=; split; first by apply h6.
by apply (core_out m0 Glob.mem{hr} mem (to_uint _sig) z F hF); [move: hk; rewrite /keepA | move: hf; rewrite hz].
qed.

lemma outsA z F y : outs [(bA_87, 163888); (z - F, F)] y <=> !(bA_87 <= y < bA_87 + 163888) /\ !(z - F <= y < z).
proof.
by rewrite /outs /=; have -> : z - F + F = z by ring.
qed.

lemma keepA_fr2 m0 m m' z F : keepA m0 m z F => fr2 m m' (bA_87 + 160768) 64 G_mu 352 => keepA m0 m' z F.
proof. rewrite /keepA /fr2 => h1 h2 y hy; have := hy; rewrite outsA => hz.
by rewrite h2 1,2:/# h1. qed.

(* mu for texts given by their bytes in the memory before the call           *)
phoare mu_fr (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (lh lc ld : W8.t list) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ to_uint _o = bA_87 + 160768 /\
    keepA m0 Glob.mem z F /\ bytes Glob.mem (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr /\
    bytes Glob.mem (to_uint _h) nh = lh /\ bytes Glob.mem (to_uint _c) nc = lc /\ bytes Glob.mem (to_uint _d) nd = ld
    ==>
    bytes Glob.mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr (lh ++ lc ++ ld)) /\
    keepA m0 Glob.mem z F /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mu_ph _o _t _h _c _d nh nc nd tr m1).
auto => &hr [#] 8!-> -> hs hG h1 h2 h3 h4 ho hk h5 h6 h7 h8 /=; rewrite hs h1 h2 h3 h4 h5 hG /=.
split; first by rewrite ho /mu_in; smt().
move=> _ mem safe [#] h9 hf -> /=; rewrite -ho h9 h6 h7 h8 /=.
by apply (keepA_fr2 m0 Glob.mem{hr}) => //; rewrite -ho.
qed.

(* the two bytes of _dsa_hdr                                                 *)
abbrev G_hd = bA_87 + 163704.

lemma at_hdr i : bA_87 + 163888 <= 18446744073709551616 => 0 <= i < 8 => u_addr8 a__dsa_hdr (W64.of_int i) = G_hd + i.
proof.
move=> h hi; have h0 := W64.to_uint_cmp a__sign_A; have e : to_uint a__dsa_hdr = G_hd by rewrite /a__dsa_hdr at_of // /bA_87 /#.
by rewrite addr8 e of_uintK pmod_small /bA_87 /#.
qed.

lemma at_hdr0 : bA_87 + 163888 <= 18446744073709551616 => to_uint (u_lea8 a__dsa_hdr (W64.of_int 0)) = G_hd.
proof. by move=> h; have := at_hdr 0 h _. qed.

lemma at_smu : bA_87 + 163888 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) = bA_87 + 160768.
proof. by move=> h; have h0 := W64.to_uint_cmp a__sign_A; rewrite lea80 /Mldsa87Api_UAGL.a__sign_mu at_of // /bA_87 /#. qed.

lemma at_skt (p : W64.t) : to_uint p + 4896 <= 18446744073709551616 => to_uint (u_lea8 p (W64.of_int 64)) = to_uint p + 64.
proof. by move=> h; rewrite /u_lea8 at_of //; smt(W64.to_uint_cmp). qed.

lemma hdr_st m0 m z F (a b : W8.t) : bA_87 + 163888 <= 18446744073709551616 => keepA m0 m z F =>
  keepA m0 (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) z F /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) G_hd 2 = [a; b].
proof.
move=> h hk; have e0 := at_hdr 0 h _; first by done.
have e1 := at_hdr 1 h _; first by done.
rewrite e0 e1 /=; split.
+ move: hk; rewrite /keepA => hk y hy; have := hy; rewrite outsA => hz.
  by rewrite /storeW8 !get_setE ifF 1:/# ifF 1:/# hk.
by rewrite /bytes mkseq2 /= /bat /loadW8 /storeW8 !get_setE /= ifF 1:/#.
qed.

lemma inp_mu p n z F : inp p n z F => mu_in p n /\ mu_in p 0.
proof. by rewrite /inp /mu_in => -[#] h1 h2 h3 h4 h5 h6; smt(). qed.

lemma inp0 p n z F : inp p n z F => 0 <= n < 4294967296.
proof. by rewrite /inp. qed.

(* the memory before the call of mu: tr in the secret key and the header     *)
lemma mu_sk m0 m (_sk : W64.t) sig rn z F k : asgeo sig (to_uint _sk) rn z F => keepA m0 m z F =>
  bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k =>
  bA_87 + 163888 <= 18446744073709551616 /\ mu_in (to_uint (u_lea8 _sk (W64.of_int 64))) 64 /\
  bytes m (to_uint (u_lea8 _sk (W64.of_int 64))) 64 = MLDSA87.Bytes64.to_list (skD_87 k).`3 /\
  to_uint (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) = bA_87 + 160768.
proof.
move=> hg hk h; have [#] g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 := asgeoP _ _ _ _ _ hg.
rewrite at_skt // at_smu //=; split => //; split; first by rewrite /mu_in; smt().
rewrite -(tr_87 _ _ _ h); apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8; move: hk; rewrite /keepA => -> //.
by rewrite outsA; smt().
qed.

lemma mu_hdr m0 m z F (a b : W8.t) : bA_87 + 163888 <= 18446744073709551616 => keepA m0 m z F =>
  mu_in (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 /\
  keepA m0 (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) z F /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b)
    (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 = [a; b].
proof. by move=> h hk; have [h1 h2] := hdr_st m0 m z F a b h hk; rewrite at_hdr0 // h1 h2 /= /mu_in /#. qed.

(* the stack pointer in a function with a frame of f bytes                   *)
lemma sp_sub (s : W64.t) f : 0 <= f <= to_uint s =>
  to_uint (u_sub s (W64.of_int f)) = to_uint s - f /\ u_add (u_sub s (W64.of_int f)) (W64.of_int f) = s.
proof.
move=> h; have /= h0 := W64.to_uint_cmp s; split; last by rewrite /u_add /u_sub; ring.
have e : to_uint (W64.of_int f) = f by rewrite of_uintK /= pmod_small /#.
by rewrite /u_sub to_uintB ?uleE e /#.
qed.

lemma and32 (x : W64.t) : u_and x (W64.of_int 4294967295) = W64.of_int (to_uint x %% 4294967296).
proof. by rewrite /u_and (_ : 4294967295 = 2 ^ 32 - 1) // W64.and_mod. qed.

lemma bytes0 m p : bytes m p 0 = [].
proof. by rewrite /bytes mkseq0. qed.

lemma t8c n : 0 <= n < 256 => u_trunc8 (W64.of_int n) = W8.of_int n.
proof. by move=> h; rewrite /u_trunc8 of_uintK pmod_small /#. qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiMem87_UAGL_Proof.ec ◇
║  kapsam ─ 11025 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4654e870fb4dfaf9b47f55e08aa49558102db5be89251260bbe501887f9a17325ea66a07ab6adebe00c401fabf584990ede00ed812cc3b314cd8c3e41ebf9500
║
║  cf4efb402dba24e8df8af45a8deab7b54363c3445e484ba598e650b1b1076893e23233ad8243f3f15ee7392a1ea48755a70d842178ae9f2fb4c18a8ca4c4006a
║  02706029d9004796a64c0a7ac00c1630224d4a0f96dc8eff00adb4717496508eb102de78bcb70f110c25d00eea75258820cbf29b24dc07ab4fc6ead9d243e7be
║  eaeb69b4f742422b434a8f4b1ed7dbbda4b8729031850181b460cf0456240c0ff358db0ae34657e32f33cf9c2990f3431d4cfe4aaadebf639a5328ac3e2dfd9a
║  5f17a64e680c115e2f05661137fc6082012103d637d34a3136b0672f9bbf0a394dfbbacaea35863b2738b6104c3d8a85d890091ea6e5a34accca6319d326e71b
║  044627f4053c65a23a081d04b3af1fe4b5c42fae2f4ea6a010a21043d6edc9bb9d2d43c9a60618614b617582e7cb68ab406fb08b504efe09aadb54ee4df42261
║  e3bab237d85136e8b881cda167f8236fa25ade24e62927378edcc8be97e6a84a30127daf94a8c4a87d7fc3d5989449ca597fca8e09711ba0e94cdfb607d05095
║  93c80087226732a2454d667e750884c123c6792b69b10201491d0f09229728f1512abb1e032c9c90ca58b28c6fb53cca0a7441ae7b6296222390166acc82de4a
║  e6ea83e72475ec2478f51a972f18a3fa39e9949c57d4ed1a886e6c06d2919a1ec5b34975293220e4a1945887af4da9ccf26af068aecbce802beff1a8998c6302
║  e2caf3b53324bc0974d19eb2b6f34fe276d8938c667ee8c9498c8b0bcfde53318f31ce8ac372079e70fbace30278a8ca98d2a7c01dc8525a2aa46ef6ff15b158
║  1455048b4e7c872cf9d486eff59ed7592334e52272ad1008c8ff6195a9e70bafdc71dbc8f43f7514c8af1ddd9a77870b76456986c04116a2a75e8d12f717eb62
║  fa2976fc8ead4f0b540037f0fa4e906de5819b36c5343a748580c3f71dc524ec06dfe377ec2d6875054b2661a17dffe095f91b6450444e8db75e24a7b880cba5
║  a9e5c583c9af6a3deb7dc43fc9967f6259ad5043c09d311f2da5366a023600c101d71676ca6a65bb30edbe6b074e08b935b5528ec50be4130d0ae5ae02118cd4
║  ba6b906e3a7f7fe07496c76baca98fb7813d8616ec15df7d796d798f45e27ed20a6d14650d0f033dcaf8d2a32acb3944ec94120281743096e112da820adf44c1
║  9e13cc0fc1fc628103919522f0ff18c71e6b6551fe2014c1c9a448854a99befc4156179bc094a26be8e3597627ffc7848d0684e5cefcecd9df2d4d8cde4b8017
║  6c8744c1c83403642d379cfc74d3ecee905f4e3ee0ce57b1e1a5e06c33e430bc7a3427819b89c8581f7b30781043ecbef01a13c43b29a48ae50dc2f045a20d0b
║  9e00a24fcff4d7552fce415d1e4e6c242a086f14a3a2a3a49a58f65cc35d185e85da5d58a466873108054dfc71d5e12672515c7dc0efe99862075072813d9e6c
║  758e3a552e8e8e77007c1752094829742d850b23c595f9c61d10808ba2e62be747e77d08f705637f0dd423299833221d6e86a389cd64cdadef8f54b37d2cf73e
║  1175837cc2817b0cd460cf75d1b15d01f8f76d88435568290341f925e675e2c1496b8389db99ff71a1ba73a5838ceacf958ec3fee084497e64440b194d2ed677
║  e438b01ec8637443f2228dea04b487247ff8560c24aad572878292900342657fcf95ed3d34cb593f0fb0dd53f183358e49abe0312c8d549ae69046c44b57ac36
║  f6a5d426532f69e314551f2164f8857dfef9627e86d97a18161b2da847bd23bec6c31de49cdfdf7349b1309852bd2a3f5cb6c01677d802bf3f3cb2cf071c2c38
║  dd1eb48c97285131ea3c292ecd7e8dc25297c1ecb08ad4e94fea0487b90192f6b6a7b29c41d8769239294d8705e24455726f636f6816a56e37096ec8c09ab9e6
║  84e53bb329b88664d1ca4ac532d8be7fb4b6a6575c2687e47ec1fbd7a42b1167001ed88224da45b29515b77cb20041e698321c8d46ba1b25230346b064298753
║  d8112453637f6f1dadf05c2a9e5ec52dd5627dfa23394e76b70050100eec79f36c726206171b59428e51fd0f97a1cfa95880e47ea27dd04691d983a802d2f590
║  9bd2467630ccec47a40aa4e596dded543f105cbfd3c3fde241b33d858716e54428757989536f162818f60daae6bd4c8bcf30ed3098d942a2363d272618d4dd6d
║  0ddd5ddce599c25b5975c2dcf209d5478c8496724182241cf3e8a5b24e40c61f35f27bc42f50b2a362718d6fdfc5ed9c0a57341a1d6b59f4e318d3bcad9aa3dd
║  ee8161ea267dcd3b4b36065db484df1b731f1080d09fecfceed464d37d4965493df785a1cb9a7515986509941fb7dfe41036e2e74f638001652a73257b6dbcf1
║  714ffca0e4a50866ad37241d1675c3e62f3709f639518b6c939287374019ea085aca7cf2f7e6b218fd602b096f2669b9721fa8f9beb149692c23f19cbb00a098
║  4a907414c8e86d3c0c605addeda453c452c973232b5e11253e9eb1ee49db4e337b28d069af321c5622c69245744fedcede83532b0fa1d03792f5f6821fde56a8
║  621ee495f7f79122596e564e1865461bbafd2410db75572a6f610a2bd8627a3a41fc395f779c7dcfe3d1d28595a91c44ac7b0d4309e07936881b9033d91e32b8
║  be30286b4036ef6dfe50fbbf98d599cdfd6715379ddb673c36e87ae22c82c82aa2aaa4d3a458e9607a5946adea0eabd31271ac1ad02b79c49dd4dbfa0fef556c
║  1b28a651c65aa4cd281df87e1f6f690eb1a70739dddc43bf33cc3c6affffcbb51a3f40b5bec165fb43daf744d827b76cb59c6e4147096cced83f4eaa25b89384
║  76a169b627ea2216f5e4e4db19ce40f8a8286fc5c5ca30d7db83e52dfcabcce145cb033a933c6f81712301790fdcaa7b275ae2b07c8dfce4b0fd2901b0ae7b4e
║  835c74c46a0ba5d2f0bfea724991a02ca0a7233c4423041e38387298d9f6fb160734fdafc44539ef9260feedbba3b5b91c9c8c753ae2a32ec4ed4d1b06d33044
║  0f5ead8bec4a692c54ff19e1bba9912ff63487dc24f80ecad9e40add5d22c5610e3ffb1df68c30001b8a71dc91b705d1605cde9c374084145f27995bc1abb16c
║  9735f640fa913a5625341d7bc9fddd001910986f8b3b89e27515c4f4758dda3e84960db83558700514627fbd7bd98dc4189f9ad11f46b60c44c1e9e944802718
║  ba6228b93c3cdfa2dd929e60f4ee8ed3e335231776e93627963030a92583ddbca3df33bf289ae911654fceee83ea9f8149103d406ef075ef4438c95fb83faba9
║  4dc704bd385448800cba6f53d0e19921e9e2373c9b02ac7279aef969b509529de2b0a6c1fbc07d336586bf726d4b915c8c464d245955ac4098162e1321fbd344
║  3313a13d919fb853a8e64a1418da60ad979e85398ea1c8b07b5a638a651bd2f0b3af2caa02a52afb4cd51c2eb5cdbd457a0c9311ef9aac80811c013c447b4be8
║  abb89cc0f760b38f3c54651edb50ef7e9730a3182fed539cb5b1650fda5fc6c592465c370dd0e39e2cb5beeecb6a71525f1f4fa8b8186a41b005d1a42ef1ff1a
║  136a63b5bf5858e794d1f5e0de042277ba783ca46ccef03b39108349eff378f4c92b6b64d9a5c447aa8606b089fe0f39f02d2c824471a7943a70a02fa434f4bc
║  136dd13ec66b8a60503dc6e23d6855655fddcd516336dbe41f1d5f084d161bef9723055da93a1f6e8a0e27a19758d43d529c8c60ce1132adc3a2dc38586edd2d
║  220fd9f20154a9c76079fcb62599ffb388ca3ee069542ed981e1024acc9c33d6754a3b87366c03b1feabd673562625c87fb806ddb0f308ccb050854387153e30
║  ab3a2574748fac55f15a0d80b780cb8939f0647ccfc3c7c27362e0e46d034f403f96725d0233b71b3dca7c44ad5c09e17f95ba4e2d863b2e3bf5196a884bbb4a
║  9a545d0df5d1a6a430dbaaa832e14920e25a316937a497d563f53bc784c261c997681f362f39f5d1882104dc145d72bfa0b3ca117715b4fee73ec2d474459c0b
║  6dbacb96f0c2e6facb85fa6f8303b26bc84be3e7a1f3667926f675ef0b7b699053c444a68fb0294b10c2a9537730c3e9ababa34ef0c7fc5fbc346c6668a70447
║  4757c42e59b466e99a19a093517b3719b84c215d0c92e673c0c4f55787c1038bd28c6970faa38d093fe0c894cbded7a329158b7d620c401a7ca1efff32c826b6
║  a7107dd831c03744eea77a03b33f3f563adb452f0103ac647e39c2a3b52ddce11658a55cf61e4a1f389a8350094aad5baeb3604dc041e96fc8dc3cefa29089c3
║  3d2aab0485d77e75f751402237c43fe637c75f466d7146cd3f620f65bfc1c25bf65cc73effc969833584ab3cb81850daf61fb584cb7919530c70cda2a1be0f87
║  e499f73ce654147a2993ba6b63132f90891e68c07d3294b09917596fdffe69f702d19faa66b1edadc381e1dd2e5efb86229865722aeaa4cbf8fe5357248e66e0
║  6c1f9ef79d72f895baeb8b8cab916ecc04fd6cce6a1334ed9cea190c47a42254f85bde6edffed9606d799e3c0315b3273c6c0dd857e62b09d601ee01d7a22f5b
║  111f9db7326976015f5b17b0737c44defc154b9347312134393a306533fe6781d8ccb55098a66d28ecd6562cd782b5bc00feea425ec1b0022fa2f6929b26cd0c
║  8a95ff86589a6c105ba9eba1a092f9d68792a41fde29832c205996f6918bd92e18c9257681fc467327bf989bfd6551bc337034253f57af9fb1e6cf74688062dc
║  9293fc3e70462dd743f63ee8df43fa7712959fd54e3d362e9cb5168ed2533206379b24033a7f8de6ab37a5e7e589b80a9f5be21da88a5e9524b7b9ac9506dc19
║  65745f91e7a2743c01cb3a556353782098f43d1af94fbaadae905239acf7ec1357c6766c2296c9abb87fb9d487b58f8c7a98059ffdd93732a4060cf8b63fd36d
║  741b8132c8bd0fcfb7e6a60e24955baf7f960ef0f0357e888f9caa2b247c96b8028a2ce634d5248acde29e9e4da6fe31009d9a0a2821772c61aaebebc931dbad
║  0d62a92ad16d402a891143015af8b2fe6eca8c260a9a7941dcac655cf656ca2abfdbf59085c0f32d21d613bf0a61a70636b3bbf793b2761f9d124f3ac611c827
║  db73681ebd791d5d922e83dbdc048356566c94405e4bbd6a068090a16818810a3a1d2a4d379210c71d0cddcdbde1684360a9ae80fb82e88643d43bc46463dda4
║  16250605fbfbd39aa07cdf6a9c25fb95d59985706f5a4f2395b498ed013bc3940863aa757b77dbc2b0ca0fd9f9c00855075f07ec2a8c446d77aad12b8c54910c
║  0bf8291bcd103106b993d6c8746d7f9b48b6d2937596d28eac8a6e86a95ef2c38a93ac2868d7dddd7837cfdc5b3328a9930f5fe9bbcb7ba3e19c20c81f745bdd
║  5f37bcf7c800fe7056ea7e088e0186d82b7779a88f3f4af3a5285311c7dd6830f56737c8fe40dfe25c732ffbfdac6c076223145a2d3d96a42c5d989231621a3d
║  de12e6e75117ca06d2227357b713f852813f8f14aa05dec64be0432f72999a31b81051ed97877b732086dc03d6d840236720009fedd4e61f8c68aedd66647be1
║  b59495364997056b97d6b7e8114d401ba16cb501f4d8bd24f520a8997a4f79568379a32705470036f781b7ba695b2f1bad3377914037ecaba517c6e5a052a6f1
║  7d28cfbdb8a18d5263aab9baa3bd01098a1453fc64f12485c3bfa26373c5021856f2aeb6a7bbbd23f2e9a93be45d49224f54f77f8aa7201798c0bd4a6b31e1e2
║  954bade79c3351052685ed1c54846f68d83a8634a52ef56c36b97955201f48f21df4466e05b5dec5ee14efb4f41fc1a22deeedd1dbc1391850fb8884d72f7973
║  49095388ae1da265eab66af2f41cdcb9a7cfdb6d612841782a1b7e098d69e6ecbcf788a4160d0396a84352949af976648874220ac464ce6af5b000a1d663dba6
║  42486dfb3e9b4d3e96be736da702f84f1619bb0f347b430186cf2caeb661f8e65ee216b112b3cb6dc44577778a43ad92e8da5f6f8b5f9a30b72cab13eb1f7502
║  ec7ef7c75149e86106f52c910dc0ebce475cc7959ea0302c651c9f18ab1085f3c3d4de6826a15838583fc755083f59aeba6d7ac14a37190d5ee61ec48dd0cd93
║  fb5ac1c14358b0275a6331ebeafc11a3f1835a36dd1d1ec9eea54ab8537346938025d0fab915b8a6264f806ad007dca3112ca1d67522c0091ae0639717762d3e
║  933c41bea218ad2fe9cf5ae3d309c7247e7d79a4472bab63ad1b90e962521e307fbcb27ac33c3aacaf32892305346d392bf532b74f3120cdcfc0643bf422e407
║  7d371af7bc8aca1bad35cd4a7e08a716264448fc6bad8d15a49d0501076ea41e1dd020991a0d003f2e5424d8e09c5f5044792f30bd25ab6b4400a686a5e27728
║  ef6e35780feed7f8688f22462553d1b452e1af4a7f560fbf66d938a5d682af3973a28bdc1c823d54d4b35f363e998f2a91f68d5ed05bd8ea2dbc2cf05d1c4650
║  177ad5f00e262c2f343642acee19323b99a7b5dddff01b3a7bb0b5bef6ff353c56669facb90936435e8794c50a14303337484b56767ba7e1e9eaedfafd5786db
║  f200000000000000000000040d161e252c3d41
╚═══ 1 ═══╝
*)
