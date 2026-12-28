(*
UAGL ─ MlkemMul_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_poly_invntt against invntt of Spec/Rq.ec, and the product in
   Z_q[X]/(X^256 + 1).

   uagl_poly_invntt_spec_h  liftw r = invntt (liftw V) * 2^16 for |V[i]| <= 32767
   uagl_mul_h               mlkem_poly_ntt a; mlkem_poly_ntt b;
                            mlkem_poly_basemul r a b 0; mlkem_poly_invntt r:
                            liftw r = liftw a &* liftw b, |r[i]| < q
                            condition: a, b disjoint; |a[i]|, |b[i]| <= 45561 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256.
require import NttTree.
from Spec require import GFq Rq NttRing.
(*---*) import Zq.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Centered representative of a polynomial                                    *)

op repw (p : poly) : wpoly =
  Array256.init (fun i => W32.of_int (cq (asint p.[i]))).

lemma repw_bnd p : cbnd (repw p) 1664.
proof.
move=> i hi; rewrite /repw Array256.initiE //=.
by have := cq_bnd (asint p.[i]); rewrite W32.to_sintK_small /=; smt().
qed.

lemma repwK p : liftw (repw p) = p.
proof.
apply Array256.tP => i hi; rewrite liftwE // /repw Array256.initiE //=.
have h := cq_bnd (asint p.[i]).
rewrite W32.to_sintK_small /=; 1: smt().
by rewrite -{2}(asintK p.[i]); apply incoeff_cong; apply cq_cong.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_invntt = invntt * 2^16                                          *)

lemma map_scale (p : poly) (c : coeff) :
  Array256.map (fun x => c * x) p = scale p c.
proof. by apply Array256.tP => i hi; rewrite /scale !mapiE //= ZqRing.mulrC. qed.

hoare uagl_poly_invntt_spec_h (V : wpoly) (_r : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_invntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = V /\ cbnd V 32767 /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = scale (invntt (liftw V)) (incoeff 65536) /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
conseq (uagl_poly_invntt_h (repw (invntt (liftw V))) V _r _m 1664).
+ move=> &hr /> hr hV hsafe.
  by rewrite repwK nttK; split; [apply repw_bnd | done].
move=> &hr _ mem safe [#] h _ hb hf hs.
by rewrite h repwK map_scale.
qed.

(* ------------------------------------------------------------------------- *)
(* Product in Z_q[X]/(X^256 + 1)                                              *)

module UMul = {
  proc main (v_r v_a v_b : W64.t) : unit = {
    UMlkem.f_mlkem_poly_ntt(v_a);
    UMlkem.f_mlkem_poly_ntt(v_b);
    UMlkem.f_mlkem_poly_basemul(v_r, v_a, v_b, W64.zero);
    UMlkem.f_mlkem_poly_invntt(v_r);
  }
}.

op disj32 (a b : int) = a + 1024 <= b \/ b + 1024 <= a.

op frame3 (m0 m : global_mem_t) (r a b : int) =
  forall x, !(r <= x < r + 1024) => !(a <= x < a + 1024) => !(b <= x < b + 1024) =>
    m.[x] = m0.[x].

lemma frame_coefs (m0 m : global_mem_t) (p x : int) :
  frame32 m0 m p => disj32 p x => coefs_at m x = coefs_at m0 x.
proof.
move=> hf hd; apply Array256.tP => i hi; rewrite /coefs_at !Array256.initiE //=.
apply W4u8.wordP => k hk.
by rewrite !loadW32_bits8 // /loadW8 hf //; smt().
qed.

lemma scaleM (p : poly) (c d : coeff) : scale (scale p c) d = scale p (c * d).
proof. by apply Array256.tP => i hi; rewrite /scale !mapiE //= ZqRing.mulrA. qed.

lemma scale1 (p : poly) : scale p Zq.one = p.
proof. by apply Array256.tP => i hi; rewrite /scale mapiE //= ZqRing.mulr1. qed.

lemma mul_final (A B V : wpoly) (NA NB : wpoly) :
  liftw NA = ntt (liftw A) => liftw NB = ntt (liftw B) =>
  liftw V = scale (basemul (liftw NA) (liftw NB)) (incoeff 169) =>
  scale (invntt (liftw V)) (incoeff 65536) = liftw A &* liftw B.
proof.
move=> -> -> ->.
rewrite -mul_comm_ntt invntt_scale invnttK scaleM.
by rewrite ZqRing.mulrC r_rinv scale1.
qed.

hoare uagl_mul_h (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) (Ba Bb : int) :
  UMul.main :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    disj32 (to_uint _a) (to_uint _b) /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    0 <= Ba /\ Ba + 6 * 3329 < 65536 /\ cbnd A Ba /\
    0 <= Bb /\ Bb + 6 * 3329 < 65536 /\ cbnd B Bb /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &* liftw B /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame3 _m Glob.mem (to_uint _r) (to_uint _a) (to_uint _b) /\ UGhost.safe.
proof.
proc.
ecall (uagl_poly_invntt_spec_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
ecall (uagl_poly_basemul_h (coefs_at Glob.mem (to_uint v_a)) (coefs_at Glob.mem (to_uint v_b))
         (coefs_at Glob.mem (to_uint v_r)) v_r v_a v_b W64.zero Glob.mem).
ecall (uagl_poly_ntt_h (coefs_at Glob.mem (to_uint v_b)) v_b Glob.mem Bb).
ecall (uagl_poly_ntt_h (coefs_at Glob.mem (to_uint v_a)) v_a Glob.mem Ba).
auto => /> &hr hr ha hb hd hsa hsb hBa0 hBa hA hBb0 hBb hB hsafe.
move=> m1 s1 hl1 hb1 hf1 _.
have eB: coefs_at m1 (to_uint _b) = coefs_at _m (to_uint _b) by apply (frame_coefs _ _ _ _ hf1).
rewrite eB; split; first by done.
move=> _ m2 s2 hl2 hb2 hf2 _.
have eA: coefs_at m2 (to_uint _a) = coefs_at m1 (to_uint _a).
+ by apply (frame_coefs _ _ _ _ hf2); smt().
rewrite eA; split.
+ apply (bok_bnd _ _ 1664 1664) => //.
  + by move=> i hi; have := hb1 i hi; smt().
  by move=> i hi; have := hb2 i hi; smt().
move=> _ m3 s3 hl3 hb3 hf3 _; split.
+ by move=> i hi; have := hb3 i hi; rewrite /acc_val /=; smt().
move=> _ m4 s4 hl4 hb4 hf4 _; split.
+ rewrite hl4; apply (mul_final _ _ _ _ _ hl1 hl2).
  by rewrite hl3 /bmspec.
by move=> x h1 h2 h3; rewrite hf4 // hf3 // hf2 // hf1.
qed.

lemma uagl_mul_ll : islossless UMul.main.
proof.
by proc; call uagl_poly_invntt_ll; call uagl_poly_basemul_ll; call uagl_poly_ntt_ll;
   call uagl_poly_ntt_ll; auto.
qed.

phoare uagl_mul_ph (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) (Ba Bb : int) :
  [ UMul.main :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    disj32 (to_uint _a) (to_uint _b) /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    0 <= Ba /\ Ba + 6 * 3329 < 65536 /\ cbnd A Ba /\
    0 <= Bb /\ Bb + 6 * 3329 < 65536 /\ cbnd B Bb /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &* liftw B /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame3 _m Glob.mem (to_uint _r) (to_uint _a) (to_uint _b) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_mul_ll (uagl_mul_h A B _r _a _b _m Ba Bb). qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemMul_UAGL_Proof.ec ◇
║  kapsam ─ 7502 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  cac56c9d3317b34e6a17f8e15ceae77f9e7f3e477ef4f5191953d6744b82f27a023cf034210084dc7f421d4b49dc065860c6121915da3c86f2f3273794502c0d
║
║  8b52fc335a9ead2f5640fc5603fbae5e940e31eefe589d52ac2e5b7a232d95e21722f60f276a7d2d0076a48bb569a402a1deecce49f0db6b9c2d57647417a544
║  f2ec547c567816dec322b18daf8bdff3a69649dcefcc8c69c80af7a66226e0d0909f343699750ff6ee3d4d4b4b710f1f64241422efc3647c124897f821c0e536
║  5296fec14adcdde001d011fed727afaf3f27fc0fa61b490ee7d5b7a213de50421f2ee449bdddc4c49000efc47f7e03d5f6159c59597904df9b69e9be9ac92134
║  b88d197298c05ba52726e14fa8df62992be8316eeee90276a829c3fc1d6fe32df13cb6b2fcaafba45b10259b8335129b2cb5f2f6bd5abcdd143356e144486887
║  8ac58352059e6beffbf78432a66505aa2c26a169e6d71b17460bdd94c447bc6fe717d3eeaf0f8d65a39830228390919b423dbbe1c0d21769becfc72c71a3fe90
║  b422ea216b81230601c20e60f39df9623f4aef82336d47c6e1b71a1d8e12e93bf266910730fb3f2ceaa592d976d8313c44c5027ba660477c6351659bab4d6988
║  9855d1be638b8a5419a88f2731a4d7cc9efd7ccc199d3f8d1046f75d09cd153f90d44ce707f0f5cfc75e0a639bde877747fbfce05ea14aa68e6020130f4c4e17
║  cd52e60aa0bbb6651906be5390cf36aaea5c36d209ef7894154ced534a33ac7e4fab7a2162e7b76b658bde0172b6f0c965753cbe65504e537466eaaeaac0ad74
║  5c9b71e8a995185ec63585267cd819f6da5f6cdf9e6b1f8a5f51895d776e925140a8e08116db14cc8462b37d1a0bcaf0f32d4ba11cf62cd13738cd18253a9b2e
║  4121c89911a439e08f7cdf4961be1b9457f582f8d9ec91e0123ba09f17a9dd7dba615c2b9292d4c240efe51550c7c617aabbf2e361566d94d787aa98ea5de6a0
║  a5fe5f56f6ef4983df08ab7775117bf399421801c93d199bdf84d9405ff554930d95d9323182d4dbb60ff4dc5004b0e0137e4eac18b5e9eacc512ba41a00fe87
║  375d5518c3fbebba08886a224cdd924887f0f436d1eee47d7084d52f40de1b063c467920316217276bf63db2d1b5ade96c6131e6bad40dbc57518f3b67f1b3cc
║  a98a0063194997e100eb02fcf7f9eb3819603b35c0581a8d6e046199094678c62f382a787a4b8eef91d0a25d2bbf3a92720d516b291495d1bdf58d0cd1041340
║  87c661c52e311fd4ec39f0e384624d01b3e5e8d4248287c62f41316733d9365b8edd0bd109649b51032ab469cabf78838f2397876102dde2560418c3fc04639b
║  b794bddc2778f4745848416eec2ed5d0eaf72c26075e0e29cbdd356e42ba82b56d57e90027a374a0120422afefa1ff5326e35875bcd143cdc90af4f359b00485
║  5356d3acd7fb0349143511565d9dee5456d6eb8a3a5cf92da99b83107cefd25233a3f4201709a9ca8552f96f3129a5bb057834832bb3308678999311dd29aecb
║  bd30c4753c427807ae6b0b3fa50d2441591f809a80e190b081a4e880e046931ee284c10c439f8f4dc0842f5bb1cc5c8644df2eb43d8edf5b70fc3079aad4e398
║  2c6c9a2329bb0512b88f5c491df48d2f96b87729f4be9bae7108efd2aef07463431f124950e9b11d1e622767fc1f42756648fac6973b772f83f37528a1939675
║  cd472cac0b6fbb7b31ed1577bc80aea0135188254f956e584ea4b92574ddbea9046501c43fe040f719fe6200b7700da2bce6f964be17a1da400b23be80fb9e53
║  8b7675f01e0585bebe3e16acf35adb34a8dff43308b132564574e97ca53bb4820708243987546741f9d9a0f358f6c95c23a600db4c9f16f717183d2708e4c6b1
║  25907f7d8365c948d63020fb29ab9b183ec1fa3a749fe051c547eed053cf5c8475b498e155b1ede07fafd03398447f6a158f8eb7b03ca0abef998c92d11cd0e9
║  3ccfc6d260daa7063bb2f043fd9105eb749ea4b438adc58a5369b3d97db12ad9e9cd83742c10b811fdcb22996ad74ba279a256737fa8740bc8271b555304701d
║  6159b8e78ad4871fe7fc6e336198b0eb980ee84513ac5ace95fb8ed5bd6695c8690ddf9f7e3bb4a82b264a7e6e8dc803f5ea1e710bfe394b536fe5b82a1829e2
║  34accaf9afa88f472161d8a91268d31663c34d3ac0e553ec03b87b42f14122e6a78f1ffbf481ce5decfb830882031e564706dc72740700a795d8f9e50c0c30ed
║  cb9453ff68f2da3906a523ebf56f508815d75159f87f4cc070f292af5996d9520d80ab11e4229c64f984c071128a2cbe160203773097266b384d2676763bd53c
║  ff98100716f47f7e602679d0ac681285716c4bf5b364de0c00c12131c0c889cecae4acb1e1481fb6e69cf5c4a1ed518173586606045d6f3f0a6d4270bad135d9
║  4c2960ef26fe158cacad490395c99c97028f02e2328d4afa88d31a10a5b954ee0655c4414f190c91873a4dcc984228e0a52c4c65189ea4b30532d494ab99e656
║  30453866f26482076caeb7277229bae6c56ed2471bc51d0da68087d2e04787ca409c93c68ecda9b89fb60afcb0fc55698c3512d24ff1777afc42e85c92992c04
║  71421d807cc112ec4eb5aa3ab7430243cabc2636ac16c3f521cf752a2e475df22a77ecc175de54dfc113628f87df5118fa69b6caff61845e751bb3076cc88abe
║  278e76bd2d99cb08bd404e4dd0501e952f6fa6ffd6e5f04ea00117def6e83628ac47eb43045d6a83b4daaf47160320002527bffed6febe7c5c47e40ed8e04fdf
║  7d08985b9950aa2c5987845c19d88fed04cb9550ca81fa3a4319f11ab45ce0d5a2094eda4ddf4a960c7733842a8a9f7966fc00340db5787acaecd6929d371607
║  f74ac9e1ede8846a138acc3ffc8b946a4a1bfd0e6718d358962e3aae01cb54f59afbdb122aa90751dbe4c919ef730d8420eff21ae6d420605f21ee721f84299e
║  594bfbf44a2b1c7f9854e32819b29ae21cc80cff9bd4a86a236cbda36f6b3bfa8be8229340d57e9ffe367be1d070c47d8dfbec61ab82709d629e5779f0383958
║  3fa3a04b9ab0d38f60ba3defcfe34da75c925bcf5aff523258f27e16dcc68a263c3a04471ede3279913742ce5ac6dfb68c0a3493877995c2e7b5ee9a4c04cd65
║  30070ebfa2ba3ea1da5d301cca50b8fdf942c5bc619b36665da41ee18d52f0d8bbd412e2041651b75ed606e9175da7cfc61171cf5bebab289226b952573efd61
║  7dc712bd3ec294e0fdc6a43aa14b058791cbfb39e047396bf7195dfd5616f6713a86d9dd95e570533732fda5efcd5dd51092b1a42a5a395218c0f047110c519d
║  18e300305ce956a269838f640f4c5af4375abc4e8b01e5b30d2099150e4dd1dd2ec383b2c9c098a3cd27721faf5152031a48f06163ac67cfcb36550482c3b157
║  d880f81e0299ce625f5a89ba47fa20a8106e69501714041c8ecd69665f8db9f3a45584db5e4ddf881fb6f74049a1db62029828c6f12069be99b231e19fb60dcb
║  2f5d73a274fd8f4dd92aa790a88ef4b31fd3352a455d8820c1cf554251e14b580d1f034c86d1616476c9792e239a6580e3de11db7bdeb487e2d3e9f98f7325dd
║  08aca8923bf96c964e196257cb9a0b94ed2f69afaea378ac41ff459c5d6faa63daf8627d5346e4f7da69a8c94b25f98aa27abfcd9402dc9e5a9177a6038efe66
║  6856aae8a4f59fa73d4b8240a5d8e8091c15a45634c8e79eb8d59647ce0c38a8fa0472b4e8ec44f035b5535ae728eb05098891dd0eecfd219676f27433911607
║  59a1799f193aa1e2cdab85478afdb81b12d81f314ece74f2f88f12b3bed2d170a6dc69692cd9b06106ac239574e7403d18162233b942b32edc0c98b565799285
║  cd8b62f4b1541ddc5e44beecf5c6cd03b2bacedea48356ad4463b84e7f34841478bd9df0a7761d4a94991f019da1f54588f86c3719bea774b5346f08f8d69e1b
║  a5dba1ab1db831b64effc3a6964d18ba0071cdea14314628a4a66b37a4bd916874aadddfa9c67252a9a6b2067091cfe41dc5bc35eaece4caee21e08ba60c08dc
║  616719826aaf49d097da7c7bdb72d13bb465885ba24e5ccede0ec2bf6b08df1f4fe738b118405c909c53197856e50aed68344d59562cbfa1088900533f6caf0e
║  046064ca9eaa5eddc4cc034539cd3e34e616b38ddae0e528b2cdc1fda29d2424c7bc04182b83349fa59b316089c87eded36159979841e3fb6da961baf3ee5c98
║  1e5b8e9e395d6b9480ca8bcfd492d45c95165ef100c75715910f4f389ea5d76dc4ff3aa52789a9afda62c476fe5ae719c0d4f1de32ab96cda83ff222138de9ee
║  0e1d3e736b21571ece44e457696b1764136b28c171cec63f3aff0080f8505e24e0cdf814a59f502a97c2b1645d74e10ae3db9a401a1b6bfd15497b1650e3784a
║  60fa621e83292f3a1c296e3c6693bfd04ea94fe371ff4cce788114b08f264720a1a3ba84ff514f28bdce58d93a8853cc10120f3186b98c348e096c0eecaa97d1
║  ef0f5c8559d6d0cd991584de2033bff5fe532ecd4c69bf36c0414edb530d159e2c0f4405adea2e2c47fe56977c32335e132fe9f8f3968fe4467e7bc5c11f1692
║  6e38ac791e76917b6841a9d28ebb48ce54fa7e2a9a51b983bc96a66d4af59e1ebb4700ee21d3d8c045b2f593a497ea95c31c4d3da49c00eae668949d49976c39
║  4d97e8184635526bb0171f88594ab6972296c3b217d6dd67e6bfe4bb32725403077e68019319fc761836cbf9265d32adb71d9e87827ce378fc562577b424877f
║  09a542f426935e0b1983e5bfd4cff4e715225a4cfa0166435a8370bc2153a5f09cf3b16b7325d65dd7a3d5cdcfd0ca6e5827a32ce18b3bd315c40d0e13f4a3f3
║  d14826314a4ac9c41dc1dfded2caf0f04337d3d9ead3d33a2e369037b8befe2fdb4892289bf60f7203d1ead41da29f45b6182afb8ed325410247af6e65063e0f
║  b6f5f96ab0f80b2f049ad090624a424e4f5fae99c17acf482847be6398149e6be7b0bdbe4ed20e78738f562ffcc9b92a7466c5e1fa9b24dacaccd331a6788e54
║  a2b56aa991a92f9f5141e959e5dd3ab214bc8084f2183c9507a5df0a8cdee31ab816904e475e556817db1d43315b32404a13ca219b8a3c29fea81115df54e7d6
║  bb5adc153876ff4dc1cbecdfad60acc48622050dd45d5f01b1b0ca157f42c03db6936a107b4ab01d9be04d8f983437233a24445906e02cbcac85eaff76e3968f
║  09b77a43afecd1b5276814902a70b5244378d6134533c6b223006d9cac90fa276e89821936d7bebca419c98a63f80036eb81d1fba0f06caef4b374e68318516a
║  ee53ba321cee494e5aa5db7009677e22bf522eb9248a4020791ae06a2e4aa3a70ee26159eb9d01bc7f1aed1989f211f95a8ea4a7ec1ae9c61c94f9dc3d08803b
║  eca529ae0f4e2a6823cdb4dfefb883cd00f476a277020f9482f8eb5ff9fa73554a36e0648c2c2e6a24be73084190a3689c364740b53dee9d92be84d2b6127833
║  a5025c72df5586f7070e7eb7f115fe8294bf4b7839b41b114e8177692a2c34be18a0de7c4e9bf82d39d335449473225d9dff10cf26388a39f2b1041b899c5308
║  be8b88b19367e3c52bba1510a74fe18c8d05849bb2b6896f18ad432910aa12431023629294b4fcc4d171c4804f293fc643c1f917b41314354c780ea513ba6c81
║  ece71c75ec4f0434cc17f7c310fc3c1cd74fe15812d35b6fc536ba3318223424ab7d5981bfc84652c267c2bd2207a5de89f627da20dc4d52abef03b4adc445aa
║  3f35bb983dbcfb91bbf0cba87c098c4882978f4a3b9848cd670744eff3dcc830c78814f82eb13de775d53dfdcc9a109924337b55e7c5ddf7d7a19cb6eb992e36
║  36c7b7bad4a93e56cd03b4320fbf4cb13b253330f1840ec1e8bd0fced2721a42b269ba21af5b689893b33dc6306c79ebc49177931b900a38d4d05780dddb0081
║  24403f791545bedff38067a5f734674978b5f6e743e1c28e7200d8d5db00d4eeef01faddfefeedf54c68198f1010698f972c76ddab0faede87eec968da2f837a
║  201041cc0889c7f7c263c4e686053e9674f80a91830d63e31138834529a3097e6059f63ccb8ad34f2e5d1badfb38a42d953d976af84865f6ecdcfe6c338784b5
║  c6e9143f04af2305d4ebfb6c1a35e13d80b45c2d3143f627263e973d2daee679b4f67acf4085205a81fdb01eab90d4341845c8aedf57a9087d179f14dba173f5
║  23098a14677583dd229b6266a09c58f2e0632268f943bbbf5dc4094418416b52ee312034f3f63c52e1c1de341bbf4b1a7655170508b5d43133a7f250af3fe12e
║  7f31406a51f2b74893bb2f45b831cf722f5cebeacf74e76aacaa86ae55a9a93ad7f59e7e56110f708824eef8fe734ab3e242201ae404db3a9ffeeb3e1d85b802
║  26ed8981ae5485d423ab3239808363c05b379154b86fb9e9ac3e39bed465efb5e038fc41f1a2cebdaeb645a231e24c0fe17c86579a1c66c0c6cd12546458c923
║  18585fddf621445ce5f01a25426fa1b7b849a3abdb36444f66afb102091a49676997eaff09567089bac9d2d8e0ea3e404d4f5a9fb50000000000000000000000
║  0000000000000000000000050a11151b242e35
╚═══ 1 ═══╝
*)
