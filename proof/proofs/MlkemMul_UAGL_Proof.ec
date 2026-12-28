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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  6a6c75682b146d9ed396b90899043336a420992552897d34b051c502665b4462d55fff93defc71540e04c54950f0f6d612bd9a9416927203ab24aefd227c3b0c
║
║  3f91ea41adce7326a06c908a891ed276837dc606a92562f671400fe23091dffa7d78fda334c3c13ad3db0cdb0108243eead460626f44b26391047e9820c06fc2
║  417ed372eca420d38a0993f7d47f55fa3b44c5981f532718422fd5fed74c364ecbf523c55e670c60b910940a48e947d303ac0a94f0a884d9ddd599f294656972
║  81283929663f8281786eef194e1ac019112e6ca7c7b81141919c8127683865e874a2a40e9acc8dee1383185a5a39254d4e0bc2bf5f9e5321fc6884c63e93939e
║  ea5eba5f1b02e6a94b3a432a7db79445fdb36072f944b76f7635ce311dd808d7ef5ca16580177c12f9be7af66d33e59fe350e821e21940a2e0533508aea60624
║  6325b7081a6a88b340937ea033557296d1b768ad81fdcfa8ae3b2622309458dc1ca8b3ae6c1656508f4ccaff8be63912ac309661151c02b6868da322dfc002d5
║  e678185f3dbca8009ef3e91b0f8ab039bee6495d6d1966d8cfc245644302a849e4e67cd72762891f477fdbccfe99e76c60053a1a473a89a4db137e2106987231
║  a2836299efb8819e19ea100a7fd68ff9b3f5d401df4b5f70296e4c553e150990f57ef94b730ca67249507c1189a8e823bc8a2859eaf48432ece8418a43f7b023
║  dc48850cc2cbcdf7ed35c0b1b57e0cebb3af0a3c7c76f9e9edee161fcf7519fa278a393a8c347af667c7b54ebbac1075eed7f70da353f843606132e012079271
║  62138080362e844f9f5bfa9d95b9411024f6fa036fe46d1180247e40e926f2f1751a88633e652b3283d765a81118c23bb7bfaba86c60a5b92425dae850104a9c
║  bbcaff9bce30671afcd89a061dd8e857ec39546fd34519d7e5cd81f2d35c4485b983ae7025096b3d2e80d76a5d0a397b71834cd974d0ea5445c0c0fec4685193
║  f99cde6d97c7b1725131da86b25ac87c734849be47f8ea5fe824b06094c67a2967d338f3228d1985c585e4bdcf8fd73c57b3920218350bcae125be29d5dbb715
║  5d8ec9616e28cb7c61f8040ad53e0dadbc13e6497c48315fcfb80fa100f707f8b80c56452c83146d911c54a2ed933e75a66d577c1316bd0abe6db0f703e6190e
║  b0930d10fb1ccfcb0a75a97d055eaf8cec6219fc79ca05ab99e06a5766b0c383a910bc92fed1e5dcacb12cebc99d6285c3b544215ce234db843821a51d88366a
║  231539d05688d41dbfece90e59cd43cd30a4b53f207ec2e8a2ea32070acd1f65c931dc08b0eaf84ea31c4a3b4337c14c6fba975f2867ef4746a474557ec6f342
║  98fa632ae1b1cad2066e52ec400559027601230ab5c2ff4cee8b156738ea6968fb34bdf6edd36fd8844f0c1c07170d11be4ac42c1ee1b2996a94336df9dea28f
║  b2c6f567aa24d25d0ff50ea67a8c421aca2df3691ef50fa9bc5725b737d18e0e8d147510fa9f8775f5e016e51ba559a07b3dc7edaf253ae6d4e33a777f8d0b1d
║  fbbfd46f06338f2c6a60ac6792380b237ef8e3527bcde5ca8ac5cd6c88f2123417f0781855d0b64a562828c0efc443c8c6ddf235d8e74322a40fe1f795f6551e
║  2f63800dc529e5b4e470358ea6e6e97194f03bea8f7d4073ee528487abf8738e5a062deb45a935f398a0452ba03253248a033f86b2aec4c34075464ea3a72b86
║  c5b9bfa93337946e54f66ec136d0c6c23d249ad5166325b5b108c7c650a7eb1f0ef2bca5c4b63326dd763f226ecf322978d983e1af8f5e22fb2c26ff83886bc0
║  dea2c03d39866680c795e2e3b6c3ca932fc85ed6ab6cdb078b8771bcfabba7cab943f75557a6223965e79c7920304700dcbda7eaf012f4cf4cfa5dc6569e75f5
║  72dd68fbcd33361b99eceabbdb60b967e90c816a2a208e6e91dab0e96e95d97b9123c4565bc6fcc93a15c5271272087a2b556b33990ab1070c1b977719c9836e
║  cdad0f982c2fbbbdd68bbc2687caea4e2eeb05048614afffd9bbda405f40c0e923fafe850696e69b2e2bd969954e084567b1fde7506ade276ab3b49fa78d1435
║  95b37b34f2ed299922ad88949cbcb9129167568e5cbfbd341437efa0807b297dc73ac06681b7f78873f0ff32c727ef56384dd8c47b6a2b12911b4b2edaf7edf4
║  8eabd8a0fc0e36838dcf2004cd13488a02c8378ca756271eacf03a10a3ca84c5d00f3f13e986ecdcbd90b15aa3e550fdb03ffeeed2dd16ede34b40b22a998d98
║  aaf569d788d0e247c1c6d3a139d6f75b9262c7781c86684ed9683b91e5b6dc33088dc5590f8230b622350a55da180a2d13d6b0b828158b4582b5f4a739bbe597
║  a4934cbc3645d9a24c691de4cebedcabba18c0cdd02a1097f13bbe37820bed558a1068e5bb6e763c861eaea7771b5268ba781979aeec05e83d5e15b8254361d5
║  c84ce181688bbc51aa673aaa86fcd24de2edccce1b8f1778f368102c4fadd9f88a725eec9f20f4f2fe84340a3fd08d1072db561905058d52af791c332456f7c3
║  d04208961c1845e4a473c664ad04369fa0007d94becd6503603d0d60c0452c7c89b248422e9962b153c6158a6da95c6c5e1915d6c79e240ce53063a8bfbaaacc
║  3d3ec4760d61c929d3c0fca03f991f601f4c490e0803ef9f1a547d5d7fba13bac9bf1d5b909bab1132309e9a36041baf1ede6650fac23e93d1841870db7cbb6f
║  eac715d5dd8ae64d010e812ec3fe970df6c0e827aa4df82026f4384828a12da06e6664c2fc1b96a13e0e5b7d7131f59bd8ec37838253e8b67f8631b7ab018788
║  902fa4ad2f9e4b8c3a2042b6753f3a600152df880bb4bef5a240c3f479b402ff0aaae18d4d12dcaf6f8cf724c3cbd5abd4afb1c37872c4fa3b16ef1156636ee0
║  a3a22b6f2f44c7bc1cb535406ed90d7243d6c1dd591a72617306f609992add8048dc7f88b9d5865a56fde77a7a0c454c2b15bc55738ff270593563446d2934cd
║  621b78fa4172bae6a6092f51a87cd9cb777f3d2670e7547d479ea675859b7634fabd82c317587917d44724f4e3ccfcc02179db967ed0aa76b4cdcf0df0a419b0
║  b43e6b04515a363e1cda9309a4b874f1a11af2ae6d56ac8e41235a5b2674dc732a04a7ebcc4c38a155a96174510b4be2ee7f9b5dbfdd73d78c09ebbe28690cf2
║  55924a72acae15ba9ee183ceba9d626f50b9ec17de48ddaa3b1a89d28feb154884a4d14290b11fe9056bee0956c28715b0bc1a9a965ac5caaf581980e975edbf
║  b23e410b56a81580e70600adcbef6bf07c0c94ed2bfdb5805ea7994ecda72364282979d5052540a1d3ccdd7d7706e0e18c0af6408e058c0cd4ffe5eeb99a1e97
║  18cd5ae76446710cee7af9644828473e202859cac993aa825fdafe19912510b67c7e0e5a81112ed4557074c35466699c31a405d92f3a04aa3a279349577cd8fb
║  3c4b1f60283c0732ad16f72ed06a944d7a0532213d25ed9af89772300f247d9428a2ac9061f557be28ea3228239d2dc1836ed229ecfb6335a1d8c245098d8684
║  b0d5558637e68eb764d8428aa0a177a9fcefea65b7f926455d50be674fe7c2ef913f8df7fd52dfb64b65e0a28748a5bde28f8abbe162c8821a4accf5cc2365ee
║  81ca7fff320d05fd783d4f60e240562c6a93853608b3958602fc64fcb7481712ae3201e58d6a1b8b8bf1135f678296556eba60f3283a7afc630bda397a19a527
║  0fc3730753c4206b0bfae7c9ae8a2711ab3fd26b262fb4eb11ec7d7168593dc2dbdea07a12c036d5900bf1af9b7ee025682f88088d1f5ee30d60778ce02feda3
║  a9cc374d5af3c7c085bfbefe0ce591f13d99899113f020aa369eb6bc8df73ab246cb5cef0b32da14460e4c7488d46d75d88ee8b6586beee125264c02d7e77a35
║  c61d95f893c8b44008b47a67ff630b84535d7549503cd6ae475559cb1bfecd50cddd3c2b489c2bc9aec2b04dbf6f89da34bb5bf24b8a401ee6a297045959f47f
║  ac482779f0b82fc1ec34399b83884d4c48dd343183d331583978025bd2e7ae4b7b1d93f2c47791bb317679c26952d32f97e02acd97f65f33a534afc6873573d6
║  45595b154b566f54d68479830478a327d9672a39d4ce94ae0da3cca7bee3448018663456fced05e01ecd6897695f261cb87cf89e8d389e14d29e7a7b8117ef37
║  912b8d88455b31fdc3a50cc921c6882496a5d63688499c9d3bd8ebf2cb23eed2a4d7e657c1c9c50a775a5a51e97bdcf70cad2f2920ff810f952165fac08635da
║  608b22dbfdb78c5b96736897350011b08b5eeeed303acb820c4e5afa8a53c3f214a630bbb8208f8cf5de725c3e6f10b615d275c9b953ab08c260ce9c7ba5c237
║  9443b105c62ad64b8140371816ed61bc34ba328ba1be1bfb22f3c4ba2dc8f7f223a375de04c0077b5a5491e0ed9bfedc804f215b0125dc74498f691031f9ee9b
║  e611ebb4c2742778dce28fbe2d7bbe3f222a841f273352b9b2b4dfa0a7d945b891edde87cbc172322bff84b8e7648306f648b7b7a948a5256b33ddb83415bb8c
║  b08a534bfe73b9066e5982d72bd2000867459cb03709f68245afa7e1de11fb5fd7431355ae758b8c1f9af26041a81ad0f3a6ebe20feaa6c48dc2497cb8f7bd32
║  61314ecba150f5cafefeded19783314c61f00672f8baacfc15d58552d01ab6484e10a8e000ee4cd19a374220ddaba0bd5705aaac25e6856ee9eb02ebc4bd6afa
║  3333a7472400f705b92f7ccfb84080ca2e444c51b8dc7124c006f940725e3df16350334e1c8f140adc0a70335e637b578dd2da436fd17843bb3cb703a8cff4fa
║  fc3b07e19229dc19f139df071df37a1d64ac076e4ea1e2e0e37be1a37bc0b19a62686d5df54b053376b23398af0dfb4f4d241b09735fe3cc06586c15fee71444
║  5a9368232431850adbf8ca3c3ef0ff0d2594ea5607f6ab194cf0f86afdd214e8d6ac679f3998ebe1d1ee46d713ee23f552b0479bcf1e1e0beaed6aa4f0e5ae25
║  c65cd3eb7bb805c2e7ef335eea223481cc2189acca6671f3daa86f6f1049a3ac2a9172ecd999068775a33414505262f57e151e7b8bce6937ecf7bc0b52031ac0
║  fe8ab9cea79282664bc111da53845b8dd7d2c7c7f15623169729e039ed440bd848c29462da531c782c5228734d6884894ee31d9a4a65a6d4a9b9fc098989cffe
║  96376491bedf4934d15cc7c397e429e229286d10fd1c5ef2c5111b549efc0fe89664de1dd1c8c1986adca0d7cd535969ad31ebe716ad2238054bd7d40f71e2af
║  bc5b453f5a930628fdee614a096ff70cfef157835a9d6acfd6f502b03cb891074afbe858918ec06b488f6c854be65cf14226ebc91951ef3da3f53fa9049c56e2
║  8425245e3c8c8c2d648fdc8063f738f354fcf34c2291d8eaf4cace1127cb9c5000f9e277292f6d4bd74bd4127cf1482090e20ddd024d9ab59f359fc346f97530
║  834f9b03ab4dc289029bd2d1dec1900cc355693bdd960e6425f6e0ef21c05a10807390e84531d4f4ae18b256768a3122b6913cd34e93819b3389d1b4056c1114
║  2ca9ca9dfbd4235fb1e5b1320e40741a538efccace79795b6199ada35d63c426635ca95054bd59ddd93059c315f16ccaf08fded5196449ad160aaece4bc86acb
║  790da93eb01404cfce45e557f54e78ef6ad8df1deee053e2c502125553ec246441cdb5382d8d1fcb2d57dd921cea6abe9b39a068094d53cbb136acb749951581
║  d5c35fee46dac398fa701884c7d894d7b50fd483f9fa8321f89492098c74d1f3874a571d53a76e60ae160fb06c92e6e57a33bd4d265c16f8b074a4910fca6bab
║  0f58354d6bc7b8f68500ee59c71580cf24941afdc2c88dd96f91552874b0ce0529664f4a3f55e7a662bcf94bbda01d505b8954fc0abb6e71b318a41694ccd426
║  f2f7a9c73babfaa9f7921909c14ef6fb53af7a893991ff8bafcecb2ca8cfe3362d2afb0c65ba2943199e1db2143f80df7345facc5b7947d8ed1219a7164510df
║  a1f13d6f7362c7f2e0661ecad03a25954e8ca013b18ae9445bb0f7f89c41b9fb29c251e297bf2af9c99577755e06967a080e735d4cc6eac959e99b7e6b23423f
║  9fe2c034dd2506540437e6435923e0356aec02e14a6ce5606692d3cd072696cb03be675a41ebbd4e6751e2cb74de76b67f6385ddbdc87beea3ae52557c79eef7
║  c88c51ce170c3af5047946043d30728072039828bdf574b65d0d6a185f8ed961520e17ee990c9bfc384b993ca337ba135690d0dd9a3ae397c7af58333dea3692
║  8dbc5ef1b415596d32f1b63e2c6f1459ead538f4d58ed2fa920b4578bdb02d3d5edb7708c76f83c414911e87245588cb58e13dc4407c8d5405e2d335cee93495
║  497188cfb5eda03e255f497a36e96b28c34a4f3d76efbd66058ee4c41a2d1fc51d0acd0677b93ee497fbc1664dd2d513b845c8ba8ed70c1c987c6f59464219f8
║  ae5f0d9bd76f0d298f0d8d49273f8b534d1cc233797feb0752bdd0b2b8c3230f1fd3cbf4b51484c35926d4988263f88b2b8dc5cd3762cbca07b053f65a2c013d
║  4272a6b0c4dd1948506061e3eb02041a2a4d6c8d8ed73867939eb3bac5d7e30c19274c4f5a7281908592a6c5277f97a6a9d4d827c6e200000000000000000000
║  0000000000000000000000060d161f282c3336
╚═══ 1 ═══╝
*)
