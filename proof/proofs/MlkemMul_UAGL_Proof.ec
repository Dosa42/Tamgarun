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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3b2141b1b2c545a0584f825e7fb14959feabf3e929e5948d46743131a29d663f84c89814708d648a25b6597e3a879c699d6ae9590325ef6ccf5addf38d3bd803
║
║  9a5aa54bd39900ca2eb2c083ada50bb1986e4a968c9691ab96b8c287ae6b210973ef5a1763617f9319bfc08ddd64276ca4c9c2fcfa601de44a9ec2622de722da
║  9217730dc44c45eb51bddb2c4cf4bc67ed635e58feab58bcd3ad4c97a023f6b9684b9e38c9b9cba44bad4727b70932668fdc9b4e2c5b4db966d2bf2de789d288
║  6b015fcdb137d6239599713677b02c13a5e649f925f3a17f4c86571d5ca859a68a814872f1b53377247d4f8d6d0acfb6cb55b3d5572766378eba90891d46358f
║  70e1ef115d15cc77bf03da3ca6a964fdf42e6776d8a391735a40be99754e015b2e79745ac9edcc4b208902667b3613902528a7a848d4e0da5352557038135f0b
║  dd202719ce38ee7a8b5c25aa5ebf438fe6631b2a2ea8742e968b5b9665539620d13247163d3f5feb015b3fd02ff630f2f3b158a227a667a093b6d460476c050f
║  40d3cb9b432d96b155e331f748f37a19863573056e96b20dfa21f753f4fc1c5681d5ed73e1e926a5832fab482d1253feed515dd6d4a64e1f32781e417f8f7381
║  744c6309f5a6f1c09275cd1b797ee219836f49ff235c63b12be8a24eb5296f3e2559dad581cc59802bb8ef908a420c531b3104fd72644ca076f75b1958c25d45
║  669b710fb3787f07a7415e0ce10c329e061b9bf76cd639c1ab8592c777f13ab62b63abcc48a8aff6e5d0b2910f9628f7f409da7db37e9b7bef52e8a6d3c41f38
║  622b34fe1642dee7f57750058ceed456492a32a2c7f3c5c0f17a88c813ab2807b8663251a4b0a04f37548bd7d08c0b705f59494fbd429685e8ad42d784da0833
║  43f86f3d92f82613a2ff46142b88217ca91428c9ca425d8c3cb4e0c452db87a83ebda49bcd326faed7b556df3cf589a2f3febe521ef3400ed48a050274e37489
║  f0999e4786704236c32a0e6e8d74dcac5cf3b937f6cec68563df0d09d0c506d40a7560bd4b2d5e3073637b54d6bf505c009ff0ed9ff7fe50e082520299eeaaf9
║  3c8b0bb01954cfc5fe2f5a3be61e6ee197cc9c0015ad52e5c0d85d11671cdb9a95af76bba4ed22b68e84a53da0578ecc348261f33ba3499be38b2a491017a3cc
║  73152a08609f63025320f0c2d3c71bbaacd2993185b018dd2c96e6df8975662797ae93da50f849f963cea73058123a9054b7dadd5728a444ffa9803a51dff97f
║  e4fcac647208a73dc58e02f272f0c185a5bb550b60e1c52241bb32a7557339460623dbbb0029315acdfe98c8ae91a4ec65cfb69eb8036852c4476932d4442626
║  470c2c5b1b6dbd2ea01cfabe39055d6473bc35c59ff86e5bad6b28e1c17db18af9e4678fb686f751db75854df1c104bed0167619956baa3c7fb09a63c448a154
║  6ed47d44672e65752f170ab15764e3edcddf2e144fabe80e6b99a3eb5a0422920d60503e3fe28f5b4135adb0a970772ce51a50af936023603fd04a5be4d41c59
║  68ec08e851be776c8438960199f5a04b268a33f8563cea057dbaa28e9f9457538b582262d40eda3b30868370958deb33470d93edd434b9bbefadffc9d030d697
║  0f8978a42675ccb8a9b2add12df67794e44b89fdbb77f5f2adae127f29b20e713952cfae5bbed0d6d639e6b0626f5fbb9bed393e83fcb7cd8ac6ebdc55c0fe98
║  5b935a419a48b9fdc8ef45e66d0e698a7256920182dae1ffbe47d6b7c8a545cef2bbae8916a02b020b4315c5b8e7ed715adbcd94c63a86aa596c487bf1ebe860
║  efe608d926b875b131d052c2d22acbf76e368cc2b30fe5127737eee59ff0e701b3ae8a2703962cd5e7e36a62fbca93dbad28234a715524f24a2275e5def2d022
║  93c8af6a733a5035b8bfe8b77bd41570f7187336cb175eebba9b00007089f7765200b6e8f88da3b93b3711b8b9c562f034273654870a17160d3f959d15735721
║  222bdbefb477b99cfb24deae4b5c0625565b9474e91430879503b54d310cdeb2724e8988e856da869eaa09f42a39f421a10376db134021d3d00e1adfb8d11b0e
║  2f408cfe369cd39903b217df46a10fce0882f6b34d0bae19f4b358c5671fb4c8828817173e6aac213cafc08c1687b8a8fff30e1a84d789ba44a753fd8be59f93
║  c63089a76304d80430d528ff54e8295deb87812f5e42e93c7c82a5a01d992b7d25f349eaa3c72cb6326a59d0810bb5ed6001ed697608210900c96c63bb1bf82f
║  89b291133e48b8863391093f486d9702510dc8bc50849d46ae0eed0d60179a7207fc27160d959cbd98d3b399042b253ded96a70c7ce7a9507bb6a49a1ed78e6d
║  11fdc2e5b0bd9cbdaf4f2ebfa02048d260aab925f6bd2dac5a36660ec16291358fb30764afff1bc60a21cb21d51c6b4065e696f2036b3c0f2f3d382649acfffb
║  6d7e6c82db5b3eb4f12ed943d6b3ae8845af76b775df0099ac3d274e0c023b31ace6a8bd3a605b1100411de7761cf701486c5737d632afb6ab5916f4c9585033
║  e753e5545e80178c4ca0b11e287b8c5f61e41741d9a2e2917d71514431f2d7273eb15e31ed329a232a636d1dfc0e0286737c907ca5aa378187fddab8d63ee68c
║  ee9bd57ed456fae0959bfaa0a6fdf19440f19135d3e47e58bd759bf5f3a905b92fc5d73684239ef9f8f76b7fdc73af451e3fc867940ff08f493681817ad3ba3d
║  2d9de83ae485aff94a15ff913abc64a503249cf872a9fe9cdc11471125dc03f0406ec5d612b98ede203e7a868ecda6b233197c89dfbbc92c52d6be815d21a6f2
║  135f0fe40a66345737d7d6e133e3bf0f17f0e5390bd361ffaefae96ad2c5bf23ba9fab3fdcb876b1b36d40846ef190be6361b9d71e8a09ca29150b1a5c23345c
║  98e6d67e4459396cf027e6b37ac3443addd70262777de8ca84998b2cb181beea601f8da13b6595cacac15ee20696ca9d684b79a3d0f7ec93a408ef54dcec80d9
║  579276986be332fbcfa806cc743028edc38d5cbc7a253f9962f8299504de258bf699c385f2825455a4fabccfa51e4f7d2f07a616d5caa7c2621aeb9430c44c50
║  d60ab14db3ff81624df9dbb3fa20400626f956e8ac1c8ab3020afbe1dfd21f62688fb9a8867b674268e91fd0f2acdc123d3325c279afb78e7e947859b3cd1084
║  27d7e72ac6e2eeafef028cf66e711c5b5d7e0a653992660124ffaa208f863991d84b9d96b7727e2c55be8990cd765e6e2ad9ccea85ea0e8c574a98b9b642d917
║  800357edaf72d4562b14721a376328d813dbbcdd7b6cc05c4c017c6223720022cd0975cd3ef6333182f6869927dfec70fdb335d7f99f4ca7297448272e5b9d17
║  c0332c6ec23ba87aeaf7cc3e789d2097538601b2c23925e357b35b7eb1d8ec924e605f5b73a1b37bb7ef6790a63bd08d9d123514210a2ba09d54b3f25d8e8a46
║  da80d96f783f9278f19fea6c8a89fad99e7e1d5c24737f27f1211c8b8654856881f7a8c5dc9b48453417310d5bb7e557f238458b4a9b6a46c55aef3d4f07f52c
║  023352d312b84d0522324a0bbaf383d1d6727ee7a2a48a2d8dd0f515431dcd7be3afdb7e1b15955a855d5ab7a18ea95a07a31cb233206ade1d94ea897f3060e8
║  4328be43507e7ba1a07258700200718e9e443148e594b742e79ebef81b3da5afba8967048f2b4e849fc734c4e7e918952cd206dd5e2a20e4223aa8106803c872
║  f3ded8ba6c6e0a29b554eae712a62bdd29ab9407d7f36155ac83b11ff1390b49a2274f2a32b71de4e4e0909099f8ea84ab8a80796d5d7078197569acb8e917ce
║  87a4b5e0d2482f803f0a3fd87db877234769ce87257741328f32c5a18d41d12d3f75376b683035a8a1751f05a0bbad6bcfbd0d37e47a3199e58a9d8fc897bfe6
║  7adb609ee94926fce987cc7b3e5d6b2b42c0f6bc9cd5020b21b5747ed317a5915296b24c8afe09581fa4f204ed5289ff059a82881d7c2a1635151dfbeed61566
║  922ef4348e9d377591a112a9b1fef3cc079fa8c403872f600dce9d800bfd07fd106b48a9f54b04d003db4c5fbf76158e6b165809e1151f62d59fcf295febe876
║  91808435705ead66aab4091cdd3e7a189e6aee1dd491cee567bf04a0ef946461c7970188e995079ae3ca9afdb5fb9dc0291e319fe6559fc706b2b45f5188013f
║  e82fbf6144907938d52bc4876810fc2ef973d13b259dfdf66d78e295c2b9ed7b8034a3a3279fa60b3b80d5530783981ffe468c72eb16f55478c4a1cabadb26fe
║  3c253970c7618113b98c9c90ad438f6808c8b88ce149dc76aa635cf6468d99bef52c97f10f8e3fcd0add658e42a4c29aab06999fc411701b9bf5ab662a9903f0
║  72738100e1fc6121be3161316334c84ff491ef7c47105e73577a89ef212a78985ab7bcd8e3a3bf6ce542f9edb37023c9412d5cfa309cf85e0da069b76b896aaf
║  fd607d515253193ab835ed85650bd09ecbaeced6b8bd48e6f2312f996b3fe41a5e1e10f2089aebca1ef5b6af230e6d6bc54d2ed2e117c790a7a8559a03e8a6c7
║  b3758d4f1b866c635a2deebb94fe99b4e3b23d6401e7d072b17be6bcba77e4e90d34ddca2e549df32272e14b685572bedee6a3b2710768410cd7152bd2599257
║  9ade3a62b3c7b85c051d4ab77259dbc0e9dc6ecf5ec25585b3598f5393028284c84fc3c658448537765a01c05fe4191e15efca31d5e41fe01f43a0a3d16f479e
║  afa3c32dcdb394d1e1b1ab86b3baa182041d2e4f3a3f65d3d8a8a1027fe4e15be2751b3cd006df086f3e9c3556aa5a62e1424c88f93c70ed757330185c90ea08
║  d6f7c53514a55b3158a19da49ccb7d073885fb2db0c0be8c29371ca4c81adfdce7e82d89d2c4c8c75534244bd3dc13095787cda836710e399399dc398f09b1ae
║  ee65b7f2f0fd2798b1cc3266ad4463d241dc467ce8a49d8879738c744baf4ade7876640ed31565de25581038fd43aa239482e5456a1c6b8546b0ce1f9a118f4d
║  2ddfd35b8312288defc761ba1cd33af7d4fb7e9006157d1be3db05f7f1ecd7bc82638eece1800c37212a7e4e4a939cbb810bf382611fdd9678d02296ec1171f4
║  7a80aad5b86295d18ebe91a70c69e74cda43bb8b26033cdff98de18e0fa06e328ce82e35e2a20bd9a1b4f5435f3524a1a75ebd8b383ce276565709d36f7c20a9
║  941056b08f3b802e5f3ff65811486794b4054d25876c35b82aee849da555e5d901c41820347f01ec3b9861d71a8015741193306578a7373be7b592ffd4757716
║  1c11da8d3d803403b917efa972e133f90a4488340d3f6f6976a66a012b7284b301f08f6eca7953a38d67b5425ae5518d8d5cdaf676276f43b5c17a2d2f8a807f
║  2432569358fe7f1e6ba3108f3a51914fc33f536494d1537e680c403094b8d932f149429621e1053a32c8e32bcc906ff1c1b544222e5fa37acaa5a5db51d4a2d0
║  0a67bfaa97df15b40cf1b4904c19987f1cbdf8683f7ab6893acc291b03e76c8be61330477af4dfeec557173d9e72d419714899fd331234cf2932d03614d18b29
║  c4b0ec962c666f32bab8b54d04be1885f537954fb118d60c7cc01b4b759221821e39708b46ec5fb31893e955f4150250d91117158e414ebf218f45dc147d623a
║  46473b90cb21734664eb042b44df99d23925253cf62e19dad189b2d16c017a0d504da9cc28d251d9741f4a58d636dc088d1d75f47d7fa482e9660759e56de35a
║  c81eeadbde4c8a6b755496c59d76fd295cdc00c2b2ab94cd5ba7586767b6eccf3f65457b05a1167a0ad51966deb2744c47f2b64fe6a84666fc687d936df05316
║  ff216138cd00b8f16df94a3bea8fae7b54e5de329bd9add1f55b770d9cc79e5968c4410a0feb51a863f0c1175e1b9944bc38c4b4bce6ba96fbf7ab0c6b9da061
║  3f1ea6936349b0687d4312a0afbdf4f5338459980ba9484d87bd6039503bfdd5eca10562992ff3cdf53334f73d3cf82078db1c1b82b1d0f4ca24ef21f7f5a8a2
║  945f372fc02931cb4f4cd3dcbd4ffa742984b2c0981edca804c413a2529d7fb39721cb4c861a5fa4be1547dc1362714d28496261adca528acf671597443f8a70
║  0a1c35d9499ce9754be31a5bdeb6a298eb29248b1eff0a7bf261b634280afc8f83984f2863f5dcb7153c7899a5825f72d6cf54e4f076e97c68bb5d86fc2998ff
║  f5d341276046a30fcbe97dc0acbeee2e9300ea85b4cf662c23543a38baae2b145b02f5511ef6dc3658fafc4a5a66b7a56f60986fb0edbc5d050d4f0bc5faf1ec
║  ac38e08e6bfa153970fc0727e7598a8320b7fe4a784d1414eb051a801d4d44c18a12befdcf16c39988abf8055d1c4baeb80aefb21741123fabe972ec7e81ebf7
║  eaffb97750d3803e8d58ef002fd1245cdcafbafeaf43d00cd157fa0347ee9ed9e3d0944b212ed18786195f8f9a555538e3a36427e643173cdd3a681ed782ea8d
║  4179d7ddf718c65147babffa21c2a4f1d54ecb45964066632fab613309cb9450bbda4e2544874888f91efa3441d8f3766e278ffdfa13ddf5f4f0a9ca3dfaeb8a
║  162b35435057686b898ca5a8bed5083a659c9ea3d2161b1f2e447a9df40b121a3a3d4265739ef300464eb5dceff2fb0614282933464b8bbcc4ccdf2c3f8ca9c2
║  07274a6ba1ccdf000000000e151d272f3b4047
╚═══ 1 ═══╝
*)
