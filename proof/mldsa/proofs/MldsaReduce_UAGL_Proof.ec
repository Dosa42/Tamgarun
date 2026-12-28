(*
UAGL ─ MldsaReduce_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* montgomery_reduce, reduce32, caddq, freeze of ML-DSA-87 and ML-DSA-65.
   q = 8380417, R = 2^32.

   mont_cong     mont a * R = a (mod q)
   mont_bnd      -q < mont a < q                       for -2^31 q <= a < 2^31 q
   red32_cong    red32 a = a (mod q)
   red32_bnd     -6283009 <= red32 a <= 6283008        for every INT32 a
   mont_h        montgomery_reduce returns mont a      for |a| <= 2^62
   reduce32_h    reduce32 returns red32 a              for every INT32 a
   caddq_h       caddq returns a + q if a < 0, else a  for every INT32 a
   freeze_h      freeze returns a mod q in [0, q)      for every INT32 a
   mont_zq, reduce32_zq, caddq_zq, freeze_zq           the same in Z_q of Spec/GFq
   The 65 procedures return the same values as the 87 procedures (equiv). *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.

(* ------------------------------------------------------------------------- *)
(* Integer specifications                                                     *)

op mont (a : int) : int = (a - smod32 (smod32 a * 58728449) * 8380417) %/ 4294967296.

op red32 (a : int) : int = a - (a + 4194304) %/ 8388608 * 8380417.

op cadd (a : int) : int = if a < 0 then a + 8380417 else a.

lemma mont_mul (a : int) :
  a - smod32 (smod32 a * 58728449) * 8380417 = mont a * 4294967296.
proof.
rewrite /mont.
have [k ek] := smod32_cong a.
have [l el] := smod32_cong (smod32 a * 58728449).
rewrite el ek.
have ->: a - ((a + k * 4294967296) * 58728449 + l * 4294967296) * 8380417
         = (- a * 114592 - k * 492168892383233 - l * 8380417) * 4294967296.
+ by ring.
by rewrite mulzK.
qed.

lemma mont_cong (a : int) : (mont a * 4294967296) %% q = a %% q.
proof.
rewrite -mont_mul.
have ->: a - smod32 (smod32 a * 58728449) * 8380417
         = (- smod32 (smod32 a * 58728449)) * q + a by ring.
by rewrite modzMDl.
qed.

lemma mont_rinv (a : int) : mont a %% q = (a * 8265825) %% q.
proof.
have ->: (a * 8265825) %% q = (mont a * 4294967296 * 8265825) %% q.
+ by rewrite -modzMml -(mont_cong a) modzMml.
have ->: mont a * 4294967296 * 8265825 = (mont a * 4236238847) * q + mont a by ring.
by rewrite modzMDl.
qed.

lemma mont_range (a : int) :
  a - 2147483647 * q <= mont a * 4294967296 <= a + 2147483648 * q.
proof. by rewrite -mont_mul; have := smod32_bnd (smod32 a * 58728449); smt(). qed.

lemma mont_bnd (a : int) :
  - 2147483648 * q <= a < 2147483648 * q => -q < mont a < q.
proof. by move=> h; have := mont_range a; smt(). qed.

lemma red32_cong (a : int) : red32 a %% q = a %% q.
proof.
rewrite /red32.
have ->: a - (a + 4194304) %/ 8388608 * 8380417
         = (- (a + 4194304) %/ 8388608) * q + a by ring.
by rewrite modzMDl.
qed.

lemma red32_bnd (a : int) :
  -2147483648 <= a < 2147483648 => -6283009 <= red32 a <= 6283008.
proof. by rewrite /red32; smt(). qed.

lemma cadd_cong (a : int) : cadd a %% q = a %% q.
proof. by rewrite /cadd; case: (a < 0) => _ //; rewrite -(modzMDr 1 a q) /#. qed.

lemma cadd_red32 (a : int) :
  -2147483648 <= a < 2147483648 => cadd (red32 a) = a %% q.
proof.
move=> h; have hb := red32_bnd a h.
rewrite -(red32_cong a) -(cadd_cong (red32 a)) pmod_small // /cadd; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The four procedures of ML-DSA-87                                           *)

lemma mont_w (a : int) :
  -4611686018427387904 <= a <= 4611686018427387904 =>
  let l = u_sar (u_shl (W64.of_int a) (W64.of_int 32)) (W64.of_int 32) in
  let w = u_smull (u_ldrsw l) (W64.of_int 58728449) in
  let t = u_sar (u_shl w (W64.of_int 32)) (W64.of_int 32) in
  u_sar (u_sub (W64.of_int a) (u_smull (u_ldrsw t) (W64.of_int 8380417))) (W64.of_int 32)
  = W64.of_int (mont a).
proof.
move=> ha /=; have hl := smod32_bnd a.
have ht := smod32_bnd (smod32 a * 58728449).
rewrite (low32 a) (ldrsw_small (smod32 a)) 1:// (smull_of (smod32 a) 58728449) 1,2://.
rewrite (low32 (smod32 a * 58728449)) (ldrsw_small _ ht) (smull_of _ 8380417) 1,2://.
by rewrite /u_sub W64.of_intS' sar_of /mont //=; smt().
qed.

hoare mont_h (_a : W64.t) :
  UMldsa87.f_montgomery_reduce :
    v_a = _a /\ -4611686018427387904 <= to_sint _a <= 4611686018427387904
    ==> res = W64.of_int (mont (to_sint _a)).
proof.
proc; auto => &hr [-> h].
by have /= := mont_w (to_sint _a) h; rewrite sintK => ->.
qed.

hoare reduce32_h (_a : int) :
  UMldsa87.f_reduce32 :
    v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
    ==> res = W64.of_int (red32 _a).
proof.
proc; auto => /> h1 h2.
rewrite ldrsw_small // /u_add W64.of_intD' sar_of //=; 1: smt().
have ht: -256 <= (_a + 4194304) %/ 8388608 <= 256 by smt().
by rewrite ldrsw_small 1:/# smull_of 1:/# // /u_sub W64.of_intS'.
qed.

hoare caddq_h (_a : int) :
  UMldsa87.f_caddq :
    v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
    ==> res = W64.of_int (cadd _a).
proof.
proc; auto => /> h1 h2.
rewrite ldrsw_small // sar_of //=; 1: smt().
rewrite /u_add /u_and /cadd; case: (_a < 0) => h.
+ have ->: _a %/ 2147483648 = -1 by smt().
  by rewrite W64.of_intN W64.minus_one W64.and1w W64.of_intD'.
have ->: _a %/ 2147483648 = 0 by smt().
by rewrite W64.and0w W64.of_intD'.
qed.

hoare freeze_h (_a : int) :
  UMldsa87.f_freeze :
    v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
    ==> res = W64.of_int (_a %% q).
proof.
proc; call (caddq_h (red32 _a)); wp; call (reduce32_h _a); auto => /> h1 h2.
have hb := red32_bnd _a _ => //.
by rewrite !ldrsw_small // 1:/# /= cadd_red32 //; smt().
qed.

lemma montgomery_reduce_ll : islossless UMldsa87.f_montgomery_reduce by proc; auto.
lemma reduce32_ll : islossless UMldsa87.f_reduce32 by proc; auto.
lemma caddq_ll : islossless UMldsa87.f_caddq by proc; auto.
lemma freeze_ll : islossless UMldsa87.f_freeze
  by proc; call caddq_ll; wp; call reduce32_ll; auto.

(* ------------------------------------------------------------------------- *)
(* The same results in Z_q                                                    *)

op Rinv : coeff = incoeff 8265825.

lemma RinvE : incoeff 4294967296 * Rinv = Zq.one.
proof. by rewrite /Rinv -incoeffM -incoeff1 -eq_incoeff. qed.

lemma mont_coeff (a : int) : incoeff (mont a) = incoeff a * Rinv.
proof.
have ->: incoeff a = incoeff (mont a * 4294967296) by rewrite -eq_incoeff mont_cong.
by rewrite incoeffM -ZModpRing.mulrA RinvE ZModpRing.mulr1.
qed.

lemma red32_coeff (a : int) : incoeff (red32 a) = incoeff a.
proof. by rewrite -eq_incoeff red32_cong. qed.

phoare mont_zq (_a : W64.t) :
  [ UMldsa87.f_montgomery_reduce :
      v_a = _a /\ -2147483648 * q <= to_sint _a < 2147483648 * q
      ==> incoeff (to_sint res) * incoeff 4294967296 = incoeff (to_sint _a)
          /\ -q < to_sint res < q ] = 1%r.
proof.
conseq montgomery_reduce_ll (mont_h _a) => />; 1: smt().
move=> h1 h2; have hb := mont_bnd (to_sint _a) _; 1: smt().
rewrite sint_small 1:/#; split; last by smt().
by rewrite -incoeffM -eq_incoeff mont_cong.
qed.

phoare reduce32_zq (_a : int) :
  [ UMldsa87.f_reduce32 :
      v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
      ==> incoeff (to_sint res) = incoeff _a /\ -6283009 <= to_sint res <= 6283008 ] = 1%r.
proof.
conseq reduce32_ll (reduce32_h _a) => /> h1 h2.
have hb := red32_bnd _a _ => //.
by rewrite sint_small 1:/# red32_coeff /=; smt().
qed.

phoare caddq_zq (_a : int) :
  [ UMldsa87.f_caddq :
      v_a = W64.of_int _a /\ -q <= _a < q
      ==> to_sint res = asint (incoeff _a) ] = 1%r.
proof.
conseq caddq_ll (caddq_h _a) => />; 1: smt().
move=> h1 h2; rewrite incoeffK -cadd_cong /cadd sint_small; 1: smt().
by rewrite pmod_small /#.
qed.

phoare freeze_zq (_a : int) :
  [ UMldsa87.f_freeze :
      v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
      ==> to_sint res = asint (incoeff _a) ] = 1%r.
proof.
conseq freeze_ll (freeze_h _a) => /> h1 h2.
by rewrite incoeffK sint_small //; smt(modz_cmp).
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the same code under the prefix mldsa65_                         *)

equiv montgomery_reduce_65 :
  UMldsa65.f_mldsa65_montgomery_reduce ~ UMldsa87.f_montgomery_reduce :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv reduce32_65 :
  UMldsa65.f_mldsa65_reduce32 ~ UMldsa87.f_reduce32 :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv caddq_65 :
  UMldsa65.f_mldsa65_caddq ~ UMldsa87.f_caddq :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv freeze_65 :
  UMldsa65.f_mldsa65_freeze ~ UMldsa87.f_freeze :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; call caddq_65; wp; call reduce32_65; auto. qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaReduce_UAGL_Proof.ec ◇
║  kapsam ─ 9207 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5cd78a3ac8b2e3a7a96f2cdd7829892dc5ff81cf1cae43f8c432c7e4654adb22df83c0bc362d76965ad23c42f0ce1500dda783fdffe365ad7ac4a76c11939c01
║
║  ef60f4f8218082f5982a1f9c81d35a4284e77c95088e46ccbc1a38c8126ba55ad46692fcd1d9dcddee1358f2ec1723bcb38c97128f7cfc3cd44109c17a83cdf4
║  9702098110533de491a4dca47e7e6a6fc8edbaa86564e1a16fca1fdfbd2c75d3daa45086b47fd05be8ddb91bc8746ecac797600c61f891c427b4e4327f69f846
║  db60954133f3fb6e4d67ef4fc6ec7e34a139bd8709e79205f10313d813172b64c944a9f3cab98f3a67ef65050f34ff402af04f374b1c138212d21845bdc49a25
║  ef7c2fca7f8c91f2104f12467d87e748447b6a8aa566f0667cbbf3afcf9fe6ccaee49700c8d174c0276bfc6864b949d1ffc8bcf12a06a29ac899f7d3f92b29b2
║  6e219430bf7b9e44bf3336c35166af5a2bb4d620a768aecfff61d3bc41fd2ea3c68b27379b23f82996a1b9094651add2a6721885f3faf205eae3cd49fc50360f
║  9260a2498249bc79e2a05e06e428c6a7cf4f6e4a797835999efe31e2f4ec2032ab6d90e241d1e052c8d3c1d47fa643ad7c12e88bc2e23f2ff527dbbabc9b0c86
║  5f086dc1581f4c52ba29c5a6b5f23057d16b2150739addba52f13810602811c89830876b4b0036b49f628391952006358373b949e49fcdd64334ab8916d90198
║  5249387b7e546f2c15843fdea6d8f6d27cf086d70671f54251e10acd75a5a32f5c9a36cfaf51bac9dc01f9969e8e68e990107869977c828ae424e22dc0a773d5
║  d7dd026fe3cb14419419af111032206aa324fa1d61ef8007d3fc33702b6a553617d099979d733a7c535eac8c45cd944e7d82009beb4a1b8152382f30d2031637
║  7bc6b9d20044b3e48c2f2d38f55ab22c89bd5c43a9febc3b9eb7b3f3e704f693da642143ed0cf4b980e28e8b42d04d9df3c8d241a38b4cb6eccba0b48cd8ba58
║  c2b6ce5454532e2e716f6cc806128d42ae5453ecbca9786b40f1a11aaecd96ced908979fe055c142183d07c20dd3209cd89e95435ffb1d6c5e4ad919db6e5259
║  4a1e0f3a274838bb7f2e8982965bedeb6e6ffdbb8f0c79ad917b7be5cfab6f1e34f5498e2923a528360b3179634bf7b46191004d4f9ec53142902bf4b9c3981e
║  7400c7bcb1e7ee3a45145b7393602ad0e6e5bd913b10c2a117c028783ec906bd541dec49c8849dea6432b496e331fb594968a40638b9246c0b98d6ee5d42cc86
║  de0a8f4d6adc8bbd8a1f37e6ef21fe94de416debe504a253e00efdb3159bfd7172b1ab9b920442b70f1ace4f575051337357060a3f29a777e5afc185e9667fff
║  a558d6b46d8f19fdd2e833dbf30e0f2e7d6e0c73d482a26abbf34d87f6ea92c128adf2623487962e3bacd3dd556094e5428d6a1b7c3babb5ceaac8eb56605fc0
║  d0d258a780600e0bbcd2b79df762bdfb30b3fafeaa87b7ec4969a7b2ed66571f9926722a4576256e7afed3c63abe12e61960bccdf9ea59ae41b803ee9eb57fd1
║  dcaeeeddbaa7ec17e17b7e7556a95cedd2d421f5b3652897d28f11898c67d380c243aa9b41396a321047b8b03e615c8aaac251fd0022b184633ce3d8ef42d87b
║  1fb73b600b622c9ddf8ea31e7223ca4a9fd52aa0ad1c8e9573381f1746febe4e4c38fc1416cd2d5cec223f4fe468e6105909b8d7a7ca16cb42c1938bf431f412
║  9491bd5dd60b3c3acd8c3c12f673d062aea67295570c27a4cfed59f4fa497b5f1ea768ab549151508c3f8185fb6bc8afb4eb2fa8f7de8bde1e8b63e0df18e09f
║  5f898182a856e591ec6fbdfb783058e168d2691d1f8d594a2969cb6902085750e709a6ca18337970456e7ec90498cfe9b76ffc827e46fc2d8980557d0017954d
║  36f1860cc991513b3136a8e014939f84011ac6db5ed232a6322e732cbce9929c1b636e90a52aef8c5ab368ed67fd60ed2c35a201b9ab68573b4a3004590202ba
║  02af6db8b1f385746b5a632421aa23d7a368a54079ab9e498d06dbffdba4ed7b0af75f706fae6cc327d2e2bf64367b9bb29b16e2bf85362b074e6c59b6a0a08a
║  7e62e9441ddf2b6792054c63fbc0efea8e606e0dafe142c81b01999160bb36d62e7060e7217c5e195cd13258195011fc30e53b1c8f841f4c329a906fc6ffd631
║  c865040252f80f9b9b0e99ee3ff2527563e27499335eb39ce0895a5a1f86fb301c167f6e99b55e9489701d4d2d4993a97f4fb7ef639a87345aed8e2aa3713a96
║  84219dcb5c47bc4fd4b8a3bfce6275a8ace5406f43f9b0101fbb95cff8d2033db627ecccacb85072dc1b9e24cbca4e5657ef710722e7f0a201e2fcfbebd9f192
║  2c4cac348307c8b2f37cc44760a65aa4325dbbf110299ccb4f7a52be517600b5ce72c0108b6a0c24b35fc67899e596f73a5d8f4c70a4f5d2f0bd1b804e044d16
║  f225817aa4b2913521065345a36fb1c6a034b4c86e6f3f7737ef41a66ec209c90b6505493d7ab780cc09b05ed9012ab3623c3a7bbfe1cd132a191f011942b776
║  d2859d1d76ae643837c0846155e5c28426cab5501c9e1f90f89a9cff969b92420adbced16b11818984d2093f375b80d883e100677bf4f08e75abce2a44ce3fa8
║  a7b6f76db59de54379890f60ba86461402e7d314b352559205a1047033c905945a0ff1c2c73618b71898e456ca4195e1a5b33f2a92d255f65d47a87b874bd448
║  f3d057b4424145f60596ef6fe43f1251e91bf904f7cc6f670de8bf9b6d0d0ebdce0570ae9e480ca5e45bd39f58d0261a382202811f1b9699c82e78f10adf7001
║  4e2fac2b357df7edadf7469a67d4f37eb9f7ec07882d80e10b68ad134392bcf6b3e148d436a0f0df8c9bf283f21bb2d79fa9afb05c1391e340dafae214b0ceed
║  178e3bf106cee7fe08602f0af26ad2ade853d4de98be3c9eab490cb0b3275a6c4693a2f02d6fc7dc91425ed1d874c737c7b6f450fc1a65e0e9fcdf4d8dbcac77
║  8ee4a534c491fecaea30704e469b5bac5b0d64e2ce0ba307b8794000516e1a425763f0f0569ac41ade8137a9f548624aa24446f793274382a726ace45c2dc4c3
║  df4cfd2bdbe46f8d43859292fba9e53cbdf87d2f8fa9519d91a03143112c735fb779bc06a417d6dbebd785595d6c225864cfeff378e12d02f3da45c8d706e821
║  9412551a8c327b05e01bf002a6bcb4260ddc7a6191ed8106d895282c963f6308b33e6035beaac3ee938e49e6cd5ff30304d2afc65e2cf29864026dd29d6bcc95
║  c326a5c598a5c48b6f8944141b0ae81526f2f904f3e563367245e0013502d6d4bbacb38f29a0588d41ed639c0d35ba6cea8afc67ccf73ddedc2931a3de8129ac
║  b771ea211f8f4b4910e8d8771eded7c0db63ad17d5f7f91050a3a958565e6f9b25410667619a4394fb7ff3ad75635d731fd5cee08bb2abe492792c5d75a5b5f2
║  8ab129ca0f29d90d376fbc3685a982f2a9a28dc66b794b4d4175337ea1ce172fbc1413106de2d44db6c1524960b8071ee7dc4211808eaee5a46717c9ee9a630b
║  9eefeb84d7f5fb3c8003d5c6821ca9887fa14b9c01b08fd48b7ac97c02ba1cc87ea552a88b9fd4557ad8e9ff4017d6b98422b5652edc616a5b5235eb4ba757ee
║  c380b721d665a4867c2593e386b406550fefb06a065e898b321a6f91bb35fee0d25efb4ab1dbcb9cc0680b05d08af584323a870d3595fe231e4a432baba6c7c4
║  642fb2efa4eecb4994d54f18ab14a9581c8aad1145d67494ef407f2a2e8f8b98315fdfe8cae75a86dd26b86ec51275fd6eeae73f6ee436fa7cab02bf84592baf
║  9a23723cccdc0d8aac0d2b9884a25f0562c69ef32aeee02255d9359418822e8a3e26aafa7557bce42a41a20461135b83984e35538b158b3460a44746876c65e8
║  849e8621e0566e30cc0854e0f70ec7c4ff6ef16e25dcc6ad67d209ca6eb97a7cfb7a2228ac256efa6f16c5907578d575cf73bf5bb78afedd26831b07d204934b
║  0561cdfa94661fa211f8fd5e10d2c7a6c440545be28d1aeb085c6bdeb841554ffd1d6f10a39ba370c6d612426993a3d11fac987bac97bb4d7b659493176257b2
║  c549472a4f27422c01504d6cb022e3ffe3f1c50c0f9a7c676812ffe568fa7a4e6a1c1fc5fdce881065620f33b88f3a1ae503a7c8be46af8e26eee438b82f4ff4
║  e95e5df4e231c96c18bf0fe39c59ae9c641a55bc2b0ad9f4e8f2cb76dc33cac1cce97bcf90ea81d4dbdf866da8c99859c932d4cdddc30e21446cf0844b3600c2
║  b278faff3f3ec2d4611c13b0a5a21688b13e0a87585f988eaed814dd0f92b5d27567f270d93350f81c3cc125d3325c0a88f3f1ab17f2eb3ed351ab8ace953b96
║  0f8827cb27e03593772e9be0544a5f0365f07d974ad576617642240fd570354004ee1117b1db59f35fb703be02ca264e5d1d14936bbe9984dde33b057aa39e8e
║  e78f3e746fd6d9a1a3aa49ea2e50310f6fbf38495753ee836a0f45ebd2a77048a6837bd29945a074893f0afc214dd0e24b9bf4979cc39f3fa994f648f28821f8
║  2c94147dbacc2c0b99e486b7ece86dae6379f0dd89af6f20a4025ca41d5828e476264aeceef475a8778b5cfb786a130d5ebed2bd993bf694bfb8dbaf5dbcadf5
║  5f57904177c4dccc4cfa15409cd447b06d9a1aca924c595a9be44b9a809ddd8e8d22d6fa2b77bba339328cee67e32e39d17683619476a5fa08c03a6a7e60afc6
║  a0b702294e831e9b868badde3c43068a511cfe2322a49282386be79076b6ffd457db6521bcaa0eef59579fcfe4701b19ceb0beff9378f6734816539f148981c3
║  cad4a4ae52b23c793ec609dd2b1ae6cf75540fd467dc26524360fad13cdcbab8ce768fad48197f94586512cea67a03e45d7959b7ebd130dbcf307366654a5054
║  3ed735492981c125e76918ced405fa8ede6b0ac54fe0e58e9c72c7d408c1ee458ca73071cc868b75c8898145079ccd7f34cc1211a49d5a359ebac225029c1380
║  0d9e6f756552ebc8cf0c87795d1eb719e7a61b5ed3b8355530ee6aaf4a1df2904ef72dd36cea96052113e1e6f4f1d3a8b0970cc4f2fdab03df56d8f5d8a8e405
║  e48a4c94a56d051de3c6b2a579a3681d58e9dd33b03e2fda21e7ab5d1cab07cb9edfa77151551b89aa215b4a42170ad1531c5b3a444848a778b16d41f4f41e91
║  3c9f56cf30c5f623d14c19ab803cd1d79dc1168e1206873322dc8623e3488179b18eefcdc79e50b0cdac65f1ab7d0584327762ee2488dcfa6f68ee5eabfa5191
║  108e6eb59999cbe594079fdc1cc5da3f55260bf2d460535e6cee42753cc5a25eba1ad75d4f9bba987c3747883db8dc04bf33f09a40ef0eb1b599ddf889e4bc77
║  ebbb9b917bc73e179616c666217beb88c122a7ad8fc458e23c1bd01e40d745e1defed85456d05457358d2807219d41cb042a3463d8db00ff12b81e39c0667619
║  106f3f57e3f702af25d3d297f8e9efa6a6dd33de356ec474db5a104408308c64941f3c35b15a88bbeafc0a748ae717507f30a0e830feaf8b8793cb7624debfa7
║  4cd994a259e988655d5ae6c4cb3dd09fc0250415869a015f8b14b9425c03fa048c4ebac28eed8f0212336eb4a84d3de90adbd2eb1b0fb7c262595d56abc59f00
║  41a5cb9d6264c9eb85fe5d4e5ce64a49285f5d8621e9226b53b157f04aeb62930cab8085b10779cb75bc0dd95b6e85232ed2c622e6db6271e2f510856014da56
║  32cf48a59ce3cf8b66938bf4721face3dcfdacf383edd6dab494f1b3079aa120da5bdcef2650c7259f299533ae9a52f36175d05828922bb2bf8403220ff5efeb
║  f2a4f09afee901377ff7b0e0e12011013066f443858dc9606d1ca5da2a5b2c7a1c81aedbd867ba17d2cc87469703c8b2adaaa236bca5392895baaf7bb1631b52
║  b30c2146cfe4649da5502a77e28477838e02573a869ee187d23e4c2cfea0027308aef78cedddd2d02b52c5442c36d6c15c470d659c37d1961184e01bd076059c
║  75a1065dcde09c771e0424f846957136ebc61b2305063c4825bbc0c99e9f8ea3148391aedcc9830091de1973f3ad285e19d24a3344851922285b35d6d1ba2bc0
║  540ddd1718b2020671a2e51b88b68b60f3c57c1600e6b9994aa0428b4a599986ce9e6bebf2479e4fc5ebf91c5bcbba146c6b9b2aab93ad4e2884ff73e5b8cd7a
║  c013ed719bb9fa3a4db7d4348deba6ecf2afe21f3919bd4fd55b8da66e73e00d4927823629e7ff9a622b1be77a25ca8757b2d6a23d3bf7fa768a72b15c5ad14b
║  baded3389c9740862cc93efa4288bb192b96ece9764b3c184efc80514f81710fa82e25a1b90373dce038b73e575f115926f0bb2989362a08457c90a6a43144d7
║  4a6bdc5ec407377134d466a690b4dc4c2b0b927f905b8ba4584ecfce4d490bd96958cecdf4292e45c51ade5ab691b1eb52a6e1fc2016339e042e81f87811dc33
║  7b17631a8bb66bad02591de30e6dbc17dc10f50147fb55007f08e4844e18d2b51ceffa5d88006a1cd90fc107551c0c25385af3f1d2f299e16ab507cbac93103d
║  03353b6c7e91d9dcf1f73b40797e0448baf43f469ad91a2227438ea4d7eb383f585c757fa7cad3e9fd1d629d9fafd52844546e97c6e7fd000000000000000000
║  00000000000000000000000a0e12161e292f37
╚═══ 1 ═══╝
*)
