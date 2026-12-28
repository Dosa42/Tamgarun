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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0451cae58a3489d49525dbfffd2a35de390e962bb9e372f80ab4319852dd048de8e1f757a4e81d117a3ddecfb1117e08d97448a4258a9eb8c5dc82450b49f003
║
║  ed35c795858f03e25815674848d54be5157477c8adc1f6bffdab941510dc27327acf80f0e92e671df8b5f20e1a51b76c5ad3451552a870f50b12d0e3f264757e
║  e5cffc09631d7990a2b8c475163c56c114a45726e8efe2721cdc4a4382f3d09ea6b22776bd1dbe83df7218a5b083595937d537fb1c7deb9f05a8afec594ea010
║  540c9a6aefc255b40a0d0f281cecedcccb1f7ab180f4632f26d427bbd548b9671213254fb2547a27edcf82b7143f09ea93ba12f081bf5428ada7c23f287994f0
║  20d95954939bbc668b246b3e11676fa5283c0159a71328c9b7254d5ee9fdd78646be6e553f636b16f54883ce65864fb682acd94dc741cdc3584b9ce7f558d315
║  f761acfe76d2db11689b8778a5cfc7fd163de7ac5c9cf2c7519cb86b42020a2b559af3f44836215d86784697be0cc1fc891c5101cbd393e9fab4fd1148d56479
║  2863545e9a572bdb77422e7246d134563e9b84692870b98739eccbcfe2595bfa4b3f6615db593e5a82845aead1dbb25d9ed175d840b19abf567347153df4580e
║  f8bffc8b59458d9d3055eb27e2b8e72d0adb085aa97c585b5f45ff44268b45f082021b7b21fc0b14550102802a7c7640e438842d8d589c249bc42d055672f5d1
║  e0e40519e8e5a2641e557ef2aed4525f3a49f5c1f0f05eaf2960e821d88e93fe934dc9bf17018d3fd3bd9e5da34fce0f3b8876b19d9e0052a49dc2158beea156
║  e3c1ef8487fda8650cfcb3f666596fca4a00d7429e29682f7016b95ff7bc33cf7786474def2c4c1923bdc05a43f332a2d080ffef84d2b35deeb9ddfc5a1ea4fc
║  99d9718e9e306b46fd84ec2f00af6702278e5d8a967207ce557c66f1e10198e91cdb714e1fdc3a21070a1dbcf9cec395e8e05cda35dbd93b50bb862c86d73b68
║  8e87ababd2f1b484d2ebcf1ca41f1ea66c0a87f66fbfaf1c215ac12403acb42364655302115ad6c10a2bdd32f321a3eff743cc8ebde8a6b42e67d004a7fb7ddd
║  a0891eeeffae1fb02cb4ea7f78083a8889d8d5bb9da63da5209e76ed983e35b500bf7b89f5aa8bb2c40bb3da1ea31c3b31d4dd64fa5525f569eb3ad56dce2866
║  25d71d0a2f72baac8728d46b1043610a80b92af8bef455beebab51db064a7b99ea544f9067fb9996ce810e576c34e33a7d53d932a7e42efd8b16da46631d760c
║  2fd62d7bd2cc5a9cd77fe6dd118a975f32589a75a84945ef4f0e95cef554c391d8f4154e225140154ca3306d4002b171d2fa9e959f2d8b7b56e34661a0808496
║  ce0b45a0ae29c83978d482e7aff5b4a79b343b0a6ee07dbb6b488fb92166a518b636c6dd380a9b2448641f02526f920555ceee34ff56782562df5c9b0489fa78
║  bb71266fa8b2f1132487ed54e173a6a8169a1826b89bddbffa87cbfb65cac01dbc3b130847a6c7b3a4dec074ca4bbae71e8c447843c744834e4f1777320b0b1a
║  f0ed8f1c1b90db6c5f1763e754c8beb6b1db5e46644f0d7321ebdf36b2b24b3e360f4bd5b541067006c631024e1fb5166843e3bd0c98ae26da2a377132f4d6c3
║  f52812736cc77877515b9265882f8be3bc7effd4b07162e4c8b40223ead285f4e578cdd62e73f7aa73f39f234684ae17aaa8470a38953df1a145539138bd7376
║  762d8166c90274dba96f665e13816212155a0f5244ac14bcfb2c00d046b40691e90e9fa1fbde1e01f005a9dd9dea3a447900436be97b1296490fa303890e51c0
║  86d7da8e1a3d3b266b36c616bcfb13754ba507eafee8343963862de89b7e771b11a1237e7e290b683e69fe507107941cb25e171a887b65922f357d620bc9f9b5
║  6eee86e5f5d9783980f83d6b6b1901b797bcffb409ff9e790bbf2006ac0133f3532aeeb4a101e95b811ede5111ea8adfdc6654e51912c819cd3ca7fbabfb1fcd
║  b5174d4d7a2b8ea895f0dd9970dbd38a358f8ef41dc2f5e6d41554eb1ccd68d925f7861dd1a4f55b92fd02eed284d1dceabd4c8b1a79c8647efd072462fb8cbd
║  b4656b967031a22017fbe73f8ada5d3e203ba07574a2b345843a0e24e8f90f4cb340cb94f6575a5ea7eff6a7817e72d4080595efb14156f664e212b154356a56
║  4bda567eaee27fe4d35e9649814242f53682bd3caa9b3f8d33dd826f44b9b1d5a190ff804fee82d59981a129046dcecf154168183528fa35b712e48f1595b7fa
║  f5e175215fa8b77d9012fab62e5f564f7c0a0a09dcd955f5f09265a7239977b52f39549721544c7c262c2493e6eb12f400a3cbce4177908bdb62e6a3955337f6
║  791d334309de8a79eba3b873ddd24f78dd6438372a358c3870ba3fc0f3047140e14b30c37725ce8947fffa55052c3dd190554df64428a53ac3436e2a928e7d98
║  19e2fd16a736872a741a2b06a78ac810a3d08d8ea2c75ff674b2020ada1dc4bbac50add082183c2dafed2b86a7d7c8a6ee0b1d0b390e0586f70999e7adc169fd
║  d792a39177285c77510870029c6fb72943d9c282f956e710ccf110e567068f51ad6863569ffaf508d205b145a55e5a81e05541954e049441b8ea925b2cc273c5
║  9224bc413b950a1d673e784704fadf00897fc1de33827e16abdc0714282ae339a7992bda1eb9b5222bf994a731f8c287a91f5b7039cc3b4258339d81a590269f
║  b908a0bb898bebcc92e9e355b827b32fb6391102efffd7fa2eaa389ab951c4aa8071cd76379417ac0f4736b77a905ec2c1bc0b56ccf81040f319c28c8be1b66a
║  99a9fc9ed2ab6ec3bc8b6e9d4c0ba67b2909f2be2fb0b69facbe52e8491b89a2c010ad79aba33de1ee7d3ab697707d9c2501d4e23dd525e101c7555cb9428d64
║  6bef99d2be3b14c7c52daed1ee1e1dd3aa43458511959e1503f85eddb16131ca4e00cf939a50270407a9cccf97af95a4488501018509e32bd9c4b04a9a7407a0
║  049280e4a21107f1fac14d7482bce626ce7b490b9f41375cded1b9e17fbf757438d67b00e1c5a6e2cab96ce829955ffdd73cd20b1da9cbaddc0f77eda57f1921
║  b546e3c3e2f724cbd3091c4f9a342dbaa82d19e504e3cd671fcab6dcfec73f77b43e96eed4788ca7fe5dc23d411f26af728dc622cdade7831b945ab3b53dbf1f
║  849c62c392dd7b5981df64069314a22da5cfa5b89074097025be2a42023141e49b3e7acb3e2b4771625e6cc2a91b844f72360406232f6c1ef7a4b08bfeacfe77
║  0dd007171de255e1e562e5cd26e2b55ae9e4d1b402e1521b743cdbf260a651213d66bced7905df541a955953c743df76971d3cd3e6ca5717274dce99d2402f66
║  f70440f24f40fffb2df68ea9cc503fe2f347929ed0f63493b8a70a708e751e328bef945f61fe8a5113afefcf2f5a4240f46b0bce47096d87a6c0b953d57aa6b3
║  c8a8c73d85f3ef0d6fbb58b9f4dcf8df5041f3bc70de1ac872eada9eaf6bdb0a7f1b375daa03dc5342e98e9ef59ef903655e7da1295c8a53d6b201ea5d657955
║  40308a360c894d889e2435e6adf156a58d4ee1fc3b118f4a996ce9f0e8be9b398db0e3aa95c2a0100d34143f62ad9624e865aa564855b8888a39afd5de6e3bea
║  0ff93af613512ef039652fd61aa5bf955c56ce53d4a3d42297d2880735a1df5b188365d1207a24063249966f86ad33ff76cd4332620749514a1847760f53a91e
║  6fc5c936cae73e86c2460151a54c558bc078d611bd289d5c99ff807616663057c9bb38d11091c35197eb3fa5cf869e9dfab5b5b6a90dfbcbf6f1d9e6146712d9
║  1f368c6cdc578b1d558cfedcca838402b152f460b58a95311b5b9ef4a230b2d1c19856a9addd473ec477ac04a215b2afc4f7caca3859ab1dc78c85cd266b3fba
║  49a9150f16cc23f1a70c7928e9b1556260216d2a08877cd86006970a6c0e7cf891d77389f261a1ef58598fdd529b1ab17bac56766f31c80ecd040b72bee94cd7
║  2216a9f0ac095d000d595170f5284359f6f410b96f25e9234bf70b14c8a73cab57d2367af9a89554684f2c953d21cdbfe4ca288efa82acf8404c286a0edcb929
║  fc5a0f858b84772912a8516337c85e7891480dbf2faeebdbf418e255155174575624267cbdffc9492409a3f318d1ff8d8a72e9f0c17988a6eeb592dc0c7993fc
║  e68fecf249a9f3ba08b660cd247391fc54bb90f4600fb0de5805f7666d64630a7863de51a915891beabc4f9450cc2da647bf0df001a1e89d4c1376ecb512c017
║  a4d21608ef7682937b8a10200f6456ba599f36163c1a6fc925a7532166fb27f1017ce0858a502d71aad3555d4197ae1eefc5ead2a31e9fab76114c092be37e77
║  6f361f8eeef21b14718499c4722d3020b6b0a713897831852a4f508f22bfbb5e2e48e299783067c049f835473c026541127546f300753ec87ce798b037b18fa9
║  3e1c1b83d582fb10312e5286061977327ebbb229be7dc0d7c82910bc277b730a90eb631f3e7d7c130166497ab50091e1e5b3b4f30c81e0c6c26c78b16aac4b7b
║  1127dc5a0e75e1849e6885605a33a4f6510c0944634df28cfcb52cd0e10420e2b7b6dadf85db5bfbac9907d63a6461b68517be11cd0d852b953d22d8c54bcbba
║  3cf6a191c1560947aa15a950b9b150ab320435b6363e2b2fe14829ff977eb711d14cb8d5954532e86f383877ad41196161c7a060e2270501ad011ad31a116d6f
║  6e8e2461c1b54851a8a731c252f9a5bbf006a47c96820a583f6a91051507b78a92ba8c69369c67ef19eaea12cb5d2bfad0af89191d97f1e29fe82a07108a6eb1
║  3af17ad36951e0077ba2447034894df1a7ecc1cd69671eb95db30ede240e307c76277a3995066efa7b80549ed013af7adfed3896dfac5448ed6eca8e68dc15b9
║  a1f1932b6647ef98714b71b6e108f5daa79bad1161e61292dcb6ba396fbf8d87b7360fa7db58a713dff6fcacdfad74e3a1af21a0eb1715d64fbf995daec719ab
║  98bb56a1c7915dde566e14a9ff0ef5effb1e42c23919482f6b0021d0a6dea5095fe5f0ca27b2afdbf58f08ae4feb566130dc2c79899e03412ee7f56ef4c69525
║  1f6685f713ce4137de5d5314cd97873efe86437f5fbc0953dc6c748ef02ecf2c2a12f1facfbcd710e1137c102342634289b752e69fc93ec6c98477cbb819ddff
║  3b3d2dfd1f827be7bb8d5d73527447e36e89c1a842c94eb24695da0df410d58a8f8deff491ea9cfccdbe126a51e8787e37f1a690e189ce48e34657c9308b3298
║  29d6a0d62152b804e4c78bb727e49ce9b04e398da3441d4e461e70e3fb46a4d56f67ed643a34c4a00eee851d4174c0143e0811927b4e723eba854fc4a493524d
║  bfeb3a75fc6a54e8e59a19bdf70b41f77b9e037a32c511f8bcadea6029cdf2b61111dc50c5b30845ed4c77b27f9db77b5f8d09926a2d86af598a1c542485f987
║  0e67f08f652471ff2034858faa33d0a207a0f2e78fa38e60b94008a272f2225011b92ea8a848d78e05120da749368fd4a706faf30080148f8b10a4192e8fcd23
║  435328c88c3366dffd0475a9ab9ed358a39aac438e418c96839759fd8ce691b2c6420d11dccb4ef36f9d67fc07ed795e6a43697d05a5a4c9367063b08da12915
║  20d7d2ccad5b1588d88b1dbe92d5a1c86d5ef6f3de6836d17234b780b26147c4df4e3257136e2501dc870fa426d3e03d3e4bc01b8002710a98cae12f3405a04c
║  ba0cb614c6727310678dab13f4ac7d710760764c2bff346c9343a01af036175217220bbc400eccc1e0fbbca66a2c864c266580e440da036f9bafd862859e9a04
║  4e916d36ecd3f3c228067e4ab9b138aed150727f270cece33cfb2b989928fe07ac464f5032c27910c58253df553b1220164f1d46f408db8dffae4b4e688f3010
║  7f01f4f16414ebf31e1b57ab8af37b0c86a4b34c687f25df42a82a47507bfa375d48693d44b91a8e478cfbf7b8cf530714e20f427c259b1faf4ff37fb43d2066
║  08070e666c1ca46c83ca74743ab4a3dfb25ef837c8cc597d334bdea38f85fa977b7a2d3865226fd4b67487a171411eabecf2357500602810a6403bd93613f742
║  10bc38495f29b4b277ffb1f674b59e556a7089858ecb622d1bb25c25b6b81cb31d3bc9715bf41302ca14eeb98deead0b9d00cc3e1fecd328a28fe677ffcddaf1
║  e1105c2cd3aef1e889a5a6d3f2e94e4f545d900dc9c560382db5c5d068f22cc93e0910c832ffb268f89090fa84ffae0b7950268ec8dd60421ca7a4832368a0d4
║  98ef3c3334a5fed6b9c561e8f82e308e8061791a26d86a376a7909133589f178e967ff4b9e6f12dfcd3e641e8a6e03c8d6bc4028ecc9e65a63673e3b824f5d48
║  5024b21b43d948c44ab1cd57b04a9a2ad4b5b5699f22ba8605515b19d1540e2c96c4bc2716b22c581720b6cd4e52de33b212362df4ec6feab8ac21e53b746610
║  3377355b0b70d18ffc4b5ca5d092b72114e8c9c2b83f91c38bdc1fe36666e4abb5ed823f0cd26e76e18f8884589b41ddf5f13e35a8c6afa272349d8e5fa66d01
║  151b5c68cd40445b7d898ba0cd010350737ce8ed042f5da4abc9091d53b7f8191a1f4a727c7e81cb4f7689a9c0e31035b0b8e300000000000000000000000000
║  0000000000000000000000050d141a1f282e33
╚═══ 1 ═══╝
*)
