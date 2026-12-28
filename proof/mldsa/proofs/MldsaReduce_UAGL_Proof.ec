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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ae09ce00646cdac959083b3b4491b36442379ffcc9166400303479d7ba4dc5042199c01b6e5826f2d1b1ed8e75250d4dd70c1081990bc5a4b0f3b5673f059203
║
║  e5e856d29b17c4a374737e0d3869a5e28003ed29efae9c4a504bce90eb14276efdf1159a1a47e9a5553b5b40de933f95f1d5946ec7e4b1fda2d48b89def12700
║  a8c2b062016126bb7706b790dff1eb655906014830a748c0189794de1fd7cf983894779795fa98fca9be022bfcc8fb74bfefe10c10a864789d97bc3638d57d3c
║  fa2d65741569774c613c85f7531bd22af2a25f7643eddb9eb8323f9fde46c4a5276281a6c6b3fdb4bd09175424d46ed42f7c724b9c431783670db19802413273
║  e5ebd863cf8a4592d78e30196c5d5c9b7fab99670ce8f4dbaf1c9d439b5dc4424d7bfba64590e57bdbe2881fc7476e498e34b60cc5bf7d549f0f86dbd240428f
║  b6a6e2750f9afd85e7c2b8e79a43122b6d247eb9d4b23655e63e9ac33d5204fd4dea1b4bbd9ed68a89ce744b75dff5e9b7ed43a2ad180dd547c5bc04e651d449
║  be4975775d2bbd09681e49a505fe3b89efb7a613176f4c19f2fde69e96a59f3ee4a2a447e21e3e6289ea9bab2c4235373b3fa4463224d043f9809d4cf2edb3f4
║  c64ca62d6742250bab997433c82ad80b12b452ad36013bbaf9f98076c43bbb391c9406be4ad572a741a9f7ed117cddadd23c2770ea5a348b9e323bb2d7882d49
║  98c896773e159638c2ba31517a387856ebe4c4d53d4a5139576c0d6ddbd9f93c6b0817e965a5be066b3ce4ff751b10ac7f04526995bb4b276b34c3035df9b7f6
║  767489b878ea85264bf0f3ed04431029240d334332d117f6e771f7ee531d78cd50dbc308baa182ac30faf85c7b8f5631357f2d522e53ea7cd763b9e13971f835
║  e21fe3daee2360f08066004594496f4d0a7ee1c83a2871f2dd4e9814d700c8fd04b7ab0da0aa2122c6a2d7356f308741729f9f59fa7f4a112b7216516ca9df7c
║  418ab434692df3991b90ae34f681d50f202a90b5586f05c96b0123467278d8e84083061c294781baddc505bd5906e206bff5348ff776d3fb149305208b8078f2
║  8d61c052373727cd7d1d5627475217cda0e272becda39f6de190fad3d3029ba0d3d34ae18e77c6c93b93aec0722430da14b81da54c8dc50c6454ba1264227be3
║  c0bf8e78abbe6e1a7bd93c5abb545e23c71b8020e7e95391f0406f4394cd11fd69b273130c9212d35d8abcf543c241fc5766ad2b8d47e19328e0235d1dfdaf17
║  e0b5fe87ddb7a71d3a137c8145a1f92a4da52d0ce0a014f7174b655d5eff6fedc4652ec11738b79883aee3fa22088eac4583bd3225e40bbc058765db8bd0b14a
║  b6e6de17eda9ec4dd8f1b58751d61aeeef3bccdf7852b01f6c6f8f3bf330e5368998436c105c49cb48e64b55d09f7d5e7cc90d63a1d1c40310561f77d7237afe
║  9df9ebd510380f15d0d91da3852c5865cbe4b8609b174843ba69cdcf52a579a7a4bfe8efbe5422676bacfab2e011e7314b651394343cb8cc616f2e8055e5cc06
║  d6de6b5119417fcf0a278a3df46e2bb7dac0cfc14c28fca96df8aa98bb651b6d10fa4548ff86fba1a20415ff5b0b09f7e632dfdcaeb9190ac5ffc9fd04c3617c
║  3a7d76c2049cea54c110f4b60ded9b5bef1b2f40af42944f9948909b5dd4b3560b508cd5c443096ed424ac7eafa03986fab37aa2f5c4a09fe73ce42c5007d52f
║  63b609e95447f4c92392cd23acc1112abca474f02ac2ba8b9d8139d340507c816143e175c9c5144f1b25341149e033adf9b8efabc8cbd00b59d0e54235c46716
║  295e956cf9986c81fa19e8bcd428b9ce8fff665ad867180ac91d0bdc260c049f9d1c4be0d9d6f7b17e1f08b8a6875f509282722ab4583a9e967ebce4886d08e1
║  c6acba24eab6125c3318f59ca02851704f7b43c5adc63142f80f70032acbfc291c7112d742078988286d13ba846ee5a78f68c8134c7faed9aa849167a5eefae7
║  093991b142e26513c80cd7aba62fc85d5dddc323fb3f63193cdbb3a666e6c0683e15648b37e03942521c32ae5267d5ed231e959fddb80e22572aee64d94b0bd3
║  f3781ee5dbd0c293ecb6542ac4f49aad495f48447513d739db678e86aefc25feae3ab2b1d4cce792f666dfb617b0a5b90bba1b5a86538de9b53aec3c10f557e3
║  6b47b13b60c843209351c1dcbd4c42ab719e2e5e2d05b1843076c80f99f696e9b6dc723af165591d563c1cef4aace736c3cb09cb6332dc8494304229fdf99aed
║  f7bf048ca53aed3331ed6ebcac5d760e04f1a691b66e6e309aa08b05685ed105eda21591e3568ed8c207dc25963ed92434910e93e1e74a69c89a8c4882ff5cce
║  1aad217336f100809e4b47fe092014ae50d08949065cedf77b13bd713d2db6e5875dad45a9fc118464e8d47398a063dea9499cf44606973be2d67e77221d3a2e
║  e66d6a3a24c42e2db2e3eb9e1a0b198bb7520a5e06b5d684191b189013627b5494185c0ebfc98541c334942eea21da55031f2a5b353be3264e39cabf8aa81e1c
║  c4bb1dadb8f813327d322446366d59dc0d5b4d97d401c4338f16f5c7b3e6963269466d1bf4bd7c8480e0edf972c99911c8ebd84442af5bdb524a099db637173c
║  482ca210182a802969409ec3672b11dd895fddf867ac1813c9f2e5cbc24191dfeec6852a0cb6897d44fbd5550f9a3e4254f600f198e69e42fe35b3d25c14f781
║  60f5aabec88a03a91a57752aafcbbf4fb1d53b97f047e2b0d79b76d250d4beb72bd6612ba23ae6c3cad7fe0d6c681b40bda254ccfa2c4dd9df7b3d0fe6bc4ee6
║  ba67da9a7d23632e93de43ec9c65dbdce42ce10d9ac30f3a04d3087c079598030a02933124f38e35de99a62369406e1ae48edb6a31df72d070b513eb25329d13
║  ca3beb49f93d79e83f4628b69b7c70bc05fd54a5fef5258735db447723dd994e62995f64e5152f01283cf20f32d691f4fbddf87b7e894568b6f951182e2ce7e4
║  0c07b0ecb68ceb2f51a060ff6281a869115715b39709fa711e0634b8f8f68c8ffc8c4a9fad6724e83f8ab30a8006fc1fb2c9e50758efc5f1a015953b5d060439
║  cfd7f215ef2babd0e3bf406346358c755d565ad39e48ecd53fdfcd523ba16afce7ba7eda55a5b026cdf0a68edac18dadca55f5af9758ae4f35e70013d9691b73
║  706472c272d562dbe90f342a5d4c14303e7e69d50d7cfe2fa10b7225520403253f37350cd0ae5a8ccae1eb618317f00ea53d12c9f446dc2f428156fe07144e23
║  a53db445360f21318c4dd24634e7c4dbfa312b789036b2b4646d9f7d4b3b13c3e47906ba7b1b910e253a2610782de33d2ce010d2b8478b7c909bf058de5ad73f
║  e95c17c242362ffc856b7dedc39a34cda4a02e075a34a445a93101e6b52a0a08728c2209350629758a29df3b34b6c16bdb9c1d2096038f626e5a983badf2042f
║  b5decc82cca22de265e1f3aaccbf9aa38db07395bc49db60570034067c25b89e47205d7668719b4a5cc4c6be2d5a0c34380f6f70418939c01952d95dbc22c004
║  59521967e9b7c71c696a0893a54c422b86c65e2e30bd2bb0410d34e9ebb6e5f9ac6ebd61e0c82e22f7974a455f7ce9305cc4b024829f0131bb6d4a6c5846cc7d
║  e71ef87e46715eb3f2c6347e0577bd43bc8703546486776e89a43ec7138dabf468af2bc5e4c515a6e29ee0e33a50b216bb41b90a98f01443a1573aa986d425ec
║  c15fc7aefc5e6ef731b9b5ad21aa64e8adbb51309c3866fa40873eb1c0419abfb3a83f535de54ac883ecc9a64b9211649c4107011960a871dad94c3eb1b07407
║  c6e8ad9106576ed341c70888db7ae267102a644ba23bc31759bdd2cb1d0e5cf21ede864e7e2b10c0b8eb8eefef67c6cd7421ad0e7441557ffa6e5ed1e09c6de9
║  4b51674a0035442aeec0a727bc35d741e29644d8abf0faa8f7ad5f2aed65d735d805b9ed54119d31ded36a86e1419e5f2a3bcb530249fbcd9ad13776c5ecc1c2
║  b9771210f77b390467662ce1865caba8ebd13cdba3051dfbdacbdd188c0088fc075737ad635403b99b5982ca72c5a475a20952c280bdcb391107444c9abbf26c
║  033f694813c2711cbd7ee35e84a1e8fb74d11a9adb0bea1f0730b47e7f636b55e83d7fb320b90f50ad8fb369e53d9def5b11a3d603a1a8bb5dd20f53057bba7a
║  3fc4c49d2c8af2732be9c034a88efbfecd77a7082dd687de29b96d0e70ac79b6001172f5a592e764d8cbe40883221ad9fa552f4842541c5d190ee2fbb760cb26
║  3bea7a6ccb41dd4a81390a3124786fe430931cac90b9fa87af49d536a055966988e5bbbe636cef377490543033ee53b3e45abf785be02bce3e633f1775e9d79c
║  4b2e2f87cc74399cb4a4957f256c5cba061ad80ecafd0a6a3f5a57e8c67c7b78250fe813edeec6b00c637c1ca49f690754c3685e5d298e2ce81ea8c631c37ac2
║  bd02297cd04846efa089a211b119defeaa706ef0d57ec2cfa7d016547a87d5d1668e567ad2a250e065b4b3ee7903c87cc91a8644efa566ffcd6f9747ae018ade
║  2d0d6d30c3d39e5824d41ec9e61994c74658aad31ec4ed46945f978e8e3afda13421bb1d1bdcfd145f93fd3e82e7ffecd07fcdd466ea3984483e3dd862833eec
║  230091466888cf4182fc935cd97a103b9b4ada28e5f00a5f2bc8cac0163b1e3c4fcd914332c7edfab395e480fc75064af982d6831d8e641537b36529000db50a
║  cfe2f97bf7478487698f75169866310f7c8e8ec3c78514339e19538a65ee3db33b8219936e37c5113fdaba6b8d34578e4394165747ac44eb396c861209789b77
║  cfc0eca8e186aaea91a2f3fcd44da86b7e21b9b3ad84a96a85fcceed98afd5fa7fdd30744506a7ce1100eed81e1a008b3f41110d179f03f163c59fdb80114001
║  576b8f052289220ebf0195a6a5c73365ebff50e78aa58896a5979c9a60cf9ee387f39c10d4319e3a1ce36b293731d91e364d7f68fdafd96b31df7d88256e7b09
║  52360e0c776ee530843c81420e61308f057d547c41d4863bce1feaa9d65983d499b76eeb29799c22a36a0628e02b629467b74033c2d83131c39feed078aac53c
║  3bce6c499e8c2c9b3f81a085e6af8aded3c6e118e3af2c5a16a75b2679e6bbcb1832aeae2ee6fb3e756ad4ba09355c61bc034a72a68bad8aef875bf58d4d235c
║  c53990318e60c416700d9b51bd9e8e1fed7329b33b2ae9d855a0905639441e52b25813075a029cfd636ffab9948bb6c9014973658d6fb14c0b28a26faa4cf737
║  d8943aa407d551f4a63bd04ebb0ff5eb08fef805c27cdfe812e37f3e854a8baab1352e7fdd1f840d616f26935d49dd65c4e9954a0d7dbfc17686a4f1a0fd9cdf
║  563582a77cdb9cc3c02150f88475518e0a09065ec8042b299ad5580af085d0c9ea54536f0f53da1c125b84e25f56fa1b90b5303b11fdafb3352a638b12e76f38
║  6829460062016a6e07da2c41974b2bcb147ecaa2944315bc64d6d2ef6bff483fede4eb4c80b4efbfbafc0b92d75c55e25cbbfdc322395ec531876206249c3dc8
║  f1c073015f55be480302e9230927d4056adbd071aec3fbe342d0315bf2719f0c827e82c2aea2e835d9940cc0a13c2a84c09064db631accacb9a1a8093585cd0a
║  29c661d738981c9b1993e596947a93e860ccaafd4a20bbdf28c525b458661b176349b2c9785d9bb63cadaa70d6790a78fc3e3f384585585356a300f2ceff32ef
║  4ebaac202e66eb5f77bc8879ddb0cd8858e8f295151823080856a003bebf4465b522975fffca7d870b9fc8b476fc562a0b60de698f2c4cf88dd4657699fadc88
║  74215f983295ecb2bd1a598e63a1ea68173c554864ee6f7cb478420dd8b926e55060046f8a8018c2f6a0d622248f8d6b6a4cc155ef2611dfe5415835f3d7b8f3
║  5184474be9c569c043d94434be57baf178bc80e1ccc21eda9ef7c1b815025de4510db35969e18118981bb55a83153f3932ae35561be6382e0add67587979b61d
║  97ea1518fbd9ec3a85a34b79a6f58a1e7f9d6d267d0c0f63835127c05e316d83759c884b6b2488513caa5f64d558380df5fb14eda2433a2b8db6d3bd95b1b197
║  fe720ca8604c55ce7b38648abb2bedc1511d8674f979eff1a4b928bacfd7704a16617f673c1aff6cd925e142f0fda1799ce6db609cbfcfcc5669e9b8615c74e5
║  5809d63852433c82d8c1fd70b62c47e563b917ce8151ef3e7f97552fd33152d28cf1ab127e4066748d74fcda61e35f593dcccef5087cc722e8d9323367477c57
║  45e51c22dbb2a588ee4ec3651bd57cc76c8a704df3f6ec111f3530eed20474ff90e653c34775c1f423a4e25e5e81a53e952c1740f2832804df75d4c97871830e
║  7add6de86c530648b6c02ae565eba188411a3de90fbec0a64459526debee07a762b1d3db89af3a7b2caa684e224a89e6f021aaa1422ada200683a3a0d8fa7eca
║  0afb577dab124318574d4c542c00c0edeabd6a589cbce7832667dd089ca7e289daa117a1321837499f53d077f0fd78220d92e1686651bd2e7800acb3c32815ba
║  7d050e20427887888d91969f2b7074849ba5e5fd147dddf7142e3e464eafb0becdd3fe76acca304b4facbcc3c93e000000000000000000000000000000000000
║  0000000000000000000000010c141823262d2e
╚═══ 1 ═══╝
*)
