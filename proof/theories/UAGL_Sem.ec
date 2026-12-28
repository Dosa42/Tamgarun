(*
UAGL ─ UAGL_Sem.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Meaning of the UAGL operators used by the extracted code: each operator is
   the AArch64 instruction that the assembler (Rust lane) emits for it.
   Scalars are held in 8-byte stack slots and computed in X registers, so all
   of them are W64 here.  A slot is written with STR Xt; U32, U64 and INT64
   scalars are read with LDR Xt, INT32 and S32 scalars with LDRSW Xt. *)
require import AllCore IntDiv.
from Jasmin require import JWord JMemory.

(* ADD / SUB / MUL Xd, Xn, Xm : arithmetic modulo 2^64 *)
op u_add (a b : W64.t) : W64.t = a + b.
op u_sub (a b : W64.t) : W64.t = a - b.
op u_mul (a b : W64.t) : W64.t = a * b.

(* `%` : UDIV Xq, Xa, Xb ; MSUB Xr, Xq, Xb, Xa.
   UDIV by zero gives 0 on AArch64, so the remainder is then a. *)
op u_mod (a b : W64.t) : W64.t =
  if b = W64.zero then a else W64.of_int (to_uint a %% to_uint b).

(* `/` UDIV Xd, Xn, Xm: unsigned quotient, 0 for a zero divisor *)
op u_div (a b : W64.t) : W64.t = W64.of_int (to_uint a %/ to_uint b).

(* `^` EOR, `&` AND, `|` ORR, `~` MVN *)
op u_xor (a b : W64.t) : W64.t = a +^ b.
op u_and (a b : W64.t) : W64.t = andw a b.
op u_or  (a b : W64.t) : W64.t = orw a b.
op u_not (a : W64.t) : W64.t = invw a.

(* `<<` LSL Xd, Xn, Xm and `>>` LSR Xd, Xn, Xm (register forms LSLV/LSRV):
   the shift amount is taken modulo 64. *)
op u_shl (a n : W64.t) : W64.t = a `<<<` (to_uint n %% 64).
op u_shr (a n : W64.t) : W64.t = a `>>>` (to_uint n %% 64).

(* `<` in a loop condition: CMP Xa, Xb ; B.GE exit  (signed comparison) *)
op u_lt (a b : W64.t) : bool = to_sint a < to_sint b.

(* LDR Wt, [...] of a U32 table element: zero-extended into Xt *)
op u_zext32 (w : W32.t) : W64.t = W64.of_int (W32.to_uint w).

(* Element address of a U64 array field at offset 0 of a struct pointer:
   LDR/STR Xt, [Xbase, Xidx, LSL #3]  =  base + (idx << 3) modulo 2^64 *)
op u_addr64 (base idx : W64.t) : address = to_uint (base + (idx `<<<` 3)).

(* `>>` on a signed (INT) operand: ASR Xd, Xn, Xm (register form): the
   signed value divided by 2^(n mod 64), rounded toward minus infinity. *)
op u_sar (a n : W64.t) : W64.t = W64.of_int (to_sint a %/ 2 ^ (to_uint n %% 64)).

(* `>` in a loop condition: CMP Xa, Xb ; B.LE exit  (signed comparison) *)
op u_gt (a b : W64.t) : bool = to_sint b < to_sint a.

(* `>=` in a loop condition: CMP Xa, Xb ; B.LT exit  (signed comparison) *)
op u_ge (a b : W64.t) : bool = to_sint b <= to_sint a.

(* `<=` in a condition: CMP Xa, Xb ; B.GT else  (signed comparison) *)
op u_le (a b : W64.t) : bool = to_sint a <= to_sint b.

(* `e == e` in a condition: CMP Xa, Xb ; B.NE else *)
op u_eq (a b : W64.t) : bool = a = b.

(* `e != 0` in a condition: CBZ Xt, else  (the block runs when Xt is not 0) *)
op u_nez (a : W64.t) : bool = a <> W64.zero.

(* INT32 element read: LDRSW Xt, [...]  (sign-extended into Xt) *)
op u_sext32 (w : W32.t) : W64.t = W64.of_int (W32.to_sint w).

(* INT32 element write: STR Wt, [...]  (the low 32 bits of Xt) *)
op u_trunc32 (w : W64.t) : W32.t = W32.of_int (W64.to_uint w).

(* INT32 or S32 scalar read: LDRSW Xt, [X29, #o] from the 8-byte slot v *)
op u_ldrsw (v : W64.t) : W64.t = u_sext32 (u_trunc32 v).

(* `*` on two INT32 or two U32 operands: SMULL / UMULL Xd, Wn, Wm, the product
   of the low 32 bits of the operands, read as signed / unsigned *)
op u_smull (a b : W64.t) : W64.t =
  W64.of_int (W32.to_sint (u_trunc32 a) * W32.to_sint (u_trunc32 b)).
op u_umull (a b : W64.t) : W64.t =
  W64.of_int (W32.to_uint (u_trunc32 a) * W32.to_uint (u_trunc32 b)).

(* `-e`: NEG Xd, Xm *)
op u_neg (a : W64.t) : W64.t = - a.

(* Element address of an INT32 array behind a pointer:
   LDRSW/STR Wt, [Xbase, Xidx, LSL #2]  =  base + (idx << 2) modulo 2^64 *)
op u_addr32 (base idx : W64.t) : address = to_uint (base + (idx `<<<` 2)).

(* `&a[e]` for an INT32 array: ADD Xd, Xbase, Xidx, LSL #2 *)
op u_lea32 (base idx : W64.t) : W64.t = base + (idx `<<<` 2).

(* `&p ─ △ v[e]` and `p ─ △ v[e]` for an array of structs of 2^s bytes, as an
   argument: ADD Xd, Xp, Xidx, LSL #s *)
op u_leas (base idx : W64.t) (s : int) : W64.t = base + (idx `<<<` s).

(* U8 element behind a pointer: LDRB Wt (zero-extended), STRB Wt (low 8 bits),
   both at [Xbase, Xidx]; `&a[e]` is ADD Xd, Xbase, Xidx *)
op u_zext8 (w : W8.t) : W64.t = W64.of_int (W8.to_uint w).
op u_trunc8 (w : W64.t) : W8.t = W8.of_int (W64.to_uint w).
op u_addr8 (base idx : W64.t) : address = to_uint (base + idx).
op u_lea8 (base idx : W64.t) : W64.t = base + idx.

(* Locals whose address is taken live in the stack frame.  A function with a
   frame of F bytes runs STP X29, X30, [SP, #-16]! ; SUB SP, SP, #F ; MOV X29, SP:
   its frame starts at sp - 16 - F; local at offset o: ADD Xd, X29, #o *)
module UStack = {
  var v_sp : W64.t
}.
op u_frame (fp : W64.t) (o : int) : W64.t = fp + W64.of_int o.

(* Field at offset o of the struct at p: ADD Xd, Xp, #o.  A U32 field is read
   with LDR Wt, [Xd] and written with STR Wt, [Xd] *)
op u_fld (p : W64.t) (o : int) : W64.t = p + W64.of_int o.

(* n zero bytes at p (STP XZR, XZR), n bytes copied upwards from s to d
   (LDRB W9, [X1], #1 ; STRB W9, [X0], #1), n bytes v at p (STRB W9, [X0], #1) *)
op u_zero (m : global_mem_t) (p n : int) : global_mem_t =
  iteri n (fun i m => storeW8 m (p + i) W8.zero) m.
op u_memcpy (m : global_mem_t) (d s n : int) : global_mem_t =
  iteri n (fun i m => storeW8 m (d + i) (loadW8 m (s + i))) m.
op u_memset (m : global_mem_t) (p : int) (v : W8.t) (n : int) : global_mem_t =
  iteri n (fun i m => storeW8 m (p + i) v) m.

(* Ghost flag: every array index and memory offset of the extracted code is
   checked against its bound; the flag stays true only if all were in bounds. *)
module UGhost = {
  var safe : bool
}.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ UAGL_Sem.ec ◇
║  kapsam ─ 5965 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0193084a541f41c137df460b323805075ee9de01d17ce057064ee5b7faa87555754f45e12ea0a4d978bc5d01ac67c51f9491aa921625e41cdc0d465d3a1fb906
║
║  89329eabeba6bb13410176629f5b996d3c7e93d56b33edb80ee7bcbdb9acf6e172d1fa5087f732b81f0f9b7f6d4753cdd47d6adccbe9e0cb2fa5f5d63d258cd9
║  63832474702253c31fb871e6006d068626a9fd35362301ca95c038f17c2837848e9763325a44aaa53a477e33f631d3b1f131e84c4a407bd1d229162b15015068
║  a73e56da8211f5d77bb09d1665bce8dc739b64025cf9111d98ed5f054d7d6a1f965f6559488f99496505dc515f6a677a85c345c0235e316a7451e78e6b8f6951
║  95ee2e2f6b74210752af20c4c23a6e1f7183223070df5d8d395c25be0746e3618d413ebce4177c327c2908d8b753ee0b9de1bcf57d71c5f0a9a77962ea5790f7
║  d7a2206097fadb334883970220218720034f8223b49a0984cdd65f2b68651bad129a558110dd357e3caa60d4b9f0d6f46ec8bbaf817f64d78a439e8c7d574ff0
║  cf7bd5dc1936714b2c5d240c8609ca4195e12646325a86c33bc5230ab7dd70fc556550dd9c818416c7195b91d85f464eedc25370289eaffe450b9a15362c18bf
║  d2db2182e1b1e3f5ee99691e1477b43fa0092f3364abfc0c336d7f61f3db7ec985d0dca4a1a22d852f5e7061dacf0d2e16939dc523aea5eaec1583eb92c971d2
║  8459cbcc14c07402c3a21812a36287bd953c387d0303e5c17df30c67b04f77772c1344a900d601be6ad9cd5a11061437f38961bfaaf358313a28833be6bf5253
║  2a255ea2d533aa5d0be730e34eff057dcac2e0e848853ba1241fe56024ee8fe78d3bd953a1157b47a56eea4228665864745970554f73fdd8938afa56cd1ed307
║  94b791af1fc423593e691bc8399cdf0e880be61e36d13b497ce5235c4ad26167b104286c12a9b5f02363ee0a0337e2fff9b59e9b1453ac08b07cd5428eb8769d
║  c580f5ce34a7667d194e1dc001625719337e9c8e06f69f7d92fa7baa43342b8a1944146e09619a486ece6f711bba516f079e5226e4c5a4ced5f5b702300e8fef
║  2e2b8a58ee8eb81633fd8c42be1f2f6b7d418722ab0831ad42f2fcf29106f335f14b58407aa16b69e2142d6cc075f798442a186e745d197f55a310502dc93e42
║  ead53cae55e183965865efc9b26d5aff2faa35278e5dde5e69818ff8701e6d3324c7f74652d3df609167177f042324ae5216756aa0c03696b14c92a40e362ece
║  c2b54d072046bbf4290345d70b4a4e59c037e6377401ca95e727551ce8f454ed5155df1b7afdb5d72e681c5d8379c5995e674162790c6664a1ec0a15ae10ae07
║  6239027ad7198308cca9187e198c5412497db5b6923cd2fc01315854db8294b956cbb780584283e9611e443b3fb3c3fb50508896a9eec96b8907b0b7d4bb8aae
║  0d1b64b1f78fc70c7c0b871ef670e78514355bdc28611b08d356c72cd1d5dd2fec7c61b491514dd837ba44e5002652f80b6529e934b3b7a4dd31dd2684a7f623
║  f5fe32a90484960ef9ddbacd115c1e4e2c5c7ba67a8655eb467862b1ebc7ec7b90a9b3a345c9ad1d065ae243106f485b304fc0defd35989bc4ef806706bc1db3
║  5a4d67f66d41241e219bbe7bf524b3a81995a8049de49bdf7278a44aab681b03e252bc9de3cd4c4b32c8fcf38999245dedd045d85ed6fcda6189b785f1fe5844
║  2b4938dd2130385661d388deeb4a24b97d9ca932bcb94aa3c9693ed3ca6915a616174d026e329406a9b38cf2b5025c4276fe8aaa7743a56e6e9ec0372a3f3e3a
║  c1b85c55995eb794813ce7bcb3a9b302cba356f18e2cbe04597d4d18dc23d3195305f4a784b3fb3ace4d2f062ebdc0356e59784010980b88b15ebf72474dce7e
║  36b69bcfb27713094b8b88b828d3dd2bd7cd96633a10285380995228999502c94d686496a8195d799a98c31b8277fd21665f6771d8059afd3ca075a65b2abbb3
║  d58baab123391a7223727cbe5391e3a7895926033d1fd073bdc5c05efec4a2a73bd36525d922147493337c48cca01e4ab2c5367075c71de3a1d656e90d7134dd
║  6f505ffdfc80c5deaa5929194ba4cb313062a41c99bf301e0a6d7f0e55681213acd733d151b7e35994785e607abc5aad08f26f85e43524871c34bd198d86705c
║  0fefde75b3b8a643cf0d203dcc5c5171322086d2682266af05bba627c5159eefc752e5e2d17454cc51cad031bc1e01732dea86adb96c67e04b321f8b040151b7
║  a200054be243aadd93a2b817bd18ffb13ba8de71fbc86b5d74fea8c6cb9ff241d92ecb78a0d9e364a289bddd9649ee8df590c8814a73c20392e51e72bb6f7e6d
║  4b10dae0afd4a2f5a1397ab3d07f3891fcb274d8aa86eab1b20a968de409d8e78235ed3519962e16603ad081f2d73dd58c9b3d9534a16dc652fc793be5cdc674
║  33aaa67fa012353d0ab0ef4bcfe193461112ef3dce0cba57585070099231a6e5e71c3e1f1ac23a6ac83f9f8c278a54aa49c41be62711689b2e3a917210ab69cc
║  9fdc3c053b755c3e8c469597dddd336cb06f91bed7539395868420e18d01c97fdafc2a45f724fdae206af2d36248093fa50f302e52c0e05e5abf52db64cf4bde
║  0a72f650673887bad1dab9f98b0be7353eb9d888d662bb8ab46226e906b6630d04cdd1b50345e7043c63c49e4ab0d6daec45785b791fc408416d13bb89118c4d
║  4f0122857ba94e41de59d102627841321a5c350da15f7d5e6dccb66d7141cff654fc7bbf132bcccd05cd22d9f22f8cfcbfe3d70013e4c6fd3ffe01dce414ef5a
║  69257c99c997825b2768c0475d89bd32833adf882b70748853a6cad8873cdc5cdb2e67a90b4bc484396c08e55e8b3538ebb0602d3e1b2723d0462f27310015df
║  f4d27d48a91ae3c42a107bd29905207d579a9d765d474394dcabf2cbbf88d84c864bdef0bb960fdf3aadb417d87ace37b8f9a8f6749435fbe00e116bb8b24b4d
║  18e6aaf318f220abbce6479b52cbd5437a1528bcd8ab983ba412e5b1e88a59e0f690cbd93c71b6401d6aeba37e233c7cceb811b6b404aafe3a935170c2a1a03c
║  cf29f8f445ebb9bdbcca7df0ea95bbf4ac93db34fb705897cb98d88be769d8c1d2b6cf68da8d2867ce09e5f1e78e590e6cd66032915fdf5ee3cd5a79bb04d6c6
║  e76b1afff4a3aa2f1ec67f5b8fe1e2707a209832a95a53104292c302e8dd34b84eaab52b80044ed2a4008b137c3c527149ba160b614a3d56acf4ecc46af927d3
║  bb1e359d3c7b54e1c31de519558474326deee5e1205750f5544e447ec41a58526c68dbcdd92c5150a3cfd2c446537f32db587db853cc25cfb991f868505c737f
║  8a5bfbb55998576f69f1d295eac19a64f05e3b89561ff518a8d95124e0070daaad2d901eebf278203269336a0d1b6c173c7b337e8bd67ecd511dac88686b7bcb
║  98f537fa999c38f31fbec669b57b7d1eb85e58d1798a68aa800ce584a8f19d042b64cd8223b9d855ad12b4f21638b420d8d2efc2c843f09ead963fa92edd40db
║  ed1e848fe3d4c4e65bc4a738a0259d7a9dde8058062962f3add399e4fa9bd7a51e551e184b8cbb8feeeaef45382ed745174964cec03bd69b8dc27827f2ce82ff
║  60151309297810118a79e02ce6e9f8b8487d44700ec2998af62e5fc3b56580132bc540f3571c4e6a3306c85ce082d50dff8e6dd4453a51fd8693c4994e589120
║  ead46e47c854742ba2a4c749ec6666eba5687226041926ec86b8c11ba62014c4ee5c7d70b48b35d0f6938bf520bb7ab1c17f966d0e98ab83a148aba8ca2436ec
║  2ad4bc119de212ab55d723c8745210df4c79a7f704ce41a7476f1fbfed6878dcf8c5508ebab9e5814ab4edf2881adb38456d030c06873f48d2ec650e8f01c746
║  b17d5a90128efcc78a64e4aea9e8f9f65af675fd26aeb9d12cfa55b9335b0d49928948c38864b0950acfbf466ca3806813151e0c4557a2dff2b9d6a52bcb0fad
║  1d379c727eace15318644b350acfbbc27b22cc4fa6aad6b35dcc1dac1f813e4b5c53a6d81e1a86d3af00613497d2f62eb18f80a4189532052903e846d9e3cd47
║  8fa04283de5dffb4cec090f642cb5ce4b2abc336e5dccb88c6ceae8b5663543a11fdc7aa0cb3cd4d30b092b6d12d773b8ec632f7cfbb206faa68bac93ff1fffc
║  d202fdc1e360d9c139f0f3d7c8cd5aa09a34eef87061c1ae557359a9ae87149ff798997bd09997efcf43bd2532e777e9ac0119426dad205183707caa6926a884
║  b064a776d0ea1ec5480c4d102728637311ce17e35e644bfd294bf2e9e1cd3c4b0fa6bf334e8ed33287c76ca4c805cdc972b0365e0ffc14e56c541acd9cb6f8ea
║  f81628bb7929b4158b4bb9cfcaf6bd3383eb5b7130558cea020e14ef6e2951533c7ec4f8ff18ba040d9cea3eb1cd54368b571d4020edc06b850b33f6d72862e3
║  b061cee816a64268977be5c44fabcf5cf3596a50b2106674d78d3194cdb769d806ac80675c34dc7d810973ec7970d054ee2e59708d07a2e1c0854537d0a555d2
║  e04ec9d1f38f6f131f66e2dba4baacece3d09abd97fef9e43e252ebfec17654acb259e96a7f5aa82b42fe5e548186f790fe5d8a00cb4d7c8f8b7e90eb382dcae
║  c7dfc9251be7f963259061c496b2612e60218356ce7f5a2beff45a00cebd8d3152cb624d779f62bc3211837c7fce62709a7c9071709494d1eaa706adff21df43
║  df296318ecf4f5e9ee2a636a70ce4b163ca4ed0c9d3cb2b83985243e10dd97ea1c767dca39563c00fc51a051e0e041c7d49a361dd90a282b807d69ae4d9fb280
║  9a1e8931d8ce91ce0f3221819f2ad2483fb4f3d200c18d1685bc2904e37b594e5de86ed26bc2eedb9b7097cba00c9b21aef647c13b5d601783ff19d407bbaec0
║  82c3ee43efc7f01f0696216da134ead24b141ddd6037980d4f1172754d1ecadc0a619f51730fba1250dd08d4635c1d15c8536329135690d1c9160e28142a26c5
║  6953f8ec8f09fbd969e6ead0f0df8a33d32fbf150ff16b02d517e781a97c65e32d57fa4ffc64a4a94a27eefccc030bb54b81adeb2a951ddcaeff2770ddd88237
║  fb44f87a257bfdb5d3b1a469936c71e91aa64d39c69c3dfc16f321a54c82e13bf4e1419aa4308f805f68b58b560c8724f9b20ec5988f8252596643fd486a928c
║  c356f70ac8e0728da1643173f8aba1f1504118dcb951695294962090a736d819b94ae1ef3c71dd95dc8b6cdc38e36023d60fe8f44e1fa10db1166e3a80053297
║  d1e105d23a501805b695cea35e8dd0ece1cd0b0fe4efe49b7810392f414501e61d7de3e2a04f62781390cc20a1a75fa885c00c50fe1e2e9e05be347ab9d51637
║  20815b6009541dff1444fff9bc9b765ce134fa3cdc10f54560344a42fee368d610a276d9bef365c26d2808fbc84c62135fd5f097aa39d33aa1613b5d47b16429
║  6b5576f8374c4d790b761cae5ceb3e7b7b3f1ba39ed737d884c5203a99f78d4b24dc844b414b6ee23d042e2bde7f18effe9a617df632f415c8af4b2d8aa3d89d
║  ecf07232f6c5084377b5790906176d5b1a88f93c2dcca12674be9adcada4646fb0277573d2833225f129d354ee5f7956bc6a394f86626a325b17b0512f4dcbaa
║  5075dfece2d443006b60d1d9a4d4b730ff52cd69b462716ef3129cda52f6313ca0c82644e5b6ad3f49c1fe574d17d49d1383a0788d4e1033ff38f2c13c5f2604
║  777a1b7abff60ba98a673c0a7bb54e48ac2755b9a5f582cbbe52ed17b77584cca2fec3d74bfd8e9a527e14e9e2e769095984931eb23301da8536de4f9493d247
║  ae9fadc07d03da32a17104ae5bded07ce766eb0d52decdc6a19466323714355ba75391caf7ee90e286966ab258308399e05ee8e89857c22db4a8668aacfea4eb
║  bba81c31fa187b616ee968421ccf8dcb7544330b0ff4144f256d00136eba4f506eadce1fc332c61c1d3535a5e9df8b0ed5fb85b1663f3458dca2ca659afc4f8f
║  0e406cab772743fd51886e357c2ccf9aa4852ab0f7c8486204e69c88b3c8a56d6c684d36663fa638fc581aa52d2842971ed00ffe8157662dee7a85f1f6a417c0
║  2bceed6f05c1b9f9a8e79a60342a1a951dff48adf653a7f98607cc3d5b6e7fa20997ff90085cb2c25a8dfe6f66d4a2b0f7c4030d5c90474ef61d75ad9b6a016d
║  17a5073e829c3f30bd624e360fc5c65a9b3caa087f7d490e5ebd65a5ac75ea4ba7676b32c7103476d7e44cfcd45a12d550101e60922707ffbbfb704d97cd45af
║  18db79faaf988072181a8281675513c4903d51617849633edb45171db7c0e42e7b91905eab91c60fa2ac1c1416df6c624905f0092127bec5ffbe8c5974828fc4
║  ca72d54ad87beadf12b4b0706ad0f7be7d35e376c3d0d6642442d5cbc4ecb74b7457410b54e34607f441cd5696ea93e803b7b4ef4d9ca755766deba7a1c730db
║  6a2390bbad6a2cf245963c42bc09c7d5e81d81b599ad7bf2b92bc1c91c7361732e82a360d839eb6bd98f679a90cc7d63c5eba8def8202f43885f5deb54c39758
║  43f24ca3c40f266fe8f4306192191d32374860d7ff6576888bb9e7f93c3d4f9bbbf2f66cb3c90000000000000000000000000000000000000000000000000000
║  000000000000000000000002050a0d151c2326
╚═══ 1 ═══╝
*)
