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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9bb66f3e8fa11e312ccee73777d89d3beeea4058c0e1766dc90f826db2845f65a9fd72685ca99ab4ec6a18fe6173953c6d170084b89ff25b126cfec977008f0a
║
║  48fd7a8b9bacf08b9c317ade2a7265c614bf68aeb0f35c5447a975d4001e0c124c4c9a3922977ebe018fa03cefa1f74e0b2d3dc8b3059d2356bdedf82332b5e9
║  385586a481d0763557707c2284baf7fa1bf8fde5e8bdde89cc9c3c0359259a6f718bce4a45d7bd9addedd37a574ba6d778be7afe52df5f597eb7ec5fd3a9e54e
║  388b729fc2c5baa3706094af1c21227c9bac25ed0b9e8107f66626ef86e4d96f814bec0d7ddc3903f705f5547734d880dd6c5d7b9965051f2a750d1855e023eb
║  d8ff9072558c84f9b643dac15ec0a6303f0e1ac7ddb8a46ce558fbefa751881130580e1b889529ed0de10259e0edff79acbd34cb3bb4780737a206d9a528da3f
║  5eafe753c162be3e55c0a5106b2bf751c1e532d208df607d265f8739b7d48983fc257d86ea6fde48eef13fb4f7d07edad1c668a4085aaea41b1b567af1118946
║  f64a8afefdfcf1b35ad98c5a5c68be34c690f9961ad5bb988e6e52991c01af3ca944c60b7e9806440dac86d674bd6f491db0baf03f884b46da4f7f1b8141994b
║  ff1ee6cec1b393dcecd10ad67b3b348f1faa0064324efb1e619318d8f3df9d6a8fa90d0bacba74f06c6e3b0f5dfc127a8d254bce25b7f19cfacc2537d1f697f6
║  aa7d4f575b203206c9d5934ad5d9c7fb1a183fd1f89657526ddf1df850b0468f35456b0e9147f113ac7c618ad42a028f26dcc25d63c72b159fe85987b2192938
║  107d0ab67faf5aae74127ecd019bb8d624884f2b4f98fcb4a2fec8448cc92989d445fafe6a2e3b5a3f0132358fc524cd9dfb53518b6bac8cc77de1847fc654c0
║  8b8bdac1d7d04b77d235cbe08fc4044f1cf5654e60d3e858c94575abb2735a9e67078c1bed81a7d5709d167724aabe2927f079665c501e762f81217bc18515f5
║  03d75d9df62a560a742a747670cdde4293351220bf844f21deee42456a57c1cea055719186a72ef1c6f1087e6d0d062aa95d94161285134a86ba3d04ac4e8183
║  01561dec34f607418337a66fdb156ab861f1f2a636a8bbf2d52996bae5d822a06f695fcb3b69b5307c817fb507cb63b8de53ca0b5becf23d14158f10c55e970d
║  112f5b0d6fc0142c2ddc8abfda788adf95588cb4fb0ac26caafb277de64340f0ca65659de77783464ab1938dbbbe6fc552fcf31f85fba403ffda25ff7922cd51
║  5d3cf74211bb2709af12a455e28d9f2e9fedfd92566830d46f5f452915e92fa154863c2e22f71a8d1d799a1d92f5ddd4bd2a6bd96c35aee00b9eddff13e0e8ab
║  867de2e0f4766fd1e4b89afad4f7610477155e26ace6fd9d37bebe07f9ed087e7eb03d86494970485369040b50ca54de9f7af06ba14d3d803d08518d89653052
║  77168167501cac68f4d9ff7a09efc5a72a48be7deb4b1d358345e30ccd7e6b26171144a0efa03336597837a2ff086ef8675fa948c80f04cce02c7cbc6e1b9bda
║  513f2773c976fdf3c537b3446382fd8c625b3afc9b437e4f3aa8f29770273f3d03fb760dd8dc5ce61252dea71c88392601d03963477ca81c6d33007d1308d6b6
║  da70286db09842d09e98105cfdae77829eefcebaae287e0770a029165e6370ac60c1cfcf67b0f0d00b1036e15a43bf9eb3387173b198fb017fc04ad183af2f26
║  5502a385df75d9f2bb9af8a01272df02ec974ad0b91a46e6e3cdb1a9365aca768ece9da8d9eadd30dec31874f30f47298d7c65c0d76fe25478675f22ebcc2cc5
║  70906632cdf5bf2ac8fb7d603ffab5bd2e06ec62c0afa7d8a2433b5dbe70e09fab11eceb950c098d49a138b93d691ac8aa8be57aa3e61f8cec71edca5ed8c3e9
║  4fe4276713220f85543aa5a81ac8ebc676ed0bac97fe78dd9221fb994c78155141f1807e6cc401f41a3075d50ce527fcce960c02fb9c31ccb8f86fb5107c30e2
║  b213515eb460b5dc80c2c9593ac4f2976b00e4132c7ec7baf8ae4728d08871fcdad0ae1beb1407e1dc4888212fd882325a6e196b5338e1e9fe6b8ef30728f825
║  1890259c7b16339cd866cb4975ccb49bdb2df0940303f519721b46880973fb64633618e038d4ead85a08871b98a3bc055a7c136dce5a7e1d47beefe65237141f
║  9010411d9b7894fc274f2d4d165db8ce24c103fa029f71bdf032f487a138b1c6f7a771022fe4b5ced35d791698112a419f74d3560e9a4e562e80b54a6d409f84
║  118c86de0aba6def4c048886627394be16eaffe41512e7b3aaca432e1e7207cf7bcbeda8341514a996e04eff6fc496e916be47efb82febd4b293199edc0a0b61
║  97b6255db159469da5448e9ee6db1452cf55b7e062af39c1e4bc94ba3c4676ee33a47b5171d73bcb9ec480e5d4e774b215304803521b34eb2b74c06d68935215
║  92e0e52411dfa812c490e495710463daa68bb4e5f3ec03fa7790372e3c2eed3e9ee17b371fed902ef74f16d72928e200177f4b4f4a6c4c20231c1d321bc5858b
║  f56aa51ec6b66ccaa476a874fe443537cbe39b214156b883b6c5cbf24374a44a67cbfb14137fa52b7228cd9742b16ae624e896466469744996e970c040f8acd7
║  fe332da7504f0e7747d7f69c994b611fcf963f7d2601a9fee44e3f531e4e5a186c57b98b1689d6e2365839c881c23113d5b5ca7f797e4163f6fbf4b94ec87a64
║  b3ac4ac7fc97a3e03fc95f0573142ee63d04287918b5a0940f27896e5784ea1e8d0aa64daefbdf3a3d5f3a5feb331aa8a697f996f3be13deb12df177e9f64aa9
║  522b91e0510e52b31c3c7dc2e2e9810668e208c75fce585194043a8903fcac798b622f9fbd8d03fedf8b7272574427f9409449566c047ac0ed449c8db294724d
║  f504657d61b9a9ca42bae65c9f1ac6e4cb6818779dcdde327f1601cca789994a66b46f96f00d9f029e35706fc0cdc4715f43b0fa56f2d32d8897f971cb4604d4
║  11790d0c940d1d6241def1a84fd2e47391a03712cb2359f3f3a6036e3e31a0413a03a8795ceb8c6b7c0e07d547a8565d36b794c4b82df53379c43658570ccfb7
║  6c4fa322f5b5f10b525025941fe5f0a509368562405ab5512fcf4a796ce44c5e3b4609f42f0eeda41801944dd25f71222a453a32041db1bc68c2fe5a45c7b413
║  555dc557b1585fb1b11fd661ec566ce9354efa5e654138681326572990a866d8ca821ddb98ed836d117ef21cec8d15eae37fa29e4047613116b56ddcd846623f
║  b211bcebc1f99a034aec34b8333b7da0f9377b545cee500afa61634b880a0e2e69d71a52d553516770dd06df298c211da4157d6938e8b2f93ed02124da79f91a
║  f52eb2e4debc25795525b45b4cebfd57e1c056f9d90fca28c1008e97642b786c0d2a0b1acaafa56e3f375ac7a6337ccafeb7fe2484f0f02673adcb97da769686
║  9f038ca45c2cd7ed1320babb34aa48d1c681a3f4f1a6310b46e811cdf4def59dd4bbb6ec47cdb3210f3f71796acf1b13d20812d5c215e05a733356a1be2f76b2
║  3ef864d046ff8d9b865d914149ed96b002bf36bde9acb90fc52aa9627f094dd0f1304704ec1353532a18aa424f25509457c000665dade056eba1d445f04faf18
║  b5a61ec8f294198a667fdc1fffad8ee99c575ee342942fadf29a1050291779e0b17398c5ce1943ca21cdfd62ad5fb45da929b04b8c072a50941cbee300878b0b
║  0538aff235d9d0c8dd422b457c8b901404ae27250eb61959076f233e1c2cfed0476b59285f8e2809c30038a1de9a09ad0b543f0b110d7200f9a997aca9da9b55
║  c9841637554483cf3af34fa0b0ae267d0558d57a900f93bc9441a7523dde38b7791635e2a4577d036487e0bd3a9285f1ff69a587b4f3d85057f86b1cb4cf4345
║  aa875c3026f322fcdc520d5187f6f7d75d377e7c907401b06cc799d1ab15fe7cd719943bf46c04f48fc504d6cdc2b71dae1f14c97d11ea493bd5c82dc01c1167
║  3d2ff39a325e551535cc57476b9bee8f2447febe49b4c2f8f5c4bc02bdc83f6d11621576d8cb832a1d9ee460f16ae73a1a642aaafcce46d7f63457709ed8a62d
║  615a174c1033f83ddd4ee7512c49ccb56a1026f00750fd793d6aec9d60e12e62008984c57603eb9e03126550013de452ce22bb9dcc7e3e87f400dccb8b4ad9a9
║  f045488b04c9ef1691578a0ddcaaf98d1c1a4b275b5221826e2d770a88ac90d2074bc41e55ff3f8c62ec61b691c92c31c4882bccfc93e4a225e0259aa5a186a1
║  407022983e5e697b332346177e531f9b837f923166a2ee1b19e1028257084f047936865835b0c13283ec7bc368c05ffa71caeefec9c7a5be0f656fb5a45abd95
║  f308f9adb6711216b76437caaa48dea01c9e9f6052983ecd420f8b860305c9153fa71b686f5cc327e84da66606061d5a619cfe6089b1abc9f8554483f161284b
║  1c732486b4f82681810af638a6bd6693f9b4f9988b3389c2ddeab9febf2fd7c5108bec040ae16c52d5546691489b479766a59a5fef46871d27e1c6c92c1d32d4
║  bf3dfdf95ff49cf0f8cf096a647557e294651871a0be2aeb467aaffd529cc139badf292b8ad849bab77f4abbd98ee474d599de83864714aef66ca67d46eefa37
║  68d181734d32785e1eb7ed17357a3706d6f67e8f20c33baf460b59319edde86c810597680a5ab00df231d9dcfaedb3b5ec6662476be69fc5d4f52f0e8dd6339d
║  c45c48f7184493147340114086c6cc7585526c514db1e4ff1bba25ca44787cdd17bcdebd42036049cbfadbaec0a965774517348cc21e77efc9afb5b4b6fa6bfa
║  4735ad37b521d6d0b5957b0f1c2684402ce170d745dd56749893b800696bf59f62e3b5b28e8f3c24362ec508c97fb2a000a880e5f1dcd1d916ef43574e63276e
║  7f13c36f27360bd8bf19e6252da1a64a2624319e050c2a1cad7d3c912e4357e89da6bc7012526ffeb1b3a0a889c56fa9dbbe0d474295fbd0ff236306e9c607d8
║  02f339c45f8446b312c657561e6f10adbfbfc116b7cb813a9660cd806576e9df1fd9b58430e4e87f98f1b2c7b6db208434c40f1f8e8af948fd1c830e86b431a2
║  0e56ecac27c35ebd9584c91691865a78f98bc73c8913fe5ce5386bf526932953615c05874c633cdeb5c92b3d44ab3350134ea5c9a3439971cea5da86f243bc2a
║  fe0693a1631a649591a2423c4c11637b145eae0592c7c7de0d78929d779452c7b3dbd678603b28f1d528d3cddaf1aed39f89b100d79ab610f9d97e74441a141b
║  56014bb12aac407110b1f14171b8bec8a613c1e10223e4c2835ce854ccfd921138c20a2106f51648bdc19eb0c5c4814855981fa4fcdd4e31c311bb32e22f74db
║  39a30923ea4d59733d99a96fd364d3f27418bebf9a71ea15f519d463418de9781863e6e8bfcb854b0efcff06fd876fbad2828f50daac84ebe75c581d7049ef03
║  3112b27cfe875e8ea514f7b7839722c10e49f0a19a7524475ae2ae7618abb1d91347c466e3c9436234128a5bdac930474ce4fe78bb7bd9d9eccc28ba127eb254
║  19665a583c89c4a3f6a868d3630433b2a35fd4b949df32ffb6c10353dd845f4ee72b14e9d212cd5a1fa6d2e16790c27724361353784326dc70fb3f4e4eab9b3f
║  776c6159153c707c081cddc9940766a5ad3321e80cc6b2520c4938362053f5b1c5be72be78b2c08a4f89b6fb6f4ac8004284471d9cf0d10c0eb0d5f9dec2ab96
║  0e9b80514512db475dcef0c2b3faefdb9003d731005c5e2d9191e1ed89eaadd549f0f2c5f9c1cea751beb9fd4d364051c49eb807d3e625969850569f5dfb26da
║  2bcf4b6240d64b72d72adf9c0f92c9965b053c2647495c7b30d458bb8b66a4500f17ed228b4a69f099626d10b67504571d2eeca4a400803ecf2a0baa42c0ef0b
║  3ef9e4fa6ecb195a50f71f1e24f6202ee991f833308e7034eefbc20f0171622d1e1518226b0fd39343bfd68e2655bdd0c528981763cfa0c9e681cb75e98b49b6
║  99d480aaef860732b5599cac59ba236886f77caca1039cf843916125697195a150bf33b4ca10a1e65d7a86c21a10c1b5740300534d27e0aa02e0921e660bc0c1
║  0e8f1e64efc2f182cc5d34967d23100266a45234a293775107decc940dcbb3d588e928ca409877cfb028463205251a63aac52442467f72dfedccaaa91ff59ade
║  7678fb3a1357c1a19845c8601054df664e33713727ef4423283d924d127400f93121e751a6d25b40a28d0a15ba67de8d83b92e45baec0ca1e86e5a467d2845b6
║  31e2faf41816c4ee1e962a3460f8a19d026b12e2de95166fe995b2af04b4d8a04e669a499016dfbd14484c75db2324d46754c7f550505b4da6c1437e9b09484c
║  f5ee2f028edfa338fafa8edb9a614878575d5b96f588f6e470a5a780740ff9c67ce2d95ea3060082eac111e1dec592713f7a045b96162d443f7635f424a1a799
║  0be6c9d06fa1a9bf1c9c87db4d894e5fb17ad17ad5e15ab16863c6a6b48130ee7d07ff367605efd1304ad47664b447386c57a0a3ffd665425de51b10676580af
║  060f161f2c629eb7bbe72141577788a7b80044c5e81419373fb8f9040d0f1f6c778cccd10d3f808aa8b0d4d7fd143a70728fa3b4c0c3d5f5093e47d7ee000000
║  00000000000000000000000a11151b242d383d
╚═══ 1 ═══╝
*)
