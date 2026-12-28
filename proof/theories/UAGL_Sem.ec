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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  87d8d4cdcb9f4e5241e9c7ca6dbcf9a2413026852036834b6294ebd7e4bbac8e7d9f767112f1ad7532dd01cb708a703c344f991b7659ffb79d0f86318bdf5905
║
║  e337e76de5d1a109f7c1373b08c1ddbc5a7baa6ec4c755020b0878324862caf539dc0f7828cd8186f3759dced5ad8041e84313ca05b351c6023fcd887f3f474b
║  7d1c24500837b5e5beee152326290afd4b791fc5e440d44890a0ec5374527930e82e5782ee2fcd891bf4a48a61afac12931b6dabeb67ba214d14d139f79dc655
║  729a4a24715c529c83ba261a4932f3efe7cf0b50e3d1966d0e66942282defa71194983d4b834bd5f40747c15daa1fb99123621e9ec5121a7be17ef19448b2858
║  335d50a7afbe0a2abba21f4368a227f7dafade9acf8f4aff3f57dd0ddea38796c59c6724eb7f84a6beb72e3d67741eaa5e13d6622a887730d272aece274df8d9
║  e26f43835c84911d7c16d942fdadd125866052c4834fbf38ad545ff52d113bfeb87869d00e976b4ed32e8cbdc39714d9f18add7ffe927cc474299ba6b2d4adfb
║  20ed33de18847f46dbf29bebe25626d432412e657357078e234c76226b9765a7565c01e1bd0298ea32ae62740fc0aab25c17beacb53217d2ea0d93aa74db01da
║  fa94f5bfde87d3d76ec392729b559cfece2ecff1e584f4c4fe05f138f4f0208fab29dd47d39fe33be1fa75aae7fb3cc4371c3dbef921c9fd129faaeb80e24d67
║  bb7e98c3afffe711f234be48a5b6ee5a893c7cd0924c5d7b78cb60f26f3f157afdfeab776a9a51e8199868cdf0e1ab863d581ea934e27c557c40a00f84af166a
║  d124acbc6d9e5cbe91c4bed812e1ce9e2107a179f47c9251746b93f7ac5e5bcf33c27c94ff471fd3f166560e65f017fa33febc021c44ad50f152a3a84df88350
║  14bcfe0c56a4e66de5ec66c7e411eb5660e15936d3f5789998952763184ad3cf86b3f4e29bda9d8bab94aff5efad7903c32832ecc9701bca74d25fb80e7be43f
║  b114c836bb4317a595ae4561a0e2773ca642e21306e39fc41dbfaf5ba2c105192d8fe4c0902da52618d9141addf78551368bbed2706831883bf9589b725ae159
║  dfcd8cbe9b51c704c9ba9da79f3a9f9435bbdf1bd8cf86fb6ee09bab3173476ec640f6275b4977afc2e2552d1f1b8d1818b8d26e5b37ba5d400ca4d098d4a1d2
║  00f227f28d039911c29b3862f79e54ad09c253b01a08379bddf5bdcf69ae81c270281e6aabd8f60328e161d4cfaaeb5374781d36ef92c5b76e29fea4c1f383b1
║  af5a65a9968f22c41d98a48ecec9c504e53e60d5733caeca7f8afeef7d0fb5d02a0ffb05312f8fc9082a8fcdc0f4da52e4b088474c7f44d20cad3cfbba5625e1
║  c56a125f4f1bf4853b3ac4ce5055b429271d505ae0bbfe8bce143eb5f4ac02b5fa19324bf2de7b8520ab3d7f09c4ce36de56f4f9ca10e6e749c29c48d623e56b
║  a68ce316f9f9abcc02de6f79d40f439251ec5636bbcca6121abc65ff44cd87babf35045150860d6cc50a5d202e46137bffd6be99cac47c8162158d379eb62c9c
║  6cc5bb415636d652c317d1a1beffd6262b607838ec34c5cebdcb03a3fd8db58d1b99e5468051514218326605aa379dacc97ea338d67c8cc610e4d17fe3823f36
║  5bb8fb059c51136d3c22504fa13759e43078964dab9aed849810d009853318bcbeae576b73b5a5d5a474775041fd0d75abddc2b5a26224b7ba7e53cffb84990f
║  ae1ab3a0ba84a83a1599b01aca877bbf1eabdadbdb0df54aec502f3820d284ac7d624cc27351e82357d4de442b413cfcb26d99e5ed1806c301b80310ba01fa6a
║  ed3ddf59e557601a8f46a49cc8787d8add2b0f35545e2c51108835151217709ff70c963e969391ea6cdc2ce41e1ba23bab9517508e983383f29fc5c01f3411bd
║  fa964bcd27680aacd5f4d1b74309e9457d1c009d49d6ccdb847d64d22194af905764b8fc3d9505a2cca68a70cf496602b4091bba256b67dd6dfbe61ee2d0c4c3
║  b342a02744550f69aa9a673babf44d01396cbe89f50355d77caa75b991c0a977cf9c23cc5cc3fc95bed3a2889831abdf32f3142df2d79aca341695fb5b281955
║  b3e6d4b826032dd5234b2eede7c744a5bb290b737191761a3cd8fa59ad770190df375abb63eb76a0935ed0ccc1038de620ccdfd9e05d08bd5cd3c059619db1ed
║  c4b45cab96a6adf24984b48534ca0c3d2b36872ee1782b4cb9034a2d4f9a0e5b311dc7a887e3dce02b10250452ff4aec300df471ee8441de7742911af770ba57
║  5b4b997409059ba0b83b24f7d35ec767e87025c582f93712cefc444569408446841e315984a1d564346d1795030f258c53ad2e0522577fe7c183029c082192f7
║  2ee7d4cbc5e66ad4dc81ab15cc9ab75c4661f12542873408b42b75955aaeed6e0acac5a4afe9d341226b92b8a54679710c632ecbe2b850bd27f770f48cb1762b
║  929a927080ac47414cdbfc97101b1df93e3b5a51b22166e0902b9cfbc8cefc5a577aa722e13cd054ba1136bfe8cb3a08c87d4bb09970dc41d9a3beb23f58cfd8
║  fb7c096e9bc68a0aca3c9d6dce484d38fe1c0e97ba8904d53a5fee7db75aee03d59842bf118c2ffa7ec8c38d9afde1412f134d94e98c215a5631e246b2ac6ce6
║  eb65304a0c24f79c65fc73f058450e65cb73d2814378adb2199b9f9455763af3c3a34a0fbb625f75372f1e436e8da646526acf97a0ba237330b9b2b37fee025b
║  a366fcc273172e3ffcfd35ff892909e28ffb7a5f7698990404350a4b22f3aedefa678ee0da1eac34d0729d78658e95817d0e7e765e50531811b4f7d17aba736b
║  3764d12ac914df9a42f3058ff3db8d660eaa2cf138243cf3a181f9464b47d3034c4776f8c3f2d411a1ef3452bf09c8f5960baabf26da35d91050cf77b716bd89
║  3be581c6fe8fbe617239c83978093bb646cb564c00a1a6a47d1a35aedaa72d9a8266e9ca1b50f98623b8994740ffb5265875f9a5764aa2310f1ac4c0723257b9
║  be0c44c8596d3fa8ab5cae89f90a40b272526e8ae4f8bda70f6774be95618a1bfa1e3c51c35676e983f3c81e9c392afc8d296d2576c557462ba2bda10cbfe891
║  d02a6e1d85922cbba5740f0face3685b300e9663e113dc0b57ba26d0a27fb58d052012bb5188a3a82251e42a1ba6fe715d154036edff882b06b56855f47de249
║  a9dfdacbff0d87431a5921d720778bf2b9c0e3ca2ac4cc6128f6d7c3ed9b765b5dbf04de68d59cdf461cdc59d3e0a8a1f6baa06e4b17a31c5fb294f9d3e60d22
║  138d8caf9d6eb9178e647c167c4a403d5f6d667e61a1dedf06c61dd40d99d94ff99854775f403b33c3d051050139d755141afb6a90e7561c3be95155b4a5ed8b
║  dde5627cb72bb16daa99cf269025ed3dd1c69fde7448bd6f07daf90ed813d58737ed4d9bf22dbfae47f53d9e773e1a6255e73299f729d1377b44eeb60fc40d9d
║  a7fcb27963fef0280af2b45b44e3439ad92a1d4c95a70c381c4d975e9a1fceaec8c926ff204ce211909a13a58733ea23e330578f18f7ae734607bc186e1fcd10
║  ce2ee4574e037dda9d4400414128a6c93ebf58e33f97712d085561c577e894526df970f942798c60cad0873e685e1c1afc69347c1c0f139398ed145f126eb09f
║  a8efc5703fc1a4926fee38aed4ef8e5d126f438d78d35674a564419bef81db224f0f8a8bdfa47223b4533ada64ca5adcfe8e20659c702754f69004e992dbd0be
║  cf72cb4e79a604aec1ca8a339a60e83d9586312d4786f2e4de276fc296df021b1f2ad86039138937c2997dbc260d5849a1d365c92a0c8917dbe3f50212007112
║  b25759e990dc74ef36f682ece9b9c9668847948d8ab725626a2fd6751c0924b2cdb9490df71fb594320dfdca00ac8615c82aa4d069f73bd5c1042376f78a018f
║  31c79225d644111d1dfe9dadc6e547825ee44dd1bc5f6041fd4a01d3116401b7ff563b24d43ba988393ea27252fe68772b4222a0ed3b55e218b12277ad35663d
║  7f5adf60842b4b5f421ed7e722877055254a78f022abc99c1fe38c5d915d6f6936a1604b0dd8e6183394d1e31ed830a3f41ac1cefa3f71ac23396ea2861d5f38
║  9f4914a8f1fd7bec8b9d933c188ecc9df03301d7eafdfbe32c9b3b7e37e6edfb1073111b00638d174f0a98f5bcd6c0aa82a602e19875c1615eeee1a586b91507
║  af13e0430011eb298be461a8208b941e1a4b318d31fb83949c2b8ad1a4b24a5dbb12d480edcd7e303f2579ad7c139c6f2f8aaa78fcda4b014ef688a06a8546cf
║  781e7111ee07c8d5d7c5f622fdbe5efeffb8ac80cf2982b7835f6773eb01562909b19d49579ff627db4dcbcf738e44a7bfd1b1a8f21e1a41079501d58834caad
║  c94a198c72103cdcf18c36adfa1439f8f7a7421df3c18ec3b484bbc2f9b9f59ead24849400f5c74d91fd4abc3340f088b68910fcc7362fe2ee0eb92646d7d1a6
║  f62894f589bb063c2f520fbffacb01a8d6b3f2ef7eca378f48a7eb005788ec893c4a63a802646d28f37380092504c86828594f8e6fa54c122420c8524502eb71
║  e8685b93c5d89c274d892fe5636f9c4e2ed556aeac905dd09a6c8948baf8ac2ad1f99cd96f223e306094af06ce9974e688863d7e8820c7eb3e390a40ec784878
║  f0dd0dd92278988334fab26167baf7319494e83701a22d50bbf66f941bd044b96b7399a38f853623578a604e17263fd3c41130c6f4735b056bdfe6c037dd223c
║  0a20fd9952335c05bafeb908887500569d90a5d0b8ac5f9ffe3620adc8018d2550079b4337d2469b0301e9bfc7113ad61d1c10d750608ddbe2f0c156d93de6ed
║  303728b0d45e8084b1263f0aeed43d614cfdb2452c80a62235a65a0d58fbf511ce1f438cf8cd0f936d6107b5c22cb4e98f55ab8733c01745a9d9403a5f743c24
║  b77a83061b1464f612029e6ad69d9eabe1360035467838df32b231b8888bc151941a61d8ca69cbc18d2d2bec25dc36d6d546e14de6d69af06ac7ab80564c0a7c
║  fdf22951226107be694e56bb21e5d6a25a96a519431168a790f780afab260c119db2132c2de2dcd847713f537b6b4dfde1dfc6c8bf3706483164fe796b6b6f8d
║  c23a9f6079be42a54cce5025b0dca294c9101a04402bd1f932ef3c4cdb5cb060f0e23e8c3c7cfd369d1e2169340d9d56458ae71d5dec59d42da2573b678d55e3
║  efaafdf06c58db20b9c3ac97a708fd0246f6437bebf19fc696f8756befc95046f903e40680aaccd743e97fd0bcfd8ca6b8b4f30e7e3a4c6db493fd20c3c85034
║  52c47e294bbbfade6b629f39a29c0b23dc9f92bb5ba16ccaf044994c1285113b2df16a069b16378c9e76186bff0d10285a57914eb7ea0e78104869dcbe2b4e5f
║  6ba3d846d77aa798a37d58346f06ca7df44e2fca70b8e332e722e99b16b2e076434e6a705f1404b321965a573ed895728949bf128186931ddc5ab6e5ac8a00bd
║  868ef0eb504f92e27baa9242e7df111363e070c1c002446e67d6caa0bfb006a922517d10c1339acf134f03d2e4094cd0b5ef7bd17f58a1f64624487448ed37ce
║  6dd3db89f67f3a5d2d6469207f28eff6ad8ab1c8c063812526e942941f6ac85655286b4f4dd51934652e47c68756e5a2ddd462fd37f11d0105ae9b3d0c2a2228
║  58aee48405715d6b2346be20a61fb3edc7fd40d103f5c9451f64831a3949cf1bb432c07398ee696c6e9af78eb1bde62c161cc16609f2597d0de62a219f02fcef
║  266057114055ffda82feb203ab1da0d93c57070d8a7874ff0c14dbdb2c689cc91b457056118d35069de27c1e73af00ad2b6aa2fed92dbf36b35d23185b05f1d8
║  43e98b9b5112dcf59b820167f4afefc71ee5c49809805fe73b8689f96b1d67d706b9a2ae12ea2e8fef4428844db391b96b21535e7b88cf26120dd9bcd0da539e
║  ff7ac97f03e4c404a2b107e6e28ea5419b7e0ba7ee88783bada1a47ac99c96d45bd664071660f2004e8e522cf175351baa12d4d3bdb1a277a828329555069b1c
║  e50521edafdeb079d945dc19eed6f2cf40999491beb74b7080aa2294789681e2ef8852a0c4fe40365e85da962cbe7344c0c67564335594452d5745400b23e15f
║  dbe2a11b4ff12bbe2315524fc4ecafff7561477b1ca3dd464acb7bab109713e2cbf7a8c4f16d7a56fb23d4962235ffe45711bb61d96b6df8d5b6be62294a62c6
║  acdf44374eee904e20cf9441027270c19030f26b1575b5e8479c961d34d605515b79c07ba12f723b5f9c4e391cbdff2c326f5ecce12b51f43b24c3f169733f0c
║  569a7c1eaa9e57c2609f20510e6682123dbd7200ce4c970649f47e91ef6ad9c51c12e25217dc1b8257df43841e815ddf4a22474bd83f0a3f82620beee58f9ce0
║  d369e25e6ea6e9f1ca4f03b7fa6f04fb23d80fd79f99bf6b751cf97eeb6b66647ac40238a5931b3fc199fa4803fc5d6ebd149c953af35f7ffec887ff65104a2a
║  d37c8d44a6caf8f5e22d4029d11cdf8bd4556aa88c2923b36bed5de46c7d0f7ebfd7b8204542a3ad15400a635b2d9df9b7d7e31756c742a207093c73ec4fdd1a
║  243a759b9ffb0811232c2d2f3e629ec2d1eef4070930456d7582abd6768a9fb8113541435c6494c5ff1c20354a8ecfe3136e8d9cba2690000000000000000000
║  000000000000000000000006131c2029303537
╚═══ 1 ═══╝
*)
