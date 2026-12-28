(*
UAGL ─ Mlkem768_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* ML-KEM-768: k = 3, eta1 = 2, eta2 = 2, du = 10, dv = 4.
   Entry points jade_kem_mlkem_mlkem768_aarch64_uagl_* and mlkem768_* against
   ML-KEM of Spec/MLKEM.ec at this parameter set:
     *_keypair_derand ~ MLKEM.keygen_internal     *_check_pk = check_ek
     *_enc_derand     ~ MLKEM.encaps_derand       *_check_sk = check_dk
     *_dec            ~ MLKEM.decaps                                             *)
require import AllCore IntDiv List.
from Jasmin require import JWord JMemory.
from JazzEC require import Array32.
require import UAGL_Sem UAGL_Lib Mlkem768_UAGL.
require import MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof Sponge_UAGL_Proof.
require MlkemKem_UAGL_Proof.

clone MlkemKem_UAGL_Proof.KemLink as Kem768 with
  op VL.VM.kvec <- 3, op VL.VM.du <- 10, op VL.VM.dv <- 4,
  op VL.VM.eta1 <- 2, op VL.VM.eta2 <- 2
  proof VL.VM.param_sets by done, VL.VM.KMatrix.ge0_size by done.
import Kem768 Kem768.VL.VM.

(* Argument ranges: ek 1184, dk 2400, c 1088, K 32 bytes; n bytes of stack below S *)
op keypair_args (n pk sk c S : int) =
     n <= S < W64.modulus /\ pk + 1184 <= W64.modulus /\ sk + 2400 <= W64.modulus /\ c + 64 <= W64.modulus
  /\ disjN (S - n) n pk 1184 /\ disjN (S - n) n sk 2400 /\ disjN (S - n) n c 64
  /\ disjN pk 1184 sk 2400 /\ disjN pk 1184 c 64 /\ disjN sk 2400 c 64.

op enc_args (n ct ss pk c S : int) =
     n <= S < W64.modulus /\ ct + 1088 <= W64.modulus /\ ss + 32 <= W64.modulus /\ pk + 1184 <= W64.modulus
  /\ c + 32 <= W64.modulus
  /\ disjN (S - n) n ct 1088 /\ disjN (S - n) n ss 32 /\ disjN (S - n) n pk 1184 /\ disjN (S - n) n c 32
  /\ disjN ct 1088 ss 32.

op dec_args (n ss ct sk S : int) =
     n <= S < W64.modulus /\ ss + 32 <= W64.modulus /\ ct + 1088 <= W64.modulus /\ sk + 2400 <= W64.modulus
  /\ disjN (S - n) n ss 32 /\ disjN (S - n) n ct 1088 /\ disjN (S - n) n sk 2400.

(* the stack pointer below the entry value                                    *)
lemma sp_sub (s : W64.t) (c : int) : 0 <= c <= to_uint s => to_uint (u_sub s (W64.of_int c)) = to_uint s - c.
proof. by apply subc. qed.

lemma sp_rng (s : W64.t) : 0 <= to_uint s < 18446744073709551616.
proof. by have /= := W64.to_uint_cmp s. qed.

(* ------------------------------------------------------------------------- *)
(* jade_kem_mlkem_mlkem768_aarch64_uagl_*                                    *)

equiv jade_keypair_derand (_pk _sk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem768.f_jade_kem_mlkem_mlkem768_aarch64_uagl_keypair_derand ~ MLKEM.keygen_internal :
    v_public_key{1} = _pk /\ v_secret_key{1} = _sk /\ v_coins{1} = _c /\
    arg{2} = (bytes32 _m (to_uint _c), bytes32 _m (to_uint _c + 32)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    keypair_args 29808 (to_uint _pk) (to_uint _sk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = W64.zero /\
    res{2} = (pkof Glob.mem{1} (to_uint _pk), skof Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) 1184 (to_uint _sk) 2400 (to_uint _sp - 29808) 29808 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc*; inline{1} 1; wp; call (keypair_internal_spec _pk _sk _c (u_sub _sp (W64.of_int 48)) _m).
auto => &1 &2 [#] -> -> -> -> -> -> -> hg /=; have hs := sp_rng _sp; have hw := sp_sub _sp 48 _;
  first by move: hg; rewrite /keypair_args /#.
rewrite hw /=; split; first by move: hg; rewrite /kkgeo /keypair_args /disjN /= /#.
move=> _ r1 r2 mem safe st [#] -> -> hf _ -> /=; rewrite frame_back /=.
by move=> x hx1 hx2 hx3; apply hf => /#.
qed.

equiv jade_enc_derand (_ct _ss _pk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem768.f_jade_kem_mlkem_mlkem768_aarch64_uagl_enc_derand ~ MLKEM.encaps_derand :
    v_ciphertext{1} = _ct /\ v_shared_secret{1} = _ss /\ v_public_key{1} = _pk /\ v_coins{1} = _c /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _c)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    enc_args 37056 (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = ctof Glob.mem{1} (to_uint _ct) /\
    res{2}.`3 = bytes32 Glob.mem{1} (to_uint _ss) /\
    frw3 _m Glob.mem{1} (to_uint _ct) 1088 (to_uint _ss) 32 (to_uint _sp - 37056) 37056 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc*; inline{1} 1; wp; call (enc_internal_spec _ct _ss _pk _c (u_sub _sp (W64.of_int 64)) _m).
auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> hg /=; have hs := sp_rng _sp; have hw := sp_sub _sp 64 _;
  first by move: hg; rewrite /enc_args /#.
rewrite hw /=; split; first by move: hg; rewrite /kegeo /enc_args /disjN /= /#.
move=> _ r1 r2 mem safe st [#] -> h1 h2 hf _ -> /=; rewrite frame_back h1 h2 /=.
by move=> x hx1 hx2 hx3; apply hf => /#.
qed.

equiv jade_dec (_ss _ct _sk _sp : W64.t) (_m : global_mem_t) :
  UMlkem768.f_jade_kem_mlkem_mlkem768_aarch64_uagl_dec ~ MLKEM.decaps :
    v_shared_secret{1} = _ss /\ v_ciphertext{1} = _ct /\ v_secret_key{1} = _sk /\
    arg{2} = (ctof _m (to_uint _ct), skof _m (to_uint _sk)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    dec_args 38640 (to_uint _ss) (to_uint _ct) (to_uint _sk) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = bytes32 Glob.mem{1} (to_uint _ss) /\
    fr2 _m Glob.mem{1} (to_uint _ss) 32 (to_uint _sp - 38640) 38640 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc*; inline{1} 1; wp; call (dec_internal_spec _ss _ct _sk (u_sub _sp (W64.of_int 48)) _m).
auto => &1 &2 [#] -> -> -> -> -> -> -> -> hg /=; have hs := sp_rng _sp; have hw := sp_sub _sp 48 _;
  first by move: hg; rewrite /dec_args /#.
rewrite hw /=; split; first by move: hg; rewrite /kdgeo /dec_args /disjN /= /#.
move=> _ r1 r2 mem safe st [#] -> h1 hf _ -> /=; rewrite frame_back h1 /=.
by move=> x hx1 hx2; apply hf => /#.
qed.

phoare jade_check_pk (_pk _sp : W64.t) (_m : global_mem_t) :
  [ UMlkem768.f_jade_kem_mlkem_mlkem768_aarch64_uagl_check_pk :
    v_public_key = _pk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5712 <= to_uint _sp /\ to_uint _pk + 1184 <= W64.modulus /\
    disjN (to_uint _sp - 5712) 5712 (to_uint _pk) 1184
    ==>
    res = rc (check_ek (pkof _m (to_uint _pk))) /\
    frameN _m Glob.mem (to_uint _sp - 5712) 5712 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (check_pk_ph _pk (u_sub _sp (W64.of_int 32)) _m).
auto => &hr [#] -> -> -> -> hs1 hp hd /=; have hs := sp_rng _sp; have hw := sp_sub _sp 32 _; first by smt().
rewrite hw /=; split; first by move: hd; rewrite /disjN /= /#.
move=> _ r1 mem safe st [#] -> hf _ -> /=; rewrite frame_back /=.
by move=> x hx; apply hf => /#.
qed.

phoare jade_check_sk (_sk _sp : W64.t) (_m : global_mem_t) :
  [ UMlkem768.f_jade_kem_mlkem_mlkem768_aarch64_uagl_check_sk :
    v_secret_key = _sk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    640 <= to_uint _sp /\ to_uint _sk + 2400 <= W64.modulus /\
    disjN (to_uint _sp - 640) 640 (to_uint _sk) 2400
    ==>
    res = rc (check_dk (skof _m (to_uint _sk))) /\
    frameN _m Glob.mem (to_uint _sp - 640) 640 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (check_sk_ph _sk (u_sub _sp (W64.of_int 32)) _m).
auto => &hr [#] -> -> -> -> hs1 hp hd /=; have hs := sp_rng _sp; have hw := sp_sub _sp 32 _; first by smt().
rewrite hw /=; split; first by move: hd; rewrite /disjN /= /#.
move=> _ r1 mem safe st [#] -> hf _ -> /=; rewrite frame_back /=.
by move=> x hx; apply hf => /#.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem768_*                                                                *)

equiv mlkem_keypair_derand (_pk _sk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem768.f_mlkem768_keypair_derand ~ MLKEM.keygen_internal :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_coins{1} = _c /\
    arg{2} = (bytes32 _m (to_uint _c), bytes32 _m (to_uint _c + 32)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    keypair_args 29856 (to_uint _pk) (to_uint _sk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = W64.zero /\
    res{2} = (pkof Glob.mem{1} (to_uint _pk), skof Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) 1184 (to_uint _sk) 2400 (to_uint _sp - 29856) 29856 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc*; inline{1} 1; wp; call (jade_keypair_derand _pk _sk _c (u_sub _sp (W64.of_int 48)) _m).
auto => &1 &2 [#] -> -> -> -> -> -> -> hg /=; have hs := sp_rng _sp; have hw := sp_sub _sp 48 _;
  first by move: hg; rewrite /keypair_args /#.
rewrite hw /=; split; first by move: hg; rewrite /keypair_args /disjN /= /#.
move=> _ r1 r2 mem safe st [#] -> -> hf _ -> /=; rewrite frame_back /=.
by move=> x hx1 hx2 hx3; apply hf => /#.
qed.

equiv mlkem_enc_derand (_ct _ss _pk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem768.f_mlkem768_enc_derand ~ MLKEM.encaps_derand :
    v_ct{1} = _ct /\ v_ss{1} = _ss /\ v_pk{1} = _pk /\ v_coins{1} = _c /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _c)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    enc_args 37120 (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = ctof Glob.mem{1} (to_uint _ct) /\
    res{2}.`3 = bytes32 Glob.mem{1} (to_uint _ss) /\
    frw3 _m Glob.mem{1} (to_uint _ct) 1088 (to_uint _ss) 32 (to_uint _sp - 37120) 37120 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc*; inline{1} 1; wp; call (jade_enc_derand _ct _ss _pk _c (u_sub _sp (W64.of_int 64)) _m).
auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> hg /=; have hs := sp_rng _sp; have hw := sp_sub _sp 64 _;
  first by move: hg; rewrite /enc_args /#.
rewrite hw /=; split; first by move: hg; rewrite /enc_args /disjN /= /#.
move=> _ r1 r2 mem safe st [#] -> h1 h2 hf _ -> /=; rewrite frame_back h1 h2 /=.
by move=> x hx1 hx2 hx3; apply hf => /#.
qed.

equiv mlkem_dec (_ss _ct _sk _sp : W64.t) (_m : global_mem_t) :
  UMlkem768.f_mlkem768_dec ~ MLKEM.decaps :
    v_ss{1} = _ss /\ v_ct{1} = _ct /\ v_sk{1} = _sk /\
    arg{2} = (ctof _m (to_uint _ct), skof _m (to_uint _sk)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    dec_args 38688 (to_uint _ss) (to_uint _ct) (to_uint _sk) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = bytes32 Glob.mem{1} (to_uint _ss) /\
    fr2 _m Glob.mem{1} (to_uint _ss) 32 (to_uint _sp - 38688) 38688 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc*; inline{1} 1; wp; call (jade_dec _ss _ct _sk (u_sub _sp (W64.of_int 48)) _m).
auto => &1 &2 [#] -> -> -> -> -> -> -> -> hg /=; have hs := sp_rng _sp; have hw := sp_sub _sp 48 _;
  first by move: hg; rewrite /dec_args /#.
rewrite hw /=; split; first by move: hg; rewrite /dec_args /disjN /= /#.
move=> _ r1 r2 mem safe st [#] -> h1 hf _ -> /=; rewrite frame_back h1 /=.
by move=> x hx1 hx2; apply hf => /#.
qed.

phoare mlkem_check_pk (_pk _sp : W64.t) (_m : global_mem_t) :
  [ UMlkem768.f_mlkem768_check_pk :
    v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5744 <= to_uint _sp /\ to_uint _pk + 1184 <= W64.modulus /\
    disjN (to_uint _sp - 5744) 5744 (to_uint _pk) 1184
    ==>
    res = rc (check_ek (pkof _m (to_uint _pk))) /\
    frameN _m Glob.mem (to_uint _sp - 5744) 5744 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (jade_check_pk _pk (u_sub _sp (W64.of_int 32)) _m).
auto => &hr [#] -> -> -> -> hs1 hp hd /=; have hs := sp_rng _sp; have hw := sp_sub _sp 32 _; first by smt().
rewrite hw /=; split; first by move: hd; rewrite /disjN /= /#.
move=> _ r1 mem safe st [#] -> hf _ -> /=; rewrite frame_back /=.
by move=> x hx; apply hf => /#.
qed.

phoare mlkem_check_sk (_sk _sp : W64.t) (_m : global_mem_t) :
  [ UMlkem768.f_mlkem768_check_sk :
    v_sk = _sk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    672 <= to_uint _sp /\ to_uint _sk + 2400 <= W64.modulus /\
    disjN (to_uint _sp - 672) 672 (to_uint _sk) 2400
    ==>
    res = rc (check_dk (skof _m (to_uint _sk))) /\
    frameN _m Glob.mem (to_uint _sp - 672) 672 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (jade_check_sk _sk (u_sub _sp (W64.of_int 32)) _m).
auto => &hr [#] -> -> -> -> hs1 hp hd /=; have hs := sp_rng _sp; have hw := sp_sub _sp 32 _; first by smt().
rewrite hw /=; split; first by move: hd; rewrite /disjN /= /#.
move=> _ r1 mem safe st [#] -> hf _ -> /=; rewrite frame_back /=.
by move=> x hx; apply hf => /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ Mlkem768_UAGL_Proof.ec ◇
║  kapsam ─ 12654 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  19bc968cf866795801da924c9e28dbd9f31cd40112425ba684cee0b1ba277aedd072453c92a8799c799b8c51075b4c1881a0058fbdca9d79ce170ed334080609
║
║  dc68cf0b2d192d5828a042106d19be657726318f2a920f9f3b0357ef4444a85b33a30f1f89bf40b46542a319f850da3484dc3413587ee84402573534bb09efc6
║  807524946f87e975c78db83558f2e97143855ced879e297f5f728802e49353d73b5d6d666165a0200919afc5146dcea110efe5cf90b663ee078c4e08d8a658d3
║  b24b9986a39a418d47f56be3644b88b8e71a080178629c73e92e848335a231f96f0ac3d0cbc17cd05a3d89691ec9c7eb5fd09c2ee1aecc41de11cba0d031f69a
║  f086511df706c5efb0b84576fd9a13b2a3fe2376369fcc7bfdbcae9aff35261d2623c9dd259b17941ca34717dc7cca69ccdfcdece827dedfdc39b0ceca50964f
║  25fa514a4bcf6a3b7f4030d4630108ef94bc52c046f07c0686f65e8e85610a2a6f88b61b91e368e0b25018cb91450051769e63b9cb06691329bb6504d9efd260
║  d13a97531789da4b88d53eb468685a4bbc65f58cc82fd6c4f39d67f5c53bcb9f1f507e9b0845ae4ba1e952681661fb703e193beb7f34004f193b81da643c197f
║  d94edb68d94e9a86bdb34866b0d517671282970e1dc01aab478586db29ca96bfa42ce6f873e1f67356aa6036f00b13f67fca73546fd5e83d0281d341a2280d19
║  d90ef226adf342123e6a77fe40716991e7214bbd3ecf34eac3fd1f185ec2774a630435561ab7b8f8b9f6f05fb785419de8119788be324e1de5fde1054e329813
║  5ea5b3968a59f59d44643d204ffca42c5da88ba57f69004949e95c97f478543bd525952e3bc1da8a608cf56fb17150228dcb001047db85e70ccda4c0a2b4b9ad
║  3ed2104a66f5e2c52fca35bc77a4f7656709025c68bd665b7ca889135d40c1141b82c0e879b84480307ef09d3d895cb8b38ee2430abe1903ee8d9e1cdb18145d
║  939857a49b6568d34283935cf3e8897f002ff3049cacb0d99b09c8cd730af545f1f0a1ed27647dbaec324d99474ec7d6389032f8d701e431e12b1e20ea3939c2
║  05dbb9bc696141bb4e2221e88d82e9776b32a95f085b478bacb421ce22f452364317ce3d149865e7b2f1c3fbc82f5d20d828ee75c11c402972e35ade675db9f0
║  99156efeff936975aa4c3456fe6c52cab79a6f86253818180b5f964a7fbecc0420e3ec06638656215f735d62a770ca9b01aec2544ab522d24739a23a18fd4150
║  54d91ae26fdb5e4757c73af69e61a4e15b28a35f50f39d26e3618830483ba5854f43382a9ded16c1cde1cee1115eade22934b504fedfa5cca9567989eabae551
║  fccb197fcfe232550ae5d566eee07cc4394d3bf2d06a58921368f9c69307c1adefb7eb3ce9575b113688a70716783f29510ff0945a6fc27eca4681142129cd26
║  9ef724203196ee033d620df72164e28c57e92462b93269c21e18660cf0cced676146411b4fcaa8673d47e8bf95f268a2690f97bdaf1df69b8c1e0f2b943e8c02
║  f2dd897487ed1e92f4f889161883ccd0cb4e9473b4edf4c795ad1964c59a15fd90358f9ee1a66a3869d0b5ec7867f603edb7849dd344146783b63c3eb3f09e0c
║  6962be6c5764675586aeb1ac7a81bfdc1cc5953d723155cee8b028e9e8f3ca9d9b1c24b8535c2e5d1e083685f256418c2efee9570077540908a4b36b7a5034f3
║  6ebb3bf28da6b6d2d508efc45e686f6d8a1d8d77cf1bb9c7557bb720b0eb40e5a1042c77ede050d119bf5f8226c41fcb4c489f3a861287f230d0ed679606ae1e
║  21cdf5f3930a1b99608dbdb100cd5c8876742774438c6bdb4af1da5fc4b7648e09c4d7447640e36c4ef0a740b1d948612cec1a741ad856648f443ed58d1f6338
║  5b794a11403a31959ec36e27da7216ad590d7f19cb649ff4ef6911e703c7a8b94624e55ee246dd583c5ccdf27167eee3ee701f160bb5ca84c82a4926c536e086
║  9b1cf8c4f7ca0090f203d75ad957959b50bb8bb8e8c45025f0e3140d026ac5484c5b1f7bf3e1abedff913fa1427c9bc6466f0026daa43b5cc04ed62c0690491f
║  9ae70d4a1cab8f05688550cef4470189323973975b9f075dcfa9a8d27df7c52b1288701208b63861748538435e5dadfc7c1a7e26e871cb6f22e12c81fb314b04
║  b3860e424ad27404ae57bcd8966054a7c536286e621c0ff2a5a80b590be4a5d710da22c9317664736f855b24ef1a54f97363d0c91fe9ddadb4459b9ffd0fca92
║  946138c616bae4624f7b73d79a9b1e0b9fbafd5d108fca314a4cb668b6ddefe638e398c2571ff86200a464dd119f654c42ee92c7ec93cced08e5e0682d1aa96c
║  2888016c50508c6f2ab7edf68b1bd5d1fb4e5dcb8a9913c8b4b5d5549de65bbbd9da98d5fc814c1b8a21a52b086b015a8fc4a6a735e8b0d48cbc575c666add8c
║  54159563223796908b8196475fa813d2e1af812581fb23f35c570e996a109d6ef24978663e2935b49e4949cbb8a93e02c472f606838c5dc0b9f90660ce8edbed
║  b8f522fa4a832851e8026d9cb97165b79338fbe06a90ef21d7a504a3c6ecfe52ddeadb06e8ceb0d72ae58fe6414a1e46940906ebd5d306c92dd5f058476b6944
║  5ce2d9fef07549a6ca28d8b09ac73cd0c98d3f23e32c4bad9b231b0717dc61ff113d5b7a8edf48ed21e1002fb9bb041aa3ee0bd97964baa7fa537b89e4150c23
║  5e46f180fc39f7c62c248d8f515663104df530fc46bec8bb26dea8afd846c175e2c9c47c05f57b3aadf985d8feb2657daa2b077ae05a5c37d1ed912304954e1a
║  ea0b426a9436b9e0e8905473ffe32f7af02117b1470005eb982192cdb2beed26639deadcea057c45e7e3bac0d8353a4d8e76b838485a725c7cf3904312ad30f9
║  cc98e27fa1a2c4f2dd1e23e9274b8c65c1be7db7756e8f5dd5af03b12716320aef05712093df8d8d8f136752d9028a3184dabef4b4b45eedb189c4ef18ec8594
║  b804293e23e85c068bb554ff55f9f80ccc1028a22b95ef8698d7edad915059ed3121c6e8b0bbe91f578fc4f97a1cfccd17de89d9cad06274544f10d62e11882d
║  2c901449009dda905d8583e71bd19c429b5d834a1df8d17e23f72c96762d6d4cdfecbe4649e83a6596ad2ceb1eeb1acab4ec4029e47294e15f03982de7dc93ed
║  ed0362b97929ef08a87dcae5d32bf9d78341e9e0fbdb628cfea5ab76b8f265333bf325c05362a41ee74fe8573d4907d5c2bef0a7f3ac59e32b5d0f1eda01a5cc
║  be901e94251ce2940e099f32664bd04a08058fbe739522e9f23a9d0d3d9ccb025125128416ff402d9e00c4885599fb011a12b7ca0708d04519e6b72d025f966d
║  11104062183e7bed42871d22ed3278aed60f9537a6e1b4dcd585cf951e075fdb2842654e4b85b1ffb641c5c8daf6a789ed53785aeb63a9e2fb70c18f7e2b24e4
║  f38c32f2caba4fc467166f6fff936dfb3a6fb79b8f94a94fe6831cad2c0faf1484cb1bb33d3c64f1ac4cd4f2f800fc45ee5b6fe0c2db0941a7cb0d341281eb87
║  675a9b727b4dc56a5eda1b4914db71990de6f4e441c03a6f14e156adbb1c9994b208ba29fb4188bcdacda440b01948d90c4dc90d5bbd9b40aee09941ca9c7d02
║  246d8ba8cbdd33eeb3ab8a9932a275d6bbad43dd299be8c07415dc72d49ee77349d195650cce2d25f65679ffb497278c3731a8d2e6c56ebc4477eaf21b24bf08
║  de4d3eb066ca6214ebbad473718f8d1a4a7c20ce8571f20d4f7d38849d887839f25df7f6c7f7037b321d2c57194b977d7e7574845b4ac435c66e4f656fa61a55
║  76e47cab31b5f02e3dbdd59429e7e251368c164164ada0934b6f318842f3da21cd69acf197f9766db378c40f43caf5387881b8f9237c8fafcbec5b04ac52daec
║  e219ce8cd1a39f9e8d1e3d2116bc1ecc5697ff808ea7f319361c32b1a627c3e686aa0ebc47d8dc81f0fe653a15cf8b9068fa85bdda007e40cd5fc410968b360c
║  457be5fbead0f6924ac0c1a8a6cf6f363e5e55721ff82d81007dbe2f16451d9316812aa4a3f610ea826e17e758ca37566564e0ebada6cb65c0ba84dba0108a13
║  0bf375584a77f1ad2d58ef5c814ebb6084f2b53b28c2571dee90e95f0c82f3d178493f18662456f3b1382c5c207fc659f8ec20ee9bd4be1b7048d03318143ca7
║  861af1bc3b98888a2970ae20e33cb7f37d34a5a0ff01d5e8687360454cffbf165a3e069412a6a77f53bc2f5839de8773d8b5071dd16164295ab276ba2a75436a
║  bdf664513752c21822ed2941e3d2e15eec72fc8baef8389e2b5a79ff9decd1f977ae3485bfa00a505295d2b5b7f0c421e0ad1db7a758aa1f7988015a2a2ee6e8
║  07102945e9205ba81790ac1ee8c72d9a2d6114cccb46132e1f4a5e20a8ecbd08d2ab84aa2e1a6515888cc29965d6a5045ae00a154998a059cc96dc2e6bed3c87
║  9bf2d98a3d10d9d30b6560f8f2aa4a97f256a1c75c2a62e617d6a7b07f9f5e9983491ffb07e9379d0f4d704d2247ca357b56b1e78af18edef513314fd0707e5f
║  da2a236a57c609459fd13f808da3158ad270042e1cce7b2bd0322109873327daee8de2fd7fdc8b826e272135ad1f70a9e752a0e314657e8a49b06e348286ce87
║  d46c234ad50dc90519b4f162169f38c823b65fca86557a4f8587a4d647be8c7c9d96c30bfc642c1b7ab28ebeee5d94fd88d954d7b2aac76460e402d0cd4eea69
║  38f1b4cfeb01ad92f1d3db95b04c5521f3fda08d3f96e2930bdc40d37bd2e3b6cf8d6a13adf444b148a4151c1aa7d5a858005807e290b3685575e4e01e44b124
║  cfcdaa1ae6f52ddf6d55ecde104e2c146badf281b32dedd462d533fe3c61e0b9969d25db84b5f24b227fbf4ad4c300af9e8cfd7f3905e2610bde09f42509a198
║  5ae1e3b1bd7523fe97318c0c701213ffb04eba58de128c4e9c20999befe45be52e5a6e2a8df670b24a97866485d1f6a75d1cd64c87379801e73c8c1b2df0e1b1
║  d80fe26741aff4314802e3d74ea6aff6bdeb89ad3f314a6d666298fb34e723a23392f8b96d7c9a31a0e40d5eb5cdd1650e350c47bf21801c4d543380c88b85f0
║  5e4e8229b81404c637d3ea25ba2f0666d5c0d006cf659b93a77e82a77e79f2913da046dbcb1ffb6ce94600305deaf328b927239ae303c5213c1436b4c4d237a6
║  8df1c31d7f71bb893e57a1f45c530c783469a78a65c147db550a2f7456064ad4181158d4c1ab880adeb38c6358b7156c26efd5475798bc0a6a15738b2de1622d
║  29462b51e42ff3d43ed4def9df7f66cf0ad97dfe320b3f70bc318f4ed881408e32fa077beaea41eada8a2d7c16e612b1071aec3ce31622102ff9595511ab6eb1
║  ac76230cd26977037d7ba09164e40caadcc340a00dc61771b30dbbaa9db990c9c46f6986432fb0979b4347f51cf37486fe31f6672ad5d963f8ec9e7e42092436
║  47c1947551c1414a353f67129bff66302e7f3b4aa4e52151dd7d0553bf9a6d5fcce1c41030fd40a7973f9f05aab041b819a938e246594daa4c06d35bac28689d
║  e567683f3b1d5b187dfe51b2809de70fea33617840a82f743833ad0daf405ccb27ccaa04d3a2869ad3dacda1fbc8343beb63d44acda3edd1b9834bfbe14efb22
║  2765f3d86669dda7bb6cc9923bff1eea147b78e6ee0ecf6c5ee01d3e08df1d41684c0f497b79caa4bee9a37df57bac19bfebfdcd74f3f36ea62db61708592010
║  c4296d6a43cfdda73c9b18d450b5a7dd91fae2e8f2173b0f3bf303819de23451189447c39d01c81927a3cfd23ea881e4a87e6c379265a118ca79556470dcfb82
║  61a5cf9a4e4b89e1c5de54b1ac143b74e07cc58d76da04e5cf5e0e16c3e6a7887b9642fed3d3d7277d338e121ecda14706ca15c13d92677b5013c5358ae8c6b9
║  4db2a6abe4e0623876187725bb29ccc3e629491e76528e83b534c1ed6cffcea7d89dbc433fbcf3cbcd5793ddcaaa072abdf2b35abdc5b204c09f97d8a4edc744
║  b5d457a7fa51ab9b491ef8a92e9a1f2b4a7ab0c7e004ac6f6d396ac8ac4624006054fbd4b0846559274e39e6403adb756090c9660a7e6a58da6920ee23583f84
║  a4c581bc7857685c4d0113e28c86fc31d1ca66602ea2a0f8f67ecdc461944a327c8c5908966b9657b714d3aafba2f70d75f48248b8d6d25840bed066a0a0df1c
║  6bc1d5cc7d515422429f0ee35df9f6b111d477a1bc67c6f1d8dd32caa0312e91faface0112eb2d502ff4043c3311bfb5d897711d3c6b92ed220f5d72b388c498
║  c6c21b051331bf1b86f7287bbef1dbf1d77c9dcda71673d4a08116eafafa575289401d1f8cdd5aa32ea218a135f54d209b6cae2392779bf8cfb4207b4ccfb9f1
║  e439fab52061c1e80c950ec31cf56c2fb3874106f32d9d818b3c031a63fea03d721e09a83e764f4f646bb9ee33dfa472655724d54e78fa1d0f63c3a7ee998836
║  c7e906f12733bba8de2ef1cdbb8f6139ae1c63d79122fb731407da503daf879410230e6d4f2618de4dd6272dc0fef6d0c5af15b95aeb11cfc6759c6ae3ba9423
║  353a6392a0aed2d4e80a1844738ca3a7aef51f829fb4b5ba2f4961636d9dbee93b3f50cae6f22352a6b0050e466a7ddcfb293f4bb7caea000000000000000000
║  000000000000000000000009121820262a3137
╚═══ 1 ═══╝
*)
