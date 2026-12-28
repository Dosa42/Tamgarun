(*
UAGL ─ Mlkem512_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* ML-KEM-512: k = 2, eta1 = 3, eta2 = 2, du = 10, dv = 4.
   Entry points jade_kem_mlkem_mlkem512_aarch64_uagl_* and mlkem512_* against
   ML-KEM of Spec/MLKEM.ec at this parameter set:
     *_keypair_derand ~ MLKEM.keygen_internal     *_check_pk = check_ek
     *_enc_derand     ~ MLKEM.encaps_derand       *_check_sk = check_dk
     *_dec            ~ MLKEM.decaps                                             *)
require import AllCore IntDiv List.
from Jasmin require import JWord JMemory.
from JazzEC require import Array32.
require import UAGL_Sem UAGL_Lib Mlkem512_UAGL.
require import MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof Sponge_UAGL_Proof.
require MlkemKem_UAGL_Proof.

clone MlkemKem_UAGL_Proof.KemLink as Kem512 with
  op VL.VM.kvec <- 2, op VL.VM.du <- 10, op VL.VM.dv <- 4,
  op VL.VM.eta1 <- 3, op VL.VM.eta2 <- 2
  proof VL.VM.param_sets by done, VL.VM.KMatrix.ge0_size by done.
import Kem512 Kem512.VL.VM.

(* Argument ranges: ek 800, dk 1632, c 768, K 32 bytes; n bytes of stack below S *)
op keypair_args (n pk sk c S : int) =
     n <= S < W64.modulus /\ pk + 800 <= W64.modulus /\ sk + 1632 <= W64.modulus /\ c + 64 <= W64.modulus
  /\ disjN (S - n) n pk 800 /\ disjN (S - n) n sk 1632 /\ disjN (S - n) n c 64
  /\ disjN pk 800 sk 1632 /\ disjN pk 800 c 64 /\ disjN sk 1632 c 64.

op enc_args (n ct ss pk c S : int) =
     n <= S < W64.modulus /\ ct + 768 <= W64.modulus /\ ss + 32 <= W64.modulus /\ pk + 800 <= W64.modulus
  /\ c + 32 <= W64.modulus
  /\ disjN (S - n) n ct 768 /\ disjN (S - n) n ss 32 /\ disjN (S - n) n pk 800 /\ disjN (S - n) n c 32
  /\ disjN ct 768 ss 32.

op dec_args (n ss ct sk S : int) =
     n <= S < W64.modulus /\ ss + 32 <= W64.modulus /\ ct + 768 <= W64.modulus /\ sk + 1632 <= W64.modulus
  /\ disjN (S - n) n ss 32 /\ disjN (S - n) n ct 768 /\ disjN (S - n) n sk 1632.

(* the stack pointer below the entry value                                    *)
lemma sp_sub (s : W64.t) (c : int) : 0 <= c <= to_uint s => to_uint (u_sub s (W64.of_int c)) = to_uint s - c.
proof. by apply subc. qed.

lemma sp_rng (s : W64.t) : 0 <= to_uint s < 18446744073709551616.
proof. by have /= := W64.to_uint_cmp s. qed.

(* ------------------------------------------------------------------------- *)
(* jade_kem_mlkem_mlkem512_aarch64_uagl_*                                    *)

equiv jade_keypair_derand (_pk _sk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem512.f_jade_kem_mlkem_mlkem512_aarch64_uagl_keypair_derand ~ MLKEM.keygen_internal :
    v_public_key{1} = _pk /\ v_secret_key{1} = _sk /\ v_coins{1} = _c /\
    arg{2} = (bytes32 _m (to_uint _c), bytes32 _m (to_uint _c + 32)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    keypair_args 29808 (to_uint _pk) (to_uint _sk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = W64.zero /\
    res{2} = (pkof Glob.mem{1} (to_uint _pk), skof Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) 800 (to_uint _sk) 1632 (to_uint _sp - 29808) 29808 /\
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
  UMlkem512.f_jade_kem_mlkem_mlkem512_aarch64_uagl_enc_derand ~ MLKEM.encaps_derand :
    v_ciphertext{1} = _ct /\ v_shared_secret{1} = _ss /\ v_public_key{1} = _pk /\ v_coins{1} = _c /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _c)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    enc_args 37056 (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = ctof Glob.mem{1} (to_uint _ct) /\
    res{2}.`3 = bytes32 Glob.mem{1} (to_uint _ss) /\
    frw3 _m Glob.mem{1} (to_uint _ct) 768 (to_uint _ss) 32 (to_uint _sp - 37056) 37056 /\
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
  UMlkem512.f_jade_kem_mlkem_mlkem512_aarch64_uagl_dec ~ MLKEM.decaps :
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
  [ UMlkem512.f_jade_kem_mlkem_mlkem512_aarch64_uagl_check_pk :
    v_public_key = _pk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5712 <= to_uint _sp /\ to_uint _pk + 800 <= W64.modulus /\
    disjN (to_uint _sp - 5712) 5712 (to_uint _pk) 800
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
  [ UMlkem512.f_jade_kem_mlkem_mlkem512_aarch64_uagl_check_sk :
    v_secret_key = _sk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    640 <= to_uint _sp /\ to_uint _sk + 1632 <= W64.modulus /\
    disjN (to_uint _sp - 640) 640 (to_uint _sk) 1632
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
(* mlkem512_*                                                                *)

equiv mlkem_keypair_derand (_pk _sk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem512.f_mlkem512_keypair_derand ~ MLKEM.keygen_internal :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_coins{1} = _c /\
    arg{2} = (bytes32 _m (to_uint _c), bytes32 _m (to_uint _c + 32)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    keypair_args 29856 (to_uint _pk) (to_uint _sk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = W64.zero /\
    res{2} = (pkof Glob.mem{1} (to_uint _pk), skof Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) 800 (to_uint _sk) 1632 (to_uint _sp - 29856) 29856 /\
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
  UMlkem512.f_mlkem512_enc_derand ~ MLKEM.encaps_derand :
    v_ct{1} = _ct /\ v_ss{1} = _ss /\ v_pk{1} = _pk /\ v_coins{1} = _c /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _c)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    enc_args 37120 (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = ctof Glob.mem{1} (to_uint _ct) /\
    res{2}.`3 = bytes32 Glob.mem{1} (to_uint _ss) /\
    frw3 _m Glob.mem{1} (to_uint _ct) 768 (to_uint _ss) 32 (to_uint _sp - 37120) 37120 /\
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
  UMlkem512.f_mlkem512_dec ~ MLKEM.decaps :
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
  [ UMlkem512.f_mlkem512_check_pk :
    v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5744 <= to_uint _sp /\ to_uint _pk + 800 <= W64.modulus /\
    disjN (to_uint _sp - 5744) 5744 (to_uint _pk) 800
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
  [ UMlkem512.f_mlkem512_check_sk :
    v_sk = _sk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    672 <= to_uint _sp /\ to_uint _sk + 1632 <= W64.modulus /\
    disjN (to_uint _sp - 672) 672 (to_uint _sk) 1632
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
║  dosya ─ Mlkem512_UAGL_Proof.ec ◇
║  kapsam ─ 12633 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c22d0bd84ffdcbeea2d29659d474a8a6d432d124712f8374c447d66ddad72234f9190514445fd9da0c98ef4bb3e15031eff71c34a1659c3b904d68e14cae4001
║
║  e8e25d82512ca0f9c30cbb0790dbe5b622bf27d66e973dc8262231cef84bf84f742a65ee7fc13e5ae549ce0791feb4d759abc9410c92168dae959a939d98a809
║  52eabe9866e2ecdfb82016deae84188f3c58c77432f1780c8707adf3f8fbb3019959bd40ae2e3bd560dce02c303b1df2f28f3066faaa15170912d2945df4e7aa
║  ee053f5528dc22d33651dfa7099c72da30aad19abe0c22bdf8ebfef44ba1fadc30877a7fc344349c3c9f11a5f5c89ed1e81a7bb95805481b1cb8ab63407f049f
║  6c954835fb84f73ab357a95e7b6e55c9f0722701ab330ef7898079060e3cac2b61a7d3a9655cc059884e6789d269f7d26bb59fa791ba9884e5ba19a63c2c7fda
║  b45982ac28f51e4ab0f691915ae6c5af73895c8092c1848435b2d301e97da3dd959160e82aa7d849f9815df1b3cd45079799b0594e5942cc606d24016b392828
║  497965c84556e728cab7a506e2bc46c2e9ac7ad695a47d4337187f50f250182f5927eaa01f7b66fdb7bbcc0972df2b8bfd30a43fe76b46b376d67fe13dfd5078
║  862a6bd01efa7fcd17347cc0399a5166bee7b55e35702ca74e28f109306655568fa5ee1d000975e0dc88afc7724f8ed110437083a6e369870af4a1a8e2193473
║  36978a121abba36b07e4ba29a8bb1a3c3da1b3bd21664910a5adf5b1b35f2cfb8dd5e9da2ce9e37a21193318eb9c49f7a6d66206e4ed09ce993ad213c5039b78
║  3d1b28b2a6788dc08c4e07cb1e065c5d25ac107ec76c24b2263824962562c50a34af5636f5fdeb4222bef9a84ee62084561a858c82de8dde5fbcd0c51e1a3010
║  2edc180f01ef843c0274519c1d5eb15c7d7fed94abf0532eb9bc2d2a594874c81694294436d2f4ccae965aef1d3e4440a325d6daf3c6f14e47c61945dc554eac
║  5c868951519096f9b63b15b093c206dd04058b25c946d07c577db4831dca77aead029fb133ff032dbe325d93520458cb979dbb41c4881058e219877803adcb54
║  acecb3e915739e0c0187455b13320c6f0e3e7a4ccdb31ce1f2aa0edf4cc625e5d906b9169a4f64b6655022830f708bd119a6e883c6bac5687ba8f28429c13de1
║  cefbde3c4ba24885998551c00e65af7ce95c8eea72e3de479fd9a6bb90b6bcc1f0fe55d356d4c95d380debc3fc01e80cf630807e9f282abd7c8c8ea5980a4d49
║  e93fb5e26da896102a1e47ecca2142bfa87ab932e1593f1ea12e8b2cae7b8cd3525c2728199cb62c208ce5af09781ea981e4088a3f54a3cbb432eadc5ad2f444
║  ee63b600c68608683d8703fcd933294889b546f8fbb895d6303508560f791b79493a2c1689245e3444822fe4fbc533ec7ece82ad14af4af6d33a03b32ed14e1a
║  d64d5c5ee077c45cc873ca017018912b15cb712f8a4f589e3f9c9ce2767f6514fcae6677587e2f5f177850c32926d764970cdaee64cf8d0a2c595f531709f1c5
║  1c1a60e3b2840a58c0e001ef4f24a1736c0461c03b25d26715e7177c00395a23fc72fd0c63a57637bb9c188793989a8ea6ec37f04ab3e991e83599914c4ee67c
║  f9dff2f34881c030ab9eb17103eccd6890c79b45bd3862771418984726c5307e488a50a09b1a1f77788a9ac79f9c445d60773adf6222400a153367e491bed951
║  3105299f5270fa2802b232e082241dc96ca0d120429b8f19c9b9969c48ef1f5d370e7ff61185d56afef4b09c61f01544b6180935e9a39477d6615abefc3c974f
║  0a982f81329bfb9cf0d99ced73075b6797d1737101a54a9f4ef12955832258c94928adfa3dc0f4689c4d71ed8350f257d191610a735774900a73faef6e6aea5c
║  05ba6cb3bcca7756d8852e8c4c39c4a15d6a0054a47d40c07cb65261fc2bbcf200e1d003cf10963eb6e4b4fc6980ce7ba1bc6ecc51844367eee753d29c80fb6f
║  b149699e5ef5bc42df670f6b1a0018320b8d5076eff5f2e0c7b61f91e7f952510958ea2530c451a3e70d8a87ea7949708930e701c841bed4ef260ca80b72a7fb
║  51dcaddf004bd9a9054856e63cd16b6b29cc0217fa7a43f012a31abdaf7f67b5b62e7cfa7cf46ed6ec77f99d6cdccef0cb9f79f2c325748899ecbb7a6dbab5fb
║  73e5ebafc97ea06f5be703b744b0365a4770fc0b5c400b817c59e81f66a3d1dd0b0f423ca326ecf4dbcc7fd1c984dae87fc065010f8a604a3e2a4bb43680c3a6
║  fe8005f697add6cbd4ace07c9dcef2a74e7cc97fba7a73010f9997c1688e9e44c675b58bb46a53991e2e7a8899cdc71cc323939ed8ea5e64a49d381e5882666f
║  1202e6bc3e24ef68f1e3296dd8007d704b3dc6429f98a29f47fa6c141d36da01d22689779040417781a84294119cfb89f0f4b1e31c3e74bd8f631fb459a51b71
║  aa3215d449e0d16949ed1149252f7d2b1c3a367dc31890ecae318e6b994ab677e60addc26009cf8e954f78d94db13ae9077b58940a9292ae186a25be818de78b
║  b54b000c9d79981612db0337d4a87e672249ea7c000a3f008b1f0cbec6dc6309bb9fa58dccd9f4a986bdb102400a09cfe3ec3824f63484ed47aec1e19d4ed752
║  b3d3083506a0aae7de00cfc503b36b80b6f7c1af6856f689ae52fcdf55dc66e6d387f0c6979489614cfe0d2eefab38674c675d39edd46ed9169c6bcbc7d5dcd8
║  4a03908b25240149bca4ca0aaa3b16e04c81d3e07f37ff52f6c406b3a37c18595fbc8a2aac2e826de005fbbc4a4521c13b16292366b0194858ea009e2ca3240e
║  54ed43361648985550c5c0f8d0d546fd50341c6a163a74f42e92a71979eccf6045e2890927a582818485e5c97202fa18a949673e4b18ba8bd7300d49de1d9b04
║  2838df7d64096ddc13fbb9ae89142a70abe0fbf3e18588947e6b712da861f26ad8c92a5cffb0f62246bbbdaacf33bb45b47d115400d843ffc7326de30e31c200
║  5a4f115e026cc6cfc1b66c7b32a459d76ab1967c8231ba5218f1b18f4548e840489f7388c70bf4f1c3eddb05092e95cdc3fafb130d2063e731d51341e3d80652
║  10c68f136cecdd3ee466fa552093059b94cff21f1fd76d84fc8f6004e1080be91257285b39b1ddf6c181e276d7ce7d3b79db4935f1ce8996927651baa9a960f6
║  92fc7260fbaca49062b5ad8a918d844a83d8bd76ebe9a43dac8abd84ecdfdbaac603d990904d8d40a485f43171f52a03670f93d8833f2ba6bff93ae6014e2a7b
║  beae32698b4326bac6e00376883b39bba41b80dad78fdb089d10de6e9cd478987734f462835087348a43ead8c235cb22851ea042eb6f44fb9caa5ff2f98d16e4
║  18f6aa3cfaca2d4789c7179961ea52a67edec17c5f7e0b681d4e0833571549d694a6eed81734f0316e53fa648d97d697255b84c48bc8fa9f75c42d43a210dfa8
║  7c99f4c4f28ac5cdb18bd06942df8857526a17ab561ccd24854f6d4e12827c56d1425568c4d65820749bb7888e85f99df86fcda3a2039c2c824fec0f165b250d
║  f62459ba05dccbc037df4cb321e7c589461b9e75646ff6c0b9d7e9b0165c3b0f04458578e1e9d96ceb3810bfc4d390a8dffc627f0d1b4571fd96415c85162947
║  cbe972ec625528935bc583a792b631331c7650a711262d77719a00a0d4a48547167b06466875df2a76bc3dd369b88b060cc1b5b069dbdf7642a8f1521b565ceb
║  0f31de44e97885b48976b4d45b5c97a6d1518457afe0edf9090b59504ac9560b98de58b7355d96e7ee3c29630e285a63f40e124615998377851107e26d72754c
║  9a247ef03ebde0b1b10c6b7f0773f7d755160274f3068e689af51877793f40a51e2c8733f60b887f566bb640060f23aa1d2a9d39bcc722401ce0b5e95276329e
║  0791a0a0ba20bbbd7c886c93661765a95ea8252ac390f95612c5a733bd2ebb6985f8c6a93ca9100d89b43da87538a3e8b5a7e2c68923da0dd96c72f5d7645f34
║  dc283e04b1b2467e67c81318857bd29d68d1c672c3a6fe7b2621207157469cb7559149e61c4363cc12d7547595a255fa88b903a9fc9bd53fa25a9b9d690cd1dc
║  49e3fc7fe0bccf5d7cecf863eb6e32c23094ac0d37ed55ba2b798b88468b391540ee5b1bdaeb592f726380fd5100a1da2c10afa872364cca0779f65bcba1b783
║  4fdbd961e52ede01c7380c5850783c94c6826c347c9f2b4f4df50477aacacb8217f996bde69e8fb21f3d3d45eab28a864399312b76f8cb5b62616eba02002593
║  77ea1e7dda205775f193d52d44f831383b3b06405af18693ccb2ee9c6deb6a7a2f5585df394ab4328d5c000448934b9db5c7fa222256b1c02e8529cc13222ab5
║  a4d4bd510597a6356c083b723d0fee2310c33e017e529a914b4efcd06edbbfc09f0cd49051e02493e33ae8f9fb394bca68fbf3ebfaacd2273dc4e22fb92bf11a
║  ea9633f28ac38f73662a80edd9aa3f93d5ea77ba4875e761e3c112db63ad6860f7e864e932fd5e830b48ab23926fd9afe11e85c3d2ce86ccd5bc514a1f821b65
║  e51e881202d2315898be568764157b7dbe66ff4ce11443a04fe1ed4e66e57ef02e971f9e4da3606540bcd63e76f7f5e88ce9114ee1f44aee1f43cb5a3e06b876
║  9ab6a473208fc6a4385fd707d755cd09ccd44ef758c39fc68b724b89fddafad19addf5cd9e419f3a19277e8de48635577be94dfcce1005e1efc1b55c0a790b49
║  8a9e8e9a6c3527c9032d5edc40ae7c2195b2dfe3cf11799c73e5862443e202be733770c02abaec232f4a2f0592197a13e238ebc5c02a3caa5f53f0226f77a193
║  4b9a45a436c14b6dbe02a8f0cdd2b7a3a9e429d552e75781de860236724b575e68dcd19ee4cdaddd5a01e43a5fb24ab996cf299ea836ce622d2cb447758036cc
║  a0869c7d0d01a8102e768ba42a60aa5413ae01736b973e17d6a0c38587d307ab10b88d3c3497fc5ff152b7ce8a9c65b3b4edd55bde932732072adc0f72805174
║  e7c02970f238918a46207ccb913e966f14bb20091af2a365fd0a87bd0f33772bb4170597c587d3adf9d7bd858ced06ba317fe13ea9c498bc0da3ad25aa343d53
║  2982b74f4e40219921f626e712285c70c72b389fcd9aa04c58bd0c84dfb46ea829609020381d9715926d5941792771a953a023ae0fdc0622997f2c0b33217216
║  cedb03725a3f731008cf90270a44e462526ee8687e57cf60c704b3cddea94bbf6c5a42c4784865df6a0ae5252f488ef0ccc5c4fe50ac2038e70f2e48675c7b8f
║  7ff37d8aa00eb90f83daf72d4e17f7e34e7af700f311b0a59acde34fcd6e05811a9d975f5cb95a06f47cf6fe66df6ff17703078b7a7980d0ac33524b266d9435
║  a33cdb7ccb4751bbeda0378cc45d054cab11ec263bb086cbbd4aa1dab30b33c4fae8309e4408eaeb7ef00670313a3bae30b46820e8089b2043961d63ec114ee7
║  485cddc8c3b8d2985288b34f917e60dc15a93e6984afbfd0989f6d68bb3fb53f400d9906325b0dc0ff95f2e4fc71438cc3fe7b5a3f268a0e3dd9b20b77ef6a11
║  b0bd54450b6b48927ce6901ac7f5c6be86d6afb112ff9368960961d483931dd3213e3d283dbd9a8ea16461145edd7b458319e9c99daac232f2159a4f8d48f539
║  436828e4e750e1f2513e05559ed3b6be9f000b4b9918eb2a281ca705215af60f27644419b233cf9f0c0bf473b4c880f6ac7dfb9e310d7305c8ab2167d046a9da
║  1ff61470b545a4404bef580010be386bc12e52ff3125db12c3f4e2780543ae66f718185813ad9a506b6b7d0bd8364891e74dbc61442dc70fd32ff865fc004410
║  d96fb87fe3657fcbf25845d12738cc47b64ad737107629c610678657a32d79abcb5a47607482ae3572c3d57671de44e6d2f1f2da3d98b6a2150bc83733791e1c
║  d8c2daafa966c9e502ae5fa5a94f82604c53da3ccfff8535463c8fad14278311f347e27bcc7e234873d586575d634d0e2ca1da2cf6fe83d8c63becb12f85e18b
║  532a78fd333f1003b6a1b1aa72d5313bbf91d67b405fc98f59a573b0077055a72107124452d440733da8348457ae86e3a87a3edcab488a66883bc364d689b01c
║  a33bf9d2a09d9f8d3733f079956d059b3f97dd096cd0598b966115b66c2986fc27902695539aff54045ed14415703fb90e3566c92c9c1250d1654ef7f80565d9
║  5268f72432db5a5281728795c21391a28f1cefbbe7df6e30dddc25b16852f7e39104634d291ccf3595ee56f094115b7c9bdb783b8f20d1d83ed6fa40bd7c519a
║  86253c8d143d31e30b63d2f0fd34e7231e5926fcb1c7552eec909693982d794371c6b1993cedcbd50e90e59bd409109d11dbc95795ca9eea3018485b1763bb4d
║  51471fd387410d58a82c35f1bb1dcd0bbcc5f54f9c43a8d3e6c51a098bdc9902028f2fbaa591db9d75e7d9b03ce56e73f16c41c71eb1a16ea929f0bf08f2b7aa
║  e5b5d50d70dc1e235ef0df4dd81cd1ebf17449103080ad3e266c638dd7dedbbddc759b5af96de374eea472d06350fd6ed037bdc75fbd00f76ee22edfd26a3913
║  243a3c4852696e8bcfd021bced1213627a7bb7bac10810203a7079a0bad2dc113d959fbce92263758a98c3f01824656c8b97bfdae1ea00000000000000000000
║  00000000000000000000000a0d151f252c3036
╚═══ 1 ═══╝
*)
