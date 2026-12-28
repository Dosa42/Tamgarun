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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0fc3b9addb83a4071e3b216a73b0aa899fcbf4f004e9d06750a106a0b2b366a7b92bfa3b92f36c9dd880da9f1be26da7fb02a8d174848ec19b021f7faead8505
║
║  2eaaa169f4e57ed23889055a4caca0adca0fa39e3250c9d43502debdbc1ef673b7a10ecdbd9a3a8fc1fd7ea7e8310684bb9e3ac9adb3381416e804414433bbad
║  d9639c2e5764d3809f78b3e616f331f7b276831bf1ddcb7a90eb7c81b83ac578681e8c761d84c8411614a2fa9b0e625b86b5bd80b6a97f8e04b66047189b9a7b
║  19f359e1af9d43df9cbbff5069d8117b5e905cd47f4c5313340afa03f3b0ef0021bcca8fdade2cc6225db654c5a7c9096eb0c4add8542b8bd4fbefe4fe2a8fac
║  47489995914610587eb588056dea8d71f04bc2209bc302b7496bcb1996ccd03d4a7a52206dbca07e976f96309f16474b94934160526621784a7333166759c10a
║  f78da705c69d648038e6147d8487ac7d7c60b8ba899333eab55b9181bdf13ed88cb4aad4d0ea379d8ff350e4a90e9f59caec2443666fb50b6c2e561ccaa40b2d
║  e720327a6a37a61c03e20ae0fd2a90b89100b2d93f2bf4cee91050bd3880c0bde8bd39f20f9066611f7afdc691e52b65f2730e9e8ea74653ea6a698d0412fe5a
║  9c78035a489823acdefc2c9a42d2d229ef2773bdbe2e6d04da04032acc58051e2360671a81a531f67a87864c2f1e082eb600baad64e6685bd0f48a796b6a847d
║  2b7cf0c3203f28c32cf11ab0c8f33f2cd0cd596d255a73c54c1cf0891c2a585dde764062f9d67d99861bbcad7a3fbe2d8455413722cde6a5eef7be16be7c71d0
║  74fbe1bb80dc963dcd8911dd89f784dfa762f884976d1d003e8681f8770d2fc6502fa470101bd6b3ee4595bddb0ff5286b81dcfffcb8000c4e43f53200436706
║  637c16fb46fb323064f58236f010d7f983f343ae2e73f9522da5f9a052563e4043c8909dfacaed917ee7a5d891ea531c41ea025e9340b91fd1c00177c057ba62
║  06c870fe00de66cc1558068a7effa257ade255eb179c117db8fede696bb90163f388510209e103bd7aa505562e4c3f5a55968f42df001886c525679a9b915e32
║  f68d211d1b8368e1a22c938503ab2547f8e4bcf3327d4ae26ffa083e4fe57ee98eee70dc318afa33998b11811011ed06c02bcf52e908bf943c8c17820bddcbbb
║  8fc528a0547ac3925c9e15cae67152084829567806b17504b028dfcada744d0fd083dbd9e67a2fe45392ff5c556ee3176e97aa225979b4e104aaf7468a2567e9
║  c4209b863df544c78d5b9689762a0756546ed09c86e969b37a8f219dbc4c517ea85c0b9470181940221f3bbd87c954e3a964e49896fabe0efa118f5e32834777
║  1eb733676e2626453b5d7cc4bb3999495e348bfb1870c8442055cfccb210c801d4e59ac837db3813afd89a99b231df4f4ff62ef76f677ce633bcace3b883842c
║  4dae7a200ce909192d71d9c14a854e11c1363979dca0c22ee13b70faddf226e915abae94846ac85aebcbde926cbf421b9e1b9f79509f7c681711498cbb6c5ca4
║  8204fc5674d1a47f960d7d274edd3ae1541bc05242fb0b6c2aeda3e2b31e92ae00ccca3c444c88daf9a2bac54f6bc23679b121c1b77c4590d99b6d2e24615a85
║  7b264ff867f14c69d9c6eba54c0bbcc1c0624404acecfd988d2124be0a82cb7d3aa54b04f9375b2375e02cec7cfa654dc521d193dc5298a42d8a004026c6e8f8
║  4622a3f0bf5b80bad4a885ab0634ba4f6356ae3b21a5b94966c201dda8b21ae02f7edf32f26f0e1b18ff0896ad967b4f7c416a4a833c01f2f123f1a17d9c54ca
║  8b23d22997d35442551ea93797845d2ad13b98689092e0a127ca2a38d37ffeb056c972706f0d25a7823d89f5c1041cb93b6e58dc5eb1b96fdc4d40917ea1ad7f
║  7df79f3b26b1bf5b7c888406d1eb397d7dd7a7ccded423071c53e5027ab851dc41e9c6ff38110ed6d73281af6e9fa2ecbde625fc66040e750e889d27ef277df3
║  d82f07e86caf22fa3249ba80a8cb69d5d28bc4d2bb02d5d745812691298fa72f1ba910ef4f308d30013976763b6529c4b64436836fc2af9074eadccc507ba4f3
║  4002da3978f85bcfbc6825afb5cd4af853312d219c5b71749aebb850b436e096be0fe524a4ea49faa5e164ad12d6db64539ee65f90ba2b306cdb8f4515d3a1cf
║  8c76c63255fd26c7c92671e41b4be0a844ffd0903d6e3bc5d433915406f4ebbec13962f428a3afc2687f566796ced5a7d167ed54ff8fe61540b8d9a14b1ce131
║  6a8fdb157fa13ca480a2db6e52a79bddd4fcf0d9530947660a9a08100f9e4139d6b67640d5a140be5826b4ad6df55e627d617a7a6c50c7e6be3015045ce4abe4
║  5e82c0a6e29b8f8509b121000b7f25aec3cd16d80e30090749851c79bfbdc45fe85fbaa74ec2016b4268c63f6ddbbe526934f46afacca925b557b3f16fa104f6
║  15644176dc855fd809bd4170c022527705af7b93bbcf4766c1887ef6f6ee1c93ec89b250598b6a05648ba54473ce7adcfe4f23539dbb4fcae8cc53bfd2e97fce
║  8b5156617e932ae7b50d4e5cb4130805b5ae6a937136a4a974d9ed81c8f6b8195f47eb822c6779bb61468d0f730b86ee90d83e34825ea36e16f492ba1c443974
║  776da0f5c8713a9eb58ca2ac5bb9baaf0dbc3fbb36dc5947733984e583f07598602d08c9330f7d01659e964007b0b45a663ff1b0cd64615234e768a4e9aba35d
║  a9de26f0f4b45d9746874c708e754c306de4f7fb0bd8d933baa0e5ef5001f5d715ed8928603f6d0c8bdcfbf55231527571e02fd36b62fb1617c6359c706be87b
║  07dd0060bb898a79b281585e067fe5ad1ec5798cda4dbcd5a30ab099965918ddb5125e9012289aed2086944c0db79005cafc711ce774d10fa8d308811346d45e
║  f5971413b5846aedb0692fb16e7a3549402d8b21b67a3e39031da4f95b6b9ffd7cf36da9a94049b3ba31935e772f1db6f4178e63f93b59c6f30fbfa189f68345
║  c47842bae8f719a6d233060f67855a16171c6cdd1929a1d9da5b41843ca920be7b1a19ed7b84a487fd2aa74f0227afcc49b31325ad049aa70ad94f0f8126dcae
║  7f422a4cdb14c63b2ae567431aec8357ed15d4460aee00102c46276a94a31f656b8bb9915b63c46331d95c766551d3ef85e9b4dcc67a019bcd89aceb8ebca272
║  3b3dcbce6c7217b7cdde5c7d5294d856bb6103617f39917558006f03adb8465ba22fd550ba35d5581f7f2940f4bbf481f8c35abdce7ccdad21cf9c1e105ce72d
║  fa47f545e9c133361a1452fea27fedf0991525c8ffe39bc59db42996ae0291f5e69587e47b864684c7572c129caf31e56bcc2a5e29b2083d31e8d2a1e5fd0205
║  235e16fa835f978f19a85b3905053c0c3951369135931700c25e6ebec8e08d839eedf896cdff63f9d92c9cff7bdf177c42811792735b0a04221bfd0c77436ace
║  94be96e7488e3b8f553e71dabb584e81aa0c297ebc8d17c2ed89dc373a454a60430315be3bfdbca09fda51363eae3abf23eef29be732e1c78633e1de2dd3ea43
║  179c650355eeff05e28b78ce8b15e4e9ade229ae10056904c301679e5cd57281e33133f32a580f93d5a8d3f15f9a43d66b6c3d1ec2d96d56d8db6a86c02dcbff
║  0a696298a258e5accf5fdd8d1cfbdfedb42ca65e16d63b5fc6fa52c9f7c8f126b4bc996499890da4934c115643599221e244f9c54a329d35d7d6fd594d50a28a
║  fd673a3671ded9c2ebc0c12d818b3bf1d4bea1af8f2fb01b4f320ffb7bebc711889184f8070c42358b04fac249fc26712ac6bea1bc0df12ec1ee6bc2e9977ae8
║  c05cf5e0dd48b86f4b365e2f00889febabcffc6081114f26225ba1e5d1f4ca96fbcfe63bd9904e64168c79e0d309d2e10b03fe27dcc8cc16cb5bbc1e773fe1fb
║  9620389a69a8cae730d34822430e658e3c73f28c70927d4f9f04389a9dad098b161b1b327782fc442ed0b046b09412bb74f9acb2c38367460ce372124600104b
║  22fe3b8caeada464753c5f27a79585c524ad886b0a309aa582dad1470c5d17795a2ec88034e6123accfcf3da695e7880ff45e6a2d8992fdb79cb041c6fa3d2a5
║  13b17d59617cedd5236796c7d75e6b7cb863abc382ae012739fcb1832a6c809e86e842726dd608c76bfa82b8eca3c55b2fb9bfa3b8a0d23d1e5b68ef1589b566
║  2fd942cc97caa9244380ed46cb72bc0e995ae2edbeab1efb66d4da290507467b9e85ce0e00ced0f973314699c786faad745141c7d6e6e1bb3fed2d2468cbbd2e
║  75bd3dd562402037b5757d278177e74913e1e1bb2519d542b02f901d5933161f537f1580568f64a89a48d198749dc8375e582649cf2c33ab3909972228bf7bce
║  e32129b5f7abb24e745dafd1748bd4d98ab2094e9bd9fe0e8ca090e6116542de2fbe5ab8dfc5ee1711b4939b7c87e7c7f7d0860228de631fc61f514c1111e29e
║  928b79b0b27d6202d5637c5d91796e4bfd443fe2432939c8c90afa589b60f85549e8e60b545699c1f2a97a06644774ea5b9784c30e29348071522ee8bc071e81
║  5dda91548e4944c6bfc11f96cbce4635b936e1952f47418dc48f2b0d658dc56567415ef94905cd091eb3010fd4a3e76db6e0b4552c952b085622975a35e1e667
║  142245eca5c65840f26c9f861d1a94a17273c570c6ef7fa2affcb5ac3137aa6567675b2bb22b2c14d46786d85ab261c341d2acd3345592edfbb845a2119d409d
║  0b1ab959bf121af3636c40773686e24e1e35b5c03c64d5eb3d5cb556ee147f3e0a22b87a1c42990983cd050a6e05ddc6fad73a1e3095c163ca94d42c017da477
║  146864049f435f979b45c5d64aaf9d1c711ae9de7c0bc8c2395975e603767000f99f29255f87961854280c3f7e65e8a1f6e23793d63cfa47896f9f1160a6c31f
║  8c0688cdf38c9f752a86d3d9ed33d47e24f464b4d1ff2f633c0802a331e8b2e1542043e136c0c0724096d45acc78ee0699f4ab0f8c147031bf8c537009abd20e
║  d5204c555660daa91b872e2dcc3b6ad8e36639e560bd6d968fd2be4f1ecb633ff515802f086faa7ab79bc353324c360cbdb00a6004376d9b5e8f8975115aa25d
║  9fc81cdac084ff812de57bdb04dd951c9824b33fdafc42582a9c3ba97a269a192a17f78539ee99eb4a796a4aa62aa8e8d0cae2428a64efdba097ce95ed455e67
║  979331327b7102313a9d050d180e67a6a5b075132e38bac27a4d955632f5d2ee48824808ae937a3d7dfe6c9fa8e88308767c58af29a499b61924809be0f9ca99
║  ad783a05d76cdd53aa8f5ad8547e93090f5990e3706bf2bfc6ef611c28a6a4781691ab68c77cffc2391a24c8d0e00acb2d6eea4284485c9c844c91ce1bf1f5e1
║  da5fb564c8ac95882fdb1103121beae18c88d85626e139900a85a4acd7b09586811e435e1846a7e8d6f8d3c342bdb5b5435baca00a541b531a0ad4e40ec20c75
║  c162c6f3655f8e3aaa04ebf2fa297a862c442e444e0928248c75c4345884d0d395fc071079d1081d6f93762938e232e2f10a0a3ec8dec0dcb130e309fab07428
║  26675d6a859cec4dd114e2081a2361874abc8069aed85d32ab85838c1ba80e836e7bc603f23ed66448ec8b4647114c86ee0df2b9aef0a792a64349f95b755ec0
║  27c6a7f7dfa7780ed06a805ef46597983358a7be88f31dd46c33936fd0f2b1c04b07f5911173f54343eb96ad5e4d5a73644d7e969298d6c78aefe81d78d51da1
║  5c061501b7ed512bda5774c13018cbb5b5ee58f160632af0e95b539254bca8a8d17cda44f25199db7215865fc1fd1804886cd494c8df128ae8ed989c3b8fc2de
║  6be559d3ffd674d1495957e16a1413461699092cacb7f3a2d938195b70482e487ddc97f22abd657c9a0d29220afbb4f9668e6c038c071b251d6404008fd1c804
║  37f66c4e5a3a2088d7f3ac421ac125eb7fd66196ec100cb846b72b1d5927ebc50e682c137f7bdc5ec3e3c75aacb2666df032637d614790695276cbbc38150282
║  687276ac8873eb37f15bc6dd70178346b138939380c35c8aee40dd385c1c77043e894971851341b8dd445875fae9e527099b805e320d7efa2a32c87b9e4a9a1a
║  4236344a2a9cd4fd6637e0c7d216c68b589859e3e368cbaf9f169cf7021146856cd8cb210ac8f86c1af50549aeac3d7d2043a700e519e83cf49bc7862a46ec2d
║  63ebf44e92cf9c28cb73b1d572e932fa9fb9ab2e57d6cb188a87a74d9fc2f89556407615556fedc2b3f49afe5590ce25cd57da4b6dd6e936a3f734e4148d7026
║  be830c239bf93deb31682f98734b0da1f39e913b53e57867ab8eea51f5d2202e220ddf9ae44fd0a4ef2e7baf6c65310b9a0fe476faacf4ca8eb055dc375d5e32
║  bb0adfddc823bbba220b9689d472a280ae878bdcbcc7c877287937a1b3b2f22bbfba51efaac369a7170eb090301ffc035cbad22798b0b54914462969495eb0b6
║  68743da1916ebc6d28204165ccea76f82f782b954349ea880cfdabbf0432f90414a954900ddacdb30e164ca52bea2da159a5e1a5dcec47fa5ef6e737f4ba7af2
║  50acc9e01a3e516b6e9eb3f8fd2c344c657c80a8d4ecef19234249787c82a8d66f7eacb7d36490989d181d253667979ecd141e3e428cd7ff0000000000000000
║  0000000000000000000000040d172025293138
╚═══ 1 ═══╝
*)
