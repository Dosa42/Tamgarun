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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e1439f9b67281dbb64504efce09a44f698cfc3150e6b26e624985013f0eea9cf3da01bce5d8a8476f6a5be943c1666af14e97d69ff39b6aa8a42bb2e76de5100
║
║  2eec1c831eccf3473458ab2217dd7708430d1c17093bf4721ae01e31193b05d1e55c2bd4c0b29ad407d92b96484e33ce4cd5e678c400ea81ef752ba74ee1e20a
║  e7954d914a55cc396b887b3eeca9729e898ce445a06a00528a8886452b76ec7a274768000bebcdda2728f17f72d5a2f3a5b393086fd02209835d475c7fbb98e0
║  97989fbc0034e9e5beb6a78f039f9ba8670e673fad43305563a06cfa815ecc8fdf9a0d4f13f9c947be088ee3a7a99961f5e4540565cb7c76e8673b22e2d6a013
║  d0403432796392d9fed5c04c9e6716ecc64e7f4fc99d7667131ddb20729a1fbc3e55e436a33ab54fcb597558df36eab0d855dea0c116412a6cfb579581026fd7
║  df73d312dbf215240d509fe9d20470e6ea992c0dac0fa9b76690e5d18fb75751c201450c6462d17965c817ccc987a7b2b0239033f2aac19f2679cdf1446e7839
║  a649086473dce454b2a294b3541d32b92e0cc271869ce2c3f6c7b3d92c4ee82d2723b270ca2aea830f71637300da5b5d0ba7d4d70103cd9944cb3114eb0f4a02
║  eedab204602dfa9a1313b63408f56d057e5cee6afd77eb1b2f2d7fd53b877b8611bf0b7dfdc7cd17ae80c328830c61ff45ae6ac7d424074b39a1ef55911ece04
║  c13642add09735620cd42e2267ca40f9221631350f8d047282e3d8b930d47f1d61c4fc4bf7767022cb1f4eddcb0871b7a071598239f730eb18e62aed0be8d2be
║  6d8055d7eff58c124232c28e9b496f821c8ae205e18bd59321c8325361b1fc1a67636dbb1cad38c5199c59dfb6797676f14c42f3cf40ae3bc9fa7c2d4602fcc9
║  2c3898896a4abba37f63359a3454c6098bcd8dd25bae4f6444986108855832e0787914fcb28ae1f432990d44a6380cef0ba55b6ba5eb4e4a395f431a41a549f1
║  f03d3c8dbb6ee412f0ed84d3c28750fa0fadccba5e91d00ab251725b1bc17977181374371d665ee02e799b2fe1732798cc116ebc6b165247cfafe0873cb7aa58
║  8f0fb60f20204850b51a7ce4c7c413c609e81e272d95f943c5c9e6f6011881e1f1223a18895f1c39632ed360f10497f30aa5d2b5fe8fb9dc142d681ea78bfb13
║  c05095db46f644e8837f19765a7d36be6395664c26b884064cabd8459d44e1acc5b75c3ef2a27f14133ca4cff261a0a64866001843e1982fdf06c18e61f3ceee
║  da651b3da9cb4c75b81740bde99ca7899cc3e820d880bf927830ec9d9719c9ecc16badd2007817124e6f62662ddd77c9c72f7d5b2a86136cb788dfd9cc6b494d
║  f8d546df670aa2ade2bbd1d6678535ea92e81e7858b3e1daf36e345241175528ce1b48dd12429b35e8e145879e382b4dd15faaf24214a53d7835ebfb3d59df7a
║  1929b5bfdb584fb73911b062062bb7464d165353c56213d9ae6b0ba86917c81ba5d50e435047b4fcb9624f74cedb7a010db73db66e983e57923a19bfec3d42c9
║  f7cced6d66e82ca27065e117d0dacdd4af4f1dfa3ce7db26a3e68ac6c4d40c41b4ce9f3bb93de3f5c8dee53ad795f403ea8f587d6cd52b86f9f55c73af2cab0f
║  dcd69d79f6f63039e0ac49fea9aad572477befca3e62f3ba04a2255d2d14d7c170bce5db69808f4cb0fe0c2fd8899a725efda647bb4f9e838fcf7dbeb1144b31
║  91343156e15864bec7cbe8ee96dc8e66f88fc841e4b44a5cd584b2fa78aa38194c0a38bcc8916fb1d534a7e01fd4d128fd4b564096b4c04c40ec45d74e50078e
║  961766076efd3f5fbfcbdd8748947f14fe392af3d708c35522e1829694dccc667e147403084a62d4a53cc961b4f027c5e6e94f16e815c40d79a92776b655f448
║  633fa6ddf526aa23363b86b4ff76d8f116661f89e25cbc6790e1e3894f903ee70d927597601cdeffd313aecba83de73be844345033e70d01036691b9aaf41a36
║  c3b163e22797a907e3efaa2c9e73cb1f1d07caee096a4395a5cf35651f5a17f31874cfb127839561174e5d8c7f5a70cd082dd7f39fe9f676abe4d2ca7e8ee4a4
║  de7ddc64b8135d08537282e40a9b403c9132ca4d820b33d41596cf18ca3f7fe4d3ae56b5120c6dd457ae4b7e22a1f250e22d275c525e2ace7be859d4c0bd3cd7
║  4305697c13c702c1eaa8963e61e21e666a4acdffb4c4a76bf9b5d1add3b3387c51f64d10e2b6b70ef3a3fa2542bb9503d35365d73e7461acb382d7540c2f903b
║  80311ec33c46a0996eb8bc1b0872db06d0d6b9643a3c819064492e1b98c8c01f13c26342181ea568576975cf9971ea24c626cee30796ee765583c70d831e1018
║  5dd3e0c0bf4ddd8d0b0b409e87644e5f7c4664036bb7ce0f92b93adb8e056507ee232b8a49d2fe99504ee7ed550c783299db723810fb1186b1f22c9fd9330a27
║  b54bdcc4c525808589d6af437c6f9e528a648926e46b5df8984b3bd9562b485829beb68a3f96d67919da27cc80a8100c9ea65a85ed658b711d388e497028b685
║  e857030650caa6ca1829332bad98b1ac248f49b3f043dd6615b21a0d4121020302ee524b85e563674f075a7c416baf959299eab975b6b91d0ded61fae7be20a0
║  163cf3ee55d5b366066f04432bbd9c8c8e7e05e406d3b346e41561346826eb936f4c6f93db075fe923bb18f6ed939684aa2d506f2c62450966f99fd7df6dab91
║  c494e94e6c9e71724d1da0ead27b1c14b386595c092b8807f25a77d6ca536d938a52b1d93d64fd7d35559594b97c3407ce8f5ef2cf1583ba574f67e6c6ced7bf
║  775196f5b712b7c686e9ac33d5581ae76eded55a4c59c75539a40a211e5d7882ad80bb2213f6e52cee3b3dc85cd989a0a7dd9fb694b59e1764ecd563f45be2a2
║  4d726976e3d18db91f2dcf467cd41d525a203da1de9c85d8b13483bd3ef2cc853c8885319d24de54e07286c8f3fa915ca8c8f399a94f2a8296a769b7367344da
║  4aee08508b25482e0903d7523897448f23d473c073cf706abbe02c98000b812340cce800206d20ce6fe99bdae6ce58bfb2c0d03e67cd0fd65dc4ddb32255267e
║  70e91e61f031470b89a19b48bf38fa1844559457a6a84b07599b3aefed53aadae235e61d3b7659733ddd345b1f1a02d45c4d349b25c9f738688ceb05c1e5e003
║  63a279f32bfa8fa556c08a622612bea32be546ba61c3855cb31e402ca0c05e13d2166f1e42324f09f1848373fe0b3552f8035b98858834b12819d946d889add1
║  3e9fb656bbe030235875265064b0b248ede05154b0a0864d578107931e9948bf62cb4fa3dbf1458acef8638c588faa6ff55cb378a23be585d67fc41588426593
║  8558683a9ab4d76646b4aa6ec0ba6a4d312769bd84d19a6e9be26f730dd0baad5064d305eadbc5f1decabba91d5b89b05acf6a72915eff51f0f82a3e7c3653a1
║  a7c092fbd7917737625b6d9445855b3d2198148e0e576ef058bdbd239413d1055b72d3e4b63edca4ba327ef25b25a8602e5879d5f915faacf6fb8ec2f113e1eb
║  5451075629190f8662cf780673127c0762a51850a3a94d84c3c7c138dd738efaab70d6b29365b0007055897bbab130853e81f45fff82b9eef08fe446c610d8cd
║  c403e550e2ff2ab36cecbd38d8414ded04b48bd250778d38d3a72edf66453fe7ee91d95c471859da88717d0b055dc4a6fa1586de405671de6f08bc760466d49b
║  987f26eec7f44c8984177696ab2c3fb5d132bbed2a6731a9b508a037ef2d8d4bdee279f0759054a43b22c32646d83453a4a0f33c01ce6218de5cf0ef696e6b65
║  d3777781c73430eb0ae990e41325ad2a5b7f5f383956ba58bc81b9ba3be1d4bc380be3e2958db27dd1c27e36ae50749ddd6fe8a060df93fb4c53f27ab8bec4a7
║  fd175da1f225f4c0eedcdf09e987dafde33df3ed308674cf82a5d61a16fd978aa565dad47cbcb4e2ef1cbf54d23f833c94e174a6f1adaa5b65a9f5b8bedffb77
║  74dbb3e3cb8518d56de3e70f9d89f1c52c198531ccff3e2c371241174a89e0910805585d6253daa7c522c749c6b278d6c9ef260e7dcc462b448643c0eebd24c2
║  68a4fd9ebd08f3d2159794faad06a322ead64e69d2faf812481e86fbd85c308e2f000b5b8282646da32e15586e569c432a45dcdfbd4654c5009a6c4a49dddf8d
║  bad506172ee1153509dcd86ed3517e9799bf85201e9628d011d6c7848c5ecb2569810c7b0b9f04a0c26faae3b8e508870ebe3a5e8bedbef99546480295a439ad
║  4086078ffd6a8c4145e6e05b52b7677ce240e9c88801348eae29df0c48f2133aa66b4f4209303d9e564a84feaf32736b5e23a46ef3107a3dbad916f8050b75db
║  bc2e5895e214aef019aa9291ec9474912bf0a37ea847fb7140634048461f901feb25e8a31474894dcbbd91b5beb3ae2c1fec056161a56cdf448a59351d7e8bdb
║  f30b1f844ec4596eb7a907f44ad0d0df94b3d5a759129e2b31d5d3381682eb82f26a2305d71a7ed689a668d6bef64f68a079e92d783e7b450b31f4ea7a7f354e
║  9bfdf55ea328716af466cd6575b98339047044564b3d78e731f46dbff15fa354f07ec7f3352b166daa8bdb295123303a49f8077f1c6ed2017deaa44fd9a927b6
║  865abb7ecf7bddf42fa5cccd31f6ad0c8380fbd35d941acff2b03d249cbd61eaa05f83e3ea054551028dfbb23a351a36958afd2e3fc6cf04cd0a478f2cdeb6be
║  a6df67339a29241aeee10ca3af4b5bfe92c95479a830ea13e7a8e9b22e06fc303686e2c9f2bb764d38118ee8f5e57d050ecc92d62bc924aa5e30033340c1b4ff
║  e941c038a2d50a2bb430f0351812dc76d4ada88744700c376049f316b5c571eae52275d41b098126c90d339412a4ee497dd45015b977713ace1350d5919f09cf
║  4f03b7bd7a66386afacf626ac5be8a3df1ab3532369f76c71d7d912d95800bec8984d658616a4c662bff753c1361a945bb3a97e840751b90146705575ef74033
║  e1752028db7133ab3b1ea854473ad214d162eea38fb4a43b5d025434abe9344c81a489287278277ddd6655a8034bfe009a0126a9a767fca244b9d27d0562ee6e
║  391c16560fd1bccf5a93f56aa41fbbfd918c4859a33fee3a571495fd6edff752b2b6b2f3710556a1fa8c7b2684e32181e73a874d842917bea190065b66e256dd
║  f4d9672e21aea4d0492e10d203d875f63f732345469f94e67437be5ca4032e13875abc2f284773b3a01102947df67ad6e5b3368479f7b44253d14fb9768d733d
║  a4dd9fad9406dfe67e23ca0640a676005c5047761abb6a42ab420924d7e59473b00c70abc389911171709a24ad25cddfa138eb6a8255b6b2bca3479133f92b51
║  801ff6ec0b85426508b6af89f79b3e519fa430bc17fb8f5c69364abf9a0dd6520094b763f586182f99b1083f8d3e5cbd8031b8112693647981851dac5bc958ff
║  87b66bc35d173db55bad80b399b5c48884f29fec9ed7b89e1b225a6e9ee17fdbfc96817a77c14b39fef7a5a01058f895e1c6f82dbb1899adeb561d4b68b45b19
║  74519e6612762a4962a234b9dec980012533a44069652b75d0fa3d7bfcd417198a21e909decedc3bf3503412028e85cb4067cf47a709e7cbfe1d9cde951b37fa
║  56b27f49f9baca996af81ffb8d749678fcff6500348afccac83fcdf7fa4593dd5ed995c473c053a81f6e8522aa7e07064787fda822a761824c1822b1af50cea9
║  3fa64707a73f6f648a46d1fc7460558e81e14a6ed33fe5cfba358ae9f8388f26465860a27f501c398dae46c6c89813fdb46e674f3cf828e44a8c27b26803dd06
║  2efd0e88525e57b3d1e15e236146d6c8f816599e2abcc9c3aec27297df77763241df600f3de6ef1fe53cd88ee6aa2d5bf3a153625a238f2fbf0aeb9a4fbe2fd7
║  6ebe2591bc0cae73f87793fa3140e626f648f8c1252bdb4feb7a4513a8468f8da02809001d70f880505fc0a406e33588493a3ca39da11de9f12b660c247bc66e
║  c374a4c5f2084d30778635dce3a63faaadd9a6887ad087cfba638bad34fc1862eef68aae2fad8f34f551d69c84370a879c47cf563cf00ec6340d8a812ea42a75
║  bca74acd5b9566f9796e637805da90d2ca5196a0f4951d9e11fcf087292bc64d27711348a1145b4dcbc796e9c8ea495cc7da82aeaad3fc60a33b6bd85c77343a
║  38bea40e45c1d3f75f20fd7640260618acdab80c6b674f19bd80846f75043ec7553bb99eeb30354c49a831792b8120b1118c78d247de966a7f040f35e35d0a23
║  fdbf28c6cedaeb7bc39b38839f60ae1d204449e06c1171b25a15ac951cd54de669ee8108431b3b4cb7b4dd4dd0b94d5d7cf760f2443aec1877a3d234513ac6e5
║  04ebd32ec3782dc4b73b02c74544f28e0d75be58fb59124897ac4bca30460da7bd89047d9941c1041d770adbcbd4ccbf51cd35b1f47a7587db6081bf46cf899d
║  89e335aed2eb5f7ee2f9395af17918d10f220ef5f6b786d4dc18748dbdd97ece362988485e65bab9dd676e9d1924761e7e1e05652e24db786716a5f7f58d7009
║  82a4b0b5c0dc5f639095cbed4a50b5dfe3f5585c72a5a906505eacadaeb9f50025404d5bc8e9f10229e9eb4146475b6193b0c9fd000000000000000000000000
║  0000000000000000000000060c12171f272b34
╚═══ 1 ═══╝
*)
