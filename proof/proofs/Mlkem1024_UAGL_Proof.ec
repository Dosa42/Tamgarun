(*
UAGL ─ Mlkem1024_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* ML-KEM-1024: k = 4, eta1 = 2, eta2 = 2, du = 11, dv = 5.
   Entry points jade_kem_mlkem_mlkem1024_aarch64_uagl_* and mlkem1024_* against
   ML-KEM of Spec/MLKEM.ec at this parameter set:
     *_keypair_derand ~ MLKEM.keygen_internal     *_check_pk = check_ek
     *_enc_derand     ~ MLKEM.encaps_derand       *_check_sk = check_dk
     *_dec            ~ MLKEM.decaps                                             *)
require import AllCore IntDiv List.
from Jasmin require import JWord JMemory.
from JazzEC require import Array32.
require import UAGL_Sem UAGL_Lib Mlkem1024_UAGL.
require import MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof Sponge_UAGL_Proof.
require MlkemKem_UAGL_Proof.

clone MlkemKem_UAGL_Proof.KemLink as Kem1024 with
  op VL.VM.kvec <- 4, op VL.VM.du <- 11, op VL.VM.dv <- 5,
  op VL.VM.eta1 <- 2, op VL.VM.eta2 <- 2
  proof VL.VM.param_sets by done, VL.VM.KMatrix.ge0_size by done.
import Kem1024 Kem1024.VL.VM.

(* Argument ranges: ek 1568, dk 3168, c 1568, K 32 bytes; n bytes of stack below S *)
op keypair_args (n pk sk c S : int) =
     n <= S < W64.modulus /\ pk + 1568 <= W64.modulus /\ sk + 3168 <= W64.modulus /\ c + 64 <= W64.modulus
  /\ disjN (S - n) n pk 1568 /\ disjN (S - n) n sk 3168 /\ disjN (S - n) n c 64
  /\ disjN pk 1568 sk 3168 /\ disjN pk 1568 c 64 /\ disjN sk 3168 c 64.

op enc_args (n ct ss pk c S : int) =
     n <= S < W64.modulus /\ ct + 1568 <= W64.modulus /\ ss + 32 <= W64.modulus /\ pk + 1568 <= W64.modulus
  /\ c + 32 <= W64.modulus
  /\ disjN (S - n) n ct 1568 /\ disjN (S - n) n ss 32 /\ disjN (S - n) n pk 1568 /\ disjN (S - n) n c 32
  /\ disjN ct 1568 ss 32.

op dec_args (n ss ct sk S : int) =
     n <= S < W64.modulus /\ ss + 32 <= W64.modulus /\ ct + 1568 <= W64.modulus /\ sk + 3168 <= W64.modulus
  /\ disjN (S - n) n ss 32 /\ disjN (S - n) n ct 1568 /\ disjN (S - n) n sk 3168.

(* the stack pointer below the entry value                                    *)
lemma sp_sub (s : W64.t) (c : int) : 0 <= c <= to_uint s => to_uint (u_sub s (W64.of_int c)) = to_uint s - c.
proof. by apply subc. qed.

lemma sp_rng (s : W64.t) : 0 <= to_uint s < 18446744073709551616.
proof. by have /= := W64.to_uint_cmp s. qed.

(* ------------------------------------------------------------------------- *)
(* jade_kem_mlkem_mlkem1024_aarch64_uagl_*                                    *)

equiv jade_keypair_derand (_pk _sk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem1024.f_jade_kem_mlkem_mlkem1024_aarch64_uagl_keypair_derand ~ MLKEM.keygen_internal :
    v_public_key{1} = _pk /\ v_secret_key{1} = _sk /\ v_coins{1} = _c /\
    arg{2} = (bytes32 _m (to_uint _c), bytes32 _m (to_uint _c + 32)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    keypair_args 29808 (to_uint _pk) (to_uint _sk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = W64.zero /\
    res{2} = (pkof Glob.mem{1} (to_uint _pk), skof Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) 1568 (to_uint _sk) 3168 (to_uint _sp - 29808) 29808 /\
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
  UMlkem1024.f_jade_kem_mlkem_mlkem1024_aarch64_uagl_enc_derand ~ MLKEM.encaps_derand :
    v_ciphertext{1} = _ct /\ v_shared_secret{1} = _ss /\ v_public_key{1} = _pk /\ v_coins{1} = _c /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _c)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    enc_args 37056 (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = ctof Glob.mem{1} (to_uint _ct) /\
    res{2}.`3 = bytes32 Glob.mem{1} (to_uint _ss) /\
    frw3 _m Glob.mem{1} (to_uint _ct) 1568 (to_uint _ss) 32 (to_uint _sp - 37056) 37056 /\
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
  UMlkem1024.f_jade_kem_mlkem_mlkem1024_aarch64_uagl_dec ~ MLKEM.decaps :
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
  [ UMlkem1024.f_jade_kem_mlkem_mlkem1024_aarch64_uagl_check_pk :
    v_public_key = _pk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5712 <= to_uint _sp /\ to_uint _pk + 1568 <= W64.modulus /\
    disjN (to_uint _sp - 5712) 5712 (to_uint _pk) 1568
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
  [ UMlkem1024.f_jade_kem_mlkem_mlkem1024_aarch64_uagl_check_sk :
    v_secret_key = _sk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    640 <= to_uint _sp /\ to_uint _sk + 3168 <= W64.modulus /\
    disjN (to_uint _sp - 640) 640 (to_uint _sk) 3168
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
(* mlkem1024_*                                                                *)

equiv mlkem_keypair_derand (_pk _sk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkem1024.f_mlkem1024_keypair_derand ~ MLKEM.keygen_internal :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_coins{1} = _c /\
    arg{2} = (bytes32 _m (to_uint _c), bytes32 _m (to_uint _c + 32)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    keypair_args 29856 (to_uint _pk) (to_uint _sk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = W64.zero /\
    res{2} = (pkof Glob.mem{1} (to_uint _pk), skof Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) 1568 (to_uint _sk) 3168 (to_uint _sp - 29856) 29856 /\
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
  UMlkem1024.f_mlkem1024_enc_derand ~ MLKEM.encaps_derand :
    v_ct{1} = _ct /\ v_ss{1} = _ss /\ v_pk{1} = _pk /\ v_coins{1} = _c /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _c)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    enc_args 37120 (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = ctof Glob.mem{1} (to_uint _ct) /\
    res{2}.`3 = bytes32 Glob.mem{1} (to_uint _ss) /\
    frw3 _m Glob.mem{1} (to_uint _ct) 1568 (to_uint _ss) 32 (to_uint _sp - 37120) 37120 /\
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
  UMlkem1024.f_mlkem1024_dec ~ MLKEM.decaps :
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
  [ UMlkem1024.f_mlkem1024_check_pk :
    v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5744 <= to_uint _sp /\ to_uint _pk + 1568 <= W64.modulus /\
    disjN (to_uint _sp - 5744) 5744 (to_uint _pk) 1568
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
  [ UMlkem1024.f_mlkem1024_check_sk :
    v_sk = _sk /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    672 <= to_uint _sp /\ to_uint _sk + 3168 <= W64.modulus /\
    disjN (to_uint _sp - 672) 672 (to_uint _sk) 3168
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
║  dosya ─ Mlkem1024_UAGL_Proof.ec ◇
║  kapsam ─ 12684 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8618171a70251982df0d692dfdb86154451934390db8293fb0eb6a799ec33819bb3fdc0bac39a4c298ef377ae1f4e2ca839cd769f547effd1485a3df70e9c70e
║
║  43a2b1f5ef5ec9eb11a7d7634782cab3e9dbc789574c25e0bf6c8e39a90483a8fbb589b8a2f3379233d714bd235f7490ec9786ed6c70a6cf152c7cba80888192
║  82975b8609a953bca2be8e2fdd44a7b47048653c00badcd24c86a914b6594abbd0723316e18937b872e31dcf044776526f939420e4291de463abcb12df295447
║  7041104a7296e1cc4d58a169af50b0ecf2221132970854f1ed661a8b58dab7015faf8349046c5b51cbbd13d905e4a4386c9e8d330ea39c1d915a85d38da1be91
║  828e3b92d814353637a2bc3fb9cec867815850d600d78699c91ae0e73d70102a3b5a1e16bd37a3a2366fd3a6b57bd769988feec48c9b796d1a5aa47d54bef67c
║  995793aa068be114a61adc2e2600442de552921055a283aa5bc57cbebaf6d457a1ff2cf211a50aa610dfb02a90702a417515dcdba96d95f32131365da73acfb4
║  ef057b11389dffbca122e3007f81d8246860ba2c8a6c62f4269da7b8ac6bf4891a8b1a98406be3580de4f818975dd7fb0ca12ec10368477bd921e716674a4e43
║  36754ea0244f12ea60b1700bf37e238f259e4641d8b16d3d789f9f4e62db6355bfed1c4c57e598943e36efb83d6f98e677dc595be93b2d0f175ec61eb90e7b38
║  10ed3a5efb74f54effb613c520146c5342f41d67e4147c0007904594489aadd24007de684b54ff7c0e1b9fbfcab950ab9d1c8bec6607be792debda64bad198cb
║  62005215e092d51ee824bb8ea7c27e086145b8a791c49b0fba26209bbfd0e919ff66efd162b61352299fde7aaaa351d4818e2833823089208814b3592ecc3063
║  6a742f92328b587cb2d716b568ecb7d2917b6197d908a7bd652d9624bc48f1a4e2f86475e7796852c02447fa1552bed4190b2eb8f9e50140469144c22d1aea01
║  2f113cfbbe433b274ae0c4856db1da6801a20a9c1b7a78ff5236ca253c515cbd45ac20e7e7586079a88a196e109adae0a070cad201813c97131b87bd5011078c
║  b428326599dae765aa1a096f0ba26cd7c7f2e61da190f846daf4c00894c694c6e1d5c0e2f4d461af08f03e8101c822871864f76ffd3de0517bdf63dfcc447236
║  003e3841e9249f9fed6b24a6326b36e6f2b7da868c0d71e01049eb06c2f26ba82a38647028225d0ffcedebe308db0414892a7a5cff0fc291c115477899466819
║  dbed21c995b425cda821d95e4e01114fa7f9340e156e03a2b9fbaf97291b0f4f0a4e22b326078a9e4e19440d2fd1650977d848e4b1ed1299b029a0a44e29b456
║  62047112c569300ea31e3abfbcfc9678f63b6c0068c25aadd42fd362d90adc73e91b4200062e94c3a93b936e2f123aa3b237ae3b1ee8f9974ad804faf011ebb0
║  dc89d51dd6d185c4c508d8dd4b0c4c342d79f48c919ccfc21e71dfadf50a6c45d08d331b3beb278b24459dd7a0f28f610f9b83155535f82c95ba95a7ac2bb8aa
║  b849dfe09b74803edac5dbff570eda1c334c3ed84c92ad2de02605fff9f95a940d7289eb163fdeb6302ef8b93d666c7ef079ff5186c9307fded1e5e08bf8e852
║  395d8bf248bd2869f5b375a556cd4722c1ef306f9594281e2e7736202afcdaee6dd786c6df0b660e0006ab4f881d49b73ddd30ededac75c105c0ceb7597d2018
║  f13c126dc523fb57b04656900cd09c7c103b0dafa2a70ca53fa14c4f3434ac98c50c05a0fb00e5a4ce2bdccf383544e72979151b0c3cbe42308e3b286cf0f016
║  769bf99a41aa281992449a07a8553857b07839e1c16edcb8bc142cb836c9bb40817ba6fbab22add122f528d36c3e64bfb07844faa010f3ab11e766db922255e9
║  cdafdaf59bb0a5b9886414c1ed28ad5b3f5b85fd3df1b8923d1ceec0c6f3d69d2db0dc3ec55c5f018293c70f9ce1539142688de0d41287fe39ec1d2461226a25
║  6645b0f79a4c8a9b122bbc74f2d0a329b7680ac46f9d125cacf0ba77450142a5444bec7e763fff242cfafdc0c68ec2a6d83480dd8398683f827f1fc0e7eb9988
║  63ad9d00752385bda849f1e2d01d830b3a145f9121936140129c39f44d1cd35486fc7d23404fed8f0a667ed01aa665824695e21dfd3e47420fe7261e375d89cb
║  55f2691d32eee08bea264a212d36a35def6dd16eb5575f5459d2054c5ebe5f2f1b91d34caf98804636a9babb4af5aa9d36a6de72adba54b685a921d0c50ddd4c
║  5ef8afd5d6be158eed504191dc694d94a54f6c89ab343f691975f7ebb03c9b1c0d46af3cefedab1a27f98d772fc6474fd4cca8af2094d4d53f56a2562a1f60a5
║  bd30c7b47b76e097761676e43a2923dff94465c05d3b935020623cdc09b84c80cdbef0015a729245ed98604425bd0abfeb3d764e8e6e24f60485759a2a7335c8
║  c94ae7995e93d94986b4c69db1b8a70d5ac6fe0b78081f09f9ca53af924b5f083cbe59f28a41666ac6b7b887fbe1bbe569e29d8490535fb6950f5ebd3ed0c1a2
║  10299e086ec6d0b6acef33bc08ca0c74ed96226eb8f089f3bfc6d6d68c125981cc4f75091d6f141222d38e192546da929e284c15161340bf55cede68efde60e6
║  7164c0bcd85fe0a6b3b8c443fe5a90c4fd3b16912ee142f070d100873cbaac26def8dc3ff05241cb79a665ee048a222c474857c25b21e62231c9a52aedb5d899
║  4d998376416cf4c63aa461d1016dd261f009dc17272c68b536eb77e22fa518995d5033a98148abba11f658e799ddfcda1cdd86185db03c4993f66d6dc8c1b6ae
║  f10ec1e683f5681e231c54673c2481520a6ee6716b54919a4f565d34da600ad81a963a1282d3cf027910d187e1f49987847e9180bf274b94c3676d0eb52f3c49
║  0b97778ca64f48a64d0fd4685d795a7a4caa2a9737a1c2ff9c3d1072e8d8ea9ecf5f5c40c1604dd98c862da2d3fb0e569b44ffd6202d7ba6dad2ba0e99860b1b
║  59b5ea3c06125b45a4def9029be06db8c7f834cf3d5931f2c85b2c0b0b4b4ad7bb0d0dda157fd76bcf0be0bac2a743f57ba1843b83e7890daea2dd855c8f3514
║  599cdefe95770a3c670670f6e59cf43bb83ec64b92fe6385dc82dd5991f075c4abb492c87619fca7faf9408901a97bb911328feec4dee2c426fb2f5e85f52ce6
║  3ba6d5a01b52491346fcba78c3ed8e9ffe59fa2deb34e71f4fdd5f31d9aac2a2ae2c6816346989fe3239238585cf848e31292d5133d6d599efb28721578dfffe
║  f2eff300be55c215c27c92d390d33e52d893d23550a72f037f7a9c994928b55fc561a860789365ca8f57e7f594a07d8b2a80bd92642ff0bfda4556c3b564d097
║  ecf35ba45179fcc3c1976ba3656e502e728995a6f0b7e21e87cff7dc4b36f1a2623742e7f30a8f761d293d2b908ed68919b413ac96df8c184e64de77a08b638f
║  a36c4821e86821ca8632d7185735c1efeffefc8f6150ab3755b2ca455cff3b66759bec3c15849f6c80ac28e2a0213bdc820e3ec27f397180ee0ca5c04c918d52
║  9fb3690e5d02d97beba82c162e87e9fae013f09216a7c82e742794fab03c5e11d4945a0e279808370574ce8b8bc8b18c35782e9f385716c341cdaeb3a0708af1
║  e6901b4f95a0e5f3022b82b2c7529b1f782b24fdbb6047168394c7c4abfd03c3a2b1226f91a2aa134f4287cd46b43fa8145bb54ee2e51166a7f6815f4a909e0a
║  22e49af36356ee1ace271d334a62ff7c331f9b885d533cb88dbb4e6809621d477bce28ac1f34c1a661a68f6456d0c490d7a41e851b956eb2b423eee55c13083a
║  5a2b1037bf4004f873a6f239dba9c1466d1145661e298a47139ef679d6d93cf5aee09fa211186cf4ce11bb15e0fea2bfec75716b5c5bff331190d97148040f51
║  d870edf4d16c1d2f9ba4a7c71fd961adc1b463d3f8d87af42454c52c45f43687f561289e1b15f83111a67dc1a971f61be969fddca26989f81c13fdbe3b9e84a4
║  b10e0460c6aef90ce012336eb60620a118ebce78015c8d85032e38d509e4577df3df728c7eea27b5582984a26dc9355385d135e5a6c5486bc6bcbd42c552413d
║  367d6f59f0757f1157d53b513c186ada67d6c7967cedf7b9f3b5ae8b29f8da534f4b57581b1ceea4f051e6dcdde9b3f4335df634e2776d1f85ac239c3dfa58f4
║  8a320a88dad605749aed4f972e67cb3c5e732a72d7808471a2324bfb03446ab30b497781b3b19977c6995d5a4d51143b58b40d619f35b77b7298a2b20f7afdbd
║  fa8d2688d81e671b32f4ae609c597f3f5dcc2de9acda0ecb67e0868afface1193952a59151219c7edf0bdb003f56fa6dba547c5acc0ca715e3e559f10d898e94
║  70b945ba9ab7d72986414229940fe2d8603711fd0ae70082973a6f78ff13cc5570ad9b3de4d481572146175ee0982cdcab9b4d52bb5d60f75d6bc2a76d1c5366
║  05f43776370f949d321a850fc3e6d3b8696cfc9c009aeaee28541fd37740c399197732e47eba4c44c7a9e90209c74bf124815dc6efd1315b4b10858a6a512f9b
║  32a230d218360b08af540c5b8c79daa524fb4d9fc8c655c7037ffa8f7ffe8cf4f448f6157c03725496c83795758288a7d6b38027d42c1b05c8335f07cc12671b
║  d888ce37dfa2c1d58033729d98a66a7fec768f45e99406d8d3030908c4361d6e8aec5c5f056b547de27e305e538e7d6f8d6b5f471d3a48a0284da06b596ddb7f
║  bf0199e656f5c9ffc36207dc8e21bec3eeaac0d01b3bbcd243af8705ccdbf10864da779f85e5a482a0d4ff49d4c74f23d518e62cc5c527a07bb5d4fe41b77455
║  e6bc51ac9ac1fba5d5d485f3ec7ae4ecafa0f509ef7abfb17b2b3adff7b2ade0648a056b9f95b90222da9b1bdef3442c10dd97e0ac8ac4a4a5e1fcc40b1c76cb
║  65c673e2d5be5f2060ce5f1fbaece07c90a7abdb2b2822fea65f4c0e32e2b20e6e4d4a00c06638ef9d695649def79acba65128ed0af86054be6bec465443f9cc
║  b117f32e0051014049f5da1382a53788a42f3c0850c416ee4d96cdba6b0dfb8db92c2645053c0fc4c34a20769b5b62cd81d915bc38727e95fb3caba0805c6612
║  3ec62010426b0dbe1b6627641c513837416c014f2bc8ccd8cc3db32ba49d139e92d7135b908225f47ffdcb05dffff8570b9f956f8e341805b17b3d5d42b93621
║  29e8cb72a9c0906226833bbe8c5e263dc4f38905299e1e81c7c18c8329fb21645db3ded7081dc4f19f74092677b187e525dfb6651f309372592b453f3c64b1b2
║  2579d2ac044d9111336c54e2a2ba7e5d3b4fd851a5b9af995535736dd93a5dea49fda5ee6363fe4abeca52ae0824fdf128b401958560146430334fe70e73d1d4
║  c8010e157031541844cca924c34ac6132610d01e2ae94f2a0ec7f8c18aa31ede8b54a42fe404ae25bcc3c161b1dc1cb3049c94272e1dede266aecd63ba841542
║  5185d77a57476f44eaffbb7232b842b38b5df4d7f7fe680cbe22b4f46deef08c4712be74d3dabf8649d79bdca88716e14ccd655c0163ed88959027e81526c28c
║  2c93231545f4bd30611ac9e807259a258275564c7ae7f3fcda49869915d090980c3071f6fd01a8f668b9569fee40ac47f6be3df03e2d2f906b17f9a93ed9cc2b
║  eed57a2ef12734bd4265efd7afd4ec35eba8eadf65f936847b652fe33e91087ecfac14c50156a342e1fd38bdf93b917bf75b748489b7331e6e9dd211e6ed9cdf
║  5fe014e96a53dd0ffa0260ad0823fca9b5ee3e0866f36506efcb8d577b7f3580aa9ae0a24965ce830420a67229239e34ad4dee22ad00390455e10e0eb8d7618f
║  2187c83163bff4cc57267c678cca846060e424cb8f95ce6c26dc620a8ce04ddf2c4e14e1aa298dd4e836bfa19b182a1d80d980aa135ab95432dfecc6d3735388
║  3b16e0bb2163a273ceaecd82b03af4bebc757a803f82f392925cd88a19b55e754c4ea59d8d6893739763630e950891a8f25721049b7f00b5d0929a6292f9dc21
║  f17e929e4aa6dc72c93e0b91f600562d216046a1c45d7cad292d06c5f4c31ca69e8ada4c62decda483337fd31b1da848d55ccc6ea83673bc0ab79ac26c7c4d41
║  d249b17929a4eb99d8102270767640c884f719e6b98220e54db149d333005bec78daaf712b6fad0b842661bbc97e45ddd31047e74142c4651dc3ee224b0cc6f4
║  cf99da84d9f9a65e84676067674084b80d342ff22d9adc8f7e15e73b32cb236390dbeb5884cd58a762c70274b80cabfbdf778649ada43f144db6461f87af91f5
║  42f082381424a3727ce7a635a7615e4148b1949c9d48dbe46b82be012dad721f6b69b211daafae0593eabc5714d0df56c07a0fc0bb4de979ce5955cc67b5bb62
║  76c1e69b8d23c5cf1fbb346670361603ef1c238b6f8cb855d50730a8bad9e3850a0d8352adb10b41ab6d3cb1d9e7f70ae024dc3aaef0068c8eb55e1f6ba8077e
║  40c3027d4c8e6ce6b62fa27ddebd992d6c86550f4a15f44dcb6fbf57e64e5df6078942051f9dc31c5abebb95ac31fd14e731db693872f119c37d1c892155f4af
║  0c1727439bd3d7383e686b91a4df4054afc2d7e65a6367689aaa4c89a8bffe19449ebcc903373c3d414ed9f1032e3b3c7fb4cee3eb0000000000000000000000
║  0000000000000000000000070e141a1f242c35
╚═══ 1 ═══╝
*)
