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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  caf8cf080aef1ec16419cc35fc6d8fe3e6358739641d754b23e6bb240a2b8f031d39128416bfbc5a710bee101be0b8e9d884adfdc5936f1c2af77d672dafca0e
║
║  667cccda567a76aa7c03eadb6699174f7a0b0e836bbbb7b152de97fda31fba08735daecf919e6a390d5779ebb3381a007609e7522053f4d732b4872f512bfb9c
║  0e974c5d908e74fb38438eba8bfed2f517286c6cac295d23586a080e9bfb7901f02caf90704f90122e84ff452b7cacf31bc2bd432b02f2de415c232050f65800
║  01ff434acd56838e141fa2a89ef30ec72599205f4af048fda642c602d63e2e7a519188cad8937e7275d3fe8327c89229a03524b39a987ecde77439f9eb2b0300
║  45a531f955cf31c3f7b2340903c3e8b666355d4b8bb12c0a20baf4c69555a7134a43c429860090bd722d0a5963b56da5d434b7c8c1ac04ea4cbb894e6a411d4f
║  b65ec36f8d1b2befe81a5f61a3422f41067b2fcb806b4a38cc7153c64a300cead00824bcb7e8dd66bc6e711a783d770e3f030df24c25cf922a14c63eb3c3f46a
║  675e03d13e209b61360a0ffe7bd22b3d1ad7c525d5532540e33e4f0641102a8fb8dadf2fca45ebe04f32a50a4e145d7583fb7ba0ab4c62d2a536698df66759e5
║  c5ad6b67b688790d7aa0d7f89bd43bc9956b211641e01f4fd1f251b4ab2cdd97d8b5f8568b960ee71f725a49a5c44ecad412b808a958939e5b355a09457cc99e
║  3ac896d075edd70078f0ea55e530d869bf99e78a0859ac7d19c952822d27cd2f02b1de8ed612c899d3acf30b82df7feb5c82adbd10c04b5bbe8a456e907f899a
║  ee8790f1a7c1bb6cfc52c357f80e9397e8016522529a1df315c52319cfd5023c7140822a4bf897edff6b390ab3a0d4a7f5c697391c8127b1bed2ecc8ef7e4333
║  4dbc9d5f9857e412f9ff1727753fdc4c6a96a308772917d1181e054c88c73c638247be79e2603c7c356f1533945d3eab0282e10c273e5d9e8f3bedb3f39023c1
║  7a5918c2abcf0ad147a159c723983db8f76d306b1c2ebbcb66e6210585e545dba329fcf68b3c96c2fefdc3f00a95629e4db44ac707decf0e64b9e70b247da216
║  96f1e93bb7392074dec59f50440fab3d8dfb019d3b29aae2b9a5ccfc6157e816fd841c8f6dfa56b629a77abffffe5e1ca62f5842454605b2e868cf22a72c33e1
║  cf412681323f57393aa4e4aeeaa331939a63e322981937b6de07449e0d510b3d02f01148cfce2d431d777dc914607c31acd3f5e225f04c1d5242d76670f0f7c2
║  75d71595dde9e133d8eef99f028f52beb84c69d7036b3828af627b833eff44ae6cd2c2218d0b5f015a60575518c993196c92e64bab868b5990c4b1b66498946c
║  89ba32c063d59f9182c39e1d55ce34671eefc30458067c4f777542405a253b3bc8ca6aa0a66e7487cc14b31265740e854c7d839c896817edef053b1e6f600a6a
║  e5671100a73198434fb6e2a5fa8d7a6fd613578ce4cdc04b5d271bb0a8dd40acabde36fb125f9b7a278eae708de69cfc097ad3925a483d0ddb059990c039ec3d
║  45caeef8ebca56a9a8cd0a3e1f5c76cce89866db5175075a1dbef0be2e6f18156d2150d3cbe85626be40cfb17f08d126f0ec5a4d5fb7515100c97bfaea0e72b0
║  7d47d3c0bd4b9ef31184f4e0f0766f9932621a4c429d45935065b7bfd30b81150e42f004ef38d0fdfc83839b356d580315c1d1f24c843074af026a26cbd2f5ce
║  32c99f31040b5222f0966accde7b89abee631c10c9ea485377efd082bd6ebabcaa20967af5e98489f7ee8d99c2ddc1fad24498547142bf908ce8d99814d6f053
║  26f7a3e0b67858c03090c1fadd1ad9772a369deb2fa4bab9704c55c8e26217ae7361ca811bd0ad995d44b5819e10969e98dd1f5595541575320b607e808f8673
║  64cb8cc1ce5caa44ea4362e4083607d40d4453f57093c2d83cfc9b31c1f19d188347f6800118cfbc846c8c01f73ee2e6bdc11458b74a1b2e6bcddf7d4c176357
║  f7aba65113214898d0314c3a2d2ea2101ee86920d8acd1c2102406e19530d5da95b86ee1e341279abeeb0f3e742cc0fe69938f0cbd67aa869b2d514bb72263d5
║  4551015b23aefdb6d697685c1f97e8959737ec818b5d86c1e0c62e2d9e9ec01ba695db1636674aa0718eec6fd3eb372f1dbae116d35a4549441b6876152710c9
║  7b13551496d41b42f88cd9616258fe5d0438bf3a822a9e3e691cedf4cd6ca14bc7baa3cd8f22018c0472d5515b7a2cc24437c1a080959e11c1185a5d3fb90856
║  8cda343c3c8ab34f272247d2221a2ff721aa84e386c0825fd6eea0432ae8598056f12cd6eea714b263291cffa88177d1a9d8444d077210c29f3b5984da63521f
║  94f994469c999fd7fed952f8eccd6f63fd3bcf4bc0778adf7aea82f5fd81dc7bdd8bea60d7af23ae0e215d0096b9d358ddcabd2f924bf134583c65640cadf2b1
║  3ace7efd1b9774195278460c101f28791418164cf6b4301548495e2403f8962b5273c54bc50ea698476e71522017f3177a95d75b4e0fe4d968bfa18213000d08
║  8660972271941f35b11139ec3410091761866ec2691909b524528ba85f50db2536b7a17b3ab6a2aa4f145f3e292b190d7dc5e3c385cb649036f6fec77510b6e4
║  bf3a11b2da9aadceac4be3708f3f9ddbfa2d0fc06292eb019dc0c296064131c9b8c71c3f5365cedb7c232815d6e0636575d8177e2e51b1d66e41ed58592e2068
║  722af1f14d3189dd294cccdcdf0082cf39ea13712a09b70d5edd82ceff391d1afcec170f0aa2d4bae852624c63a660759f30afecffe32bdeccbe39a7169077c4
║  72738a55f903a71dd33e47ad80cb2fb30ae06d93d0df44a62307e6c31b991adb7680a1f7a5944f1493e9f9f124917623f209a7a1c03afd7dbb48d9a770507d3b
║  c62ae48f81f7e8401b4d5d24e9be9dc8073f7d85e2abff5534f1ba53bfc6c601df4355ad7aaf71c0a7d49125530e314005ce7a3041d31ce862a23623b4639cc5
║  c99f56e98e7b9e2d2c03c21202e642411ce5a500b69f0a26c355d29044022fea3400671e93cee94ad077c201f706a6d4c9e27dfb1055ea8e6f03a4fd06cb8938
║  0f3454eb619863a3fb809175f397bee7f584bfb308abe4c2741fbcd856666d091e3eaf6c39b1abe92d3583650945aeba313bf145b7321540158fc6744335382e
║  5370b3ac073d0e0afee1bd387a745b0bcc0e98402733cbbc38d8fcea9e7456c8ee37ce679b326f6093f51a4956809b8e4d5af02cc2bdcd31f319098d75632c50
║  607b073bd23b163bbe5baefc1a4d2c68b7584cead6d415e70bce5d51c281b4d421d84c6881cfe330476019fd5680a0bc433ae23621a0d7ef0adb838641667238
║  027258c6fecb31f27973df2dc732d05313e790ff8ee33b9b93290d5953e3b8f7a11962b49fd8e44592644af630a0427d5859e5653f4b38c3868e8b0d1aea7fed
║  4dabae42a2b20b9fb0c6d38d8fe3c345f6ea4809f06e9243182eaed89815506c2024fb135669f5c80fd17d3eb0fe3b7b4bd62ea4b3d8ddeca012b771da15101b
║  aa35589d41ca58f1c769029269cae4ed4aa25136282d88605500dcd491f4e22514333ce0ce4c841559dcbf7be8d57160c61b91a080914e396c0220e9b4fe5258
║  3cb7fe986a789f56db7d452b6b48aecd5bbddbcb361ce183976e3b433061e7d4fce3c92538199b428812b98e741b5a1eddc44600d02dcf8a6601e6309c7ecce5
║  26cdcbdcacf54cc6bb9a96c729d0783b1cdcef1d4bd363090025277d16e5da6b80c26959943d1bfc79266e563501e2c670f174d00af32c70fa46d3993b96f596
║  61ce929a9191f3004915d8d2beb5e36fda030525180fadfe1e41cfc08cfe059264837cd3c24c8dffee31e18fee919f429ff61868f0ba219203cb0d9950a39410
║  d33eeca114b16d8ab935772128d78d41d3fd4a918e9da9364003d7b4f24d7a14b38d85784bc617d9679d07c22b521a52ca0b08911071e4764b6f9868b7411f15
║  aee4fbc49d278e3c2b3a611661eebc064fef178d9dfe86feb4ea49383dfb1f87efd787d21aca4bcda9bf1fce72e5971eaeb280f40b8d91cc80668d7b8b441f1d
║  3de447cf2e5328f78d8eee45c18640d0a090ed93f9ec5b4654863ab4b5aeb1ff9816d624180ac333b6e5cee841eb940dff3da895e8192ba9761c3fb64ed5afdb
║  bb431096633e7d4eb967326df61d8def52545b22a76a4a3d8b15bc58280e6cfea78ca5fca4d2ab1175d87e1598078d78468cee00e3571b49925866b6c4e61ec9
║  c7b2ba5dafa99e2e33a247747fb8b51aa6096034d148653289d132f42f89aa244ad7bb789349607196c5da0d0cb8ca1e256e502be8991f98ab09e9bfa65aca81
║  da8281844e9b1ea979d16838488a28f9fe4fbb42c7091b02d197c0be69da8eaf2e551d94c37d82b99a5e4d906a0d5c4a0c9be057aaee1c73a9b1d4dfee906fda
║  632d521c88f4fe23ec6166ca405afe5e6a215cd85dc8f4f51ffc1235b354577c83599e97543bfdc71482c5c709121fd641f5bfa64e2b3f728a98c0146f64c199
║  e5047972b6ddf2dbabb4f1903d487e3c625c14f32a7011c4f36582bdc8932a8adc48f5a4174785e8f55bd8229467c58f89beb2fa5e8b1e3e6403f43dd3161792
║  40779cc0f350c39cb8785d31a79aa67b009aab75d418b43c3bf1bd3e28a91a4fa883448f12f4293b4f4d0fdf85d14ca2b5a75ecd8579a81d88de040ed5d9c5da
║  56fb6e4f0b008012f404e54f317989e251fa688765594d7beffeb5cddd34d62dc1d21433451b15bb5c592465b383321a486319efb58c84b99d4749be40e0d93a
║  fbb1f9eb2bf68cdcb8082ddfc28d3dc6ec3e0d47a0a1dff0ce96607c51fa30de7785932aa16d386407e027d9e8dd3a7845ca67ed906c613a2ed3d0aa66473efa
║  6a97fd8dd3d0449cd1b754de1d4dab723c7ee848879f1f61dcc2fd6a2425b7b3659bd51307c831781ced38f5162c35c7da95a0c8f478c6d72512aecd3e9bdab9
║  d295b23f819334e3a0bad8f7fa910ef8db3d869a43b0508d4e055edf24bf680be0d29bac26d42587fe72a19f59be189fea9f26c4fffc31a964b9f7bdf98d6d79
║  0207dae384eee27f43d83e16152494250ddc38a741e729e66f84a3a5b737c346640d177aa4204523eaa36c3b8e40ec8434af1be1bf0b0fdb4e605b904bdb120d
║  e87ec68cc61726a33c5dfe19de4ca0ff64aaa5a4807822f1efbe5b672026f8496873ccfe716fdca6b0064108e1ae2d45321421cc97329d8e372c2f8f6f2e870b
║  18677baaa7b079e74869ae7bf0716ca2f310d72118f1fe6060052a479476014e9a8f02c3d0baf14274083cb5636c794a4b1580141be30c405183528a51a96191
║  fe8184984c08b433de7b8d21e3158e88c4ed9f53fb22d811d5ddb601d1fc376bdf8671347fb8ae0bba2d2907fdb47eee13b76a240932c9caef659d722c99d9a9
║  c3f13b375ce70f88fd048e8aed4a214ec0c1ca3afde32fcd9b57af56ba07814c3fb81f75fd001234a5e3b90f5a74a52487b2d63e5a2bd740c11a4c21ddf15520
║  7660951f8617d0a276fb658cce337852645a3622b29fec0031fb2f5587eec8323ff82c92755fa24e9d378661f61d7465a3580f8534928b0e237f8b50729278d9
║  e51e5ce76902de518807a23f19d2a800766b480d13e8f5313dd10eb9f4055db236980b102b4334572766711a99b1a27615b32412d6df0f1bdde2597ba7ac8397
║  a783811b8a50e5eecbd27531e65bfa46f98f6533f0f55fc11a9bc87548484138d1e60110903cc430f46449ffc6dd783023a29bf117542fba68fba921b473e7b3
║  1cefc48a3ec7c07c06e1cc7a5705d9289e9a7a78d6048bf7a56e2d7215259a07b2c196b0e60db874304563e84bc87592ce92a65ba19b4cba56a10a087091dd49
║  de36ebcba235f71ac810253852e0871025b98557fd59d77efb607d9e09517c37f74c8a8560270cbacd9de2ed631bb6f1f60cf23f64e495b59448b0bf05fe20ba
║  a135e68bca7244ad790a83fc6e3e9e2c2a3768bc70df8482998041b1291e19cf3ebca08730251f532d3c270aea42e22fa0d6fdd76bd88decae549cf33de096f1
║  c1c34637cd141def447bebda8f8105fe263f44d284ec2aa9c628d0af7c72b7543694f0b1ffd7e988a1f787d5065a74bcbfb5ebc78f7d8f188dcc2d93308df5b0
║  cdb3a41cfb17c2c557a1880a8c4368a17c8ad4c56c33d01bc65e3352195021e298fdab1429367fc400531b56a5223257757393458ad7383a5089adc2d2b43bd9
║  fcb88ee154021ebfb55b5bad7606c1be466a41fd23455118fc2e735631a4e6e09e45a9b71cc5467278ed8ec77ea3097a4d4ce8cca7aa21036ae05586a08303ef
║  b976d73f8ab83fce671bc91c2b9058ee275ef45e9b0aeafa6b0215559f2e53cb59b4edf76387e93c200825b729f6e3f5cc3595e68520bfca38959c8adba10ce5
║  5a279ef635108da122a66b280781777438e9720e31358b37cf737eacc790d1b931b5b087dc850f4b425017c8b22ffeb2e47f920535c3506d7fabd4044f796035
║  05106de7e9042bd4e5fb07162d858ebb191d3665b480a9e3e7edf117637892d0df1497a6b1d30e1d577897cbf0f8fafe00000000000000000000000000000000
║  0000000000000000000000050a10151b212630
╚═══ 1 ═══╝
*)
