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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  def4af5209f14faa77b165d9387db351877284035b6ee8f63c7cb8561071001eef8af57cf4e4a820502fc1b30c87333c70f4f71885a8646aa90a815b72526003
║
║  949c290d80e2a6c7f5f096339254df94284107f766385c96357143bf03e3498fca2fee70d8902a9e628804c4d86f738151d888933da2acd88d78713be8df5c5a
║  29282118b93a5d2872cf90197cf16a88d0eaaff248b618ca6313d906e2642ce24568932fd393eb3afc7de35e32c1411b712856b09b5a6fabee38eccb7c81a570
║  7ed6b24ac9b4cb4f6b6a6300e786f652c552605d0e62923962f78b1a9c3af3db16e66ce8c5b469cb6d1ec0c8f94083e15788172cd173e6e9c12df8bfb0d4cfb8
║  3f07c087f01f0053d8d965ef2a4a4263ea2d114d0d82d5a61438644b50ff5b3756fd9d33bb46206ff8645859d8c1590fc6fda79cdcfd38b0c33318ffdbad1ee7
║  878aaf6827e10fda943d3d3e4c2f027a6b0231c78341fb400cd6e2c8aec0423a65b3556d26a8780e85148869b07ad8ccaa2b28fdd13a8807c9b568ceded383c6
║  36f62411a4206796da51b74e6cff1c01ba7969172cae2b6196edd116672c9ab80ed91909291fefae3aed0b9479b5f9f004c7f12d13fddd8da41dd1da62fbc0d8
║  8982c64da9d7ee2232144e746d7388ffbb8e40fef999faf162904e5248f65ffcbf2e01eb3fd55a85e2d54fbb7f08d42997b7ace69d056f3326f039ac65afad01
║  017556f24c0214abb1e1e68e1129fe9d36d4412e762ebe9cea622aca7a8d6a95cfb7e0e18c45036f10289fb51d9b22cec64b20d396bdfbe1b3cb59bbb6f931fe
║  7edb9b80b7968c693dd27b4ad07fd6217422579e4017c1f8ad8c7859739a23b48db8e3ab082cb72a325d2cb87e3c885f0536850c0e2087e462442248bf0f72a8
║  d3ecba658a8361db19d46296d4a3e6ca0524ecf74b057f440eac0c46ccc92a90483cd3f5375014b3e0f45cf900bd26208dbdbbcfd8f91e087acab62d60a84a3d
║  9a1dde3b67c22136f0a5f20bf5b2dc49921918d3c1a512bbc278916c3f07120c403dc73cbb4c2a5540b17d792b9310f37194fdba033206db8afeef348f326242
║  bd7e0682d44a76355d59ee3c39d338c28d960fef4b54e58a51f074751ca720455f12c9fd1dba3d32389e770e969379d33b9282c6863837c17c24fe3adcc9756f
║  349c7e208a2826741d31af76b1a6093c05d2e97af03411c19764016300eef477abc791be7dac1f4618e5abbdef6e700f4bb211d9419931ce2c826680dabfd3b1
║  8262e67ba46f60102b0603912b384c29f22bba6567035eb5186929ee4e2785b64606698dac6a6eeb7a7fc21ce00e0d77406e9b4675eef3b2690e3fa92b1629fa
║  3758e0a496ec8bcae12da0eb393590ffe98b61cec49a3e16be8ee137cd0302851e145ea1e2242b7fb329e822558b244e412fae4289bedae1d241d1c40d794d43
║  d5dbb1e967f6f60fe9bb9a57ccbf625631903fcbe6ff8e2e45dba2bf73c9bcd60f339ae7eae0b264eff9e5f3df25e15b087eb376b8ee569ff9aa3848810b5f51
║  610681b6b6b77eb891957c6b09155c94c5c7c1f0dd8b12440168cc91bfcc170655435e4991e073e52b05f3154b810b9fb2aaa7f805e4248677fd1bf69c20bedc
║  06e210abb3a3befa7735b4e1ef8f75535d7f9ac0d1927b3eb07275937913e18bddb997627e6080fc8cc55f1627c8ad88117e9992286acb5d0813f53f73b5c3bf
║  fe161a081b598d5d895bf42012cae096e4741cc33ba43c2dd21bbdc03a6672866fa145d44e13567abeed2ddaa0ba9d9edfc7a7c6772bf92dbb628c064c60e222
║  eaf29443d2d0743b73481bdcf96ba97031cfbab2e217a669d8a1b94ba40189207835693880a61c0c6370919bf345b69e8621ecf2608a301503624d981efa137d
║  d7990ee923f94757708739c9780fdb729feac5eaf9fd143829cf0f9fdd3036405f660d7e25b16c1565aa5902d1ebb85480e6df3381da707cf3a4b6a0300fffa2
║  f037495703b68c60749d805b9540657dc4ff67e34043afb944849993fce2ce6f3f957dbd88b97a07682ddecbb1ef2438c9e5b35db63c3e165c846b773743eb8c
║  361bddb533b591910d3d2c2ed56a82e281cd74d633042ade8820e59167f310cc957461754c097fed50697ca5b4092e10b07d3c98f1cc988299d60f15a6b78c0c
║  a428e56689f751373c9019d83bd69f35fe15fc89e022fc30464bd23323daef04e3eb09031ffeb90ecb56306a4f529772866f6a705403f086ecd2791774cfad06
║  aedb114d4040b5a4274790dd4f57a0ce161abdda4c7782ca59ca996819325bca561f28bd46ae615236f4c2b731981a8d4050c39e79baa37fef6664f9b2f7da90
║  c16e433a2ea475c18cb35b4dfa57fbf8873703b0e047026dd7d65ffc8d62e3e9844fe2d1b7406747dc84d82affebb559a49a0369776789b6e84ce03b3b8992b4
║  f76d4f6a0aed55ca40e2153cd2713f4325eae5dbe64083ac576f798bf415516cd686891e5423ac96d0e7709363cd40ee6ec40f2de6a2936a18b1d0cefba92563
║  5a65cb61eff60dca3cae7359e0f9f7457f3853ed335910c166360711da6d1b6cffa8d9f7fe2408a2be037f42d263ff7baf8892fee4d440be3576d3162fde9f31
║  fd01a29a4d2317112b78323f9c7b12f09987538fca687f2a4578a3cbbcfc71dfc55b889cdaafd10ae24a15c5583cdd434d18f0299de22340f130c122cbdcd4ad
║  014a4d0a903cff9b0a254230277bd30d39aeea6cde4c143a7a8c4cbb498eea5c33bf8998f6d96caeee9be10f0af34b73c4ad1ebf7ce7c0a3231c73ae0b32e548
║  9c430764d9b3987c3732d90e639bd8d36ac5293842c7ae6be4667e78e72137adc9e5b98e0e58fc38b32fa48630ca0f5c26f7cce31170ea463b4e7704d41c1911
║  b5140992bf6d408d6130f5534b3f63258227c885a4a27631ecf23b44427e202fa660227471aeb62f4a55658f2f2b1f0f88b96a168012c4e389ca6fe008be17b6
║  26f35f3fa50c4d07295cb05ef22047f93de4515e60eb3e628021a22dee2a7735d4acccb5f143418bd60687681f8af6bfed6191e8adb2137cff48fde43a750a1c
║  172ecab4f7217082124e34b90e1c05f88a6c2053f75ab6b5e3488da6829c8bfbdf1b39c8f1c8bae7936282491499265b8c7310355e37d6c8e60d14e25debd7c4
║  b9fa841f6f9431caacaf54c2683cf14956afe1ad3701701ab3e0b2fb530cdf71f7e637cedba8e2ce0ba4f7a878db472a1f8a7125bac84187cfec23b162031749
║  06ff686d802042c86fabf563a83ca785363fb73494284415aa4ccf7679621c6b2f1ee4a938f07e1d07df857e501ed603e69f4546a76fe5a68b1a5734bad3d2f4
║  62457144f88955c59be62d9e7af43995c84c4bef65cc64868e7049d4e098a67363112fb380c87330bb76fd06e04d9b7650459465cd937678dcfdc0fb99f1bbed
║  8b835d0cb34746c8f75bdd2cec5ded5ae8f86ff9fe37932e119f60e0a35c9e65e81486b8861a58457376838f489f76cdb243ff698f90f040a6e5ece4a93b021c
║  025963d3bf588c7bae9c63be045b89a94fbbe20561d50a91bc9ae5b67224da76324c9b56ff445f9257af18204148b80777389e14469443fd82eda2b6e94ca78c
║  c900beac8193770f754f807b8addc725717badd51cb915091d954f2fafff83a1ef6f9e83bf0387bde036cc76c34ed13a6d63758755b0e78dab1f37806bb34a0e
║  830df10bc56593057b64b7a0f0472edb3e12df43a302946e4045d82895869f8ed359c9d62b99609b7d8b50561a98768f5214f568c8975e7948b9bddb9ed608e2
║  953690cbec61ca76e867c31e968c88c7cfeacc88bfcb7ed2f9d6e2e2a15fa18754a3f5a0f4ce08713d6beb0d207b3402d122e5b83e1f100194e79b59c21b3a74
║  39f9f7940f96b7c026e5a1db7cf26eea5cfc653bf9cbf9ea1ee0a8e961573adf7f06d3b0db9e06cefa1ce30dbf7fdd0a3cdd29c1411a6e6c35b67e3819774bbb
║  d20516590846fa5f017453b9395ce1b2a96fd0f937e471f9393164534d63d98af15a648ff943034cc00bddd5926f84b7691d7d84283843c85722206e98df7cf4
║  65b2e4f882be987abcefc55b07ed2710bb1b13f971a9c1ee1715a35b7090f06347a86a2a784b2106509c1d6eef1c8dfcdb293e282dcbe29bc78eec83c9df8797
║  7493cc187e2b260bdc3bc96937523066d465d37c009e0639f3cb5a1625da874da6edb2ad4578864d6866af2bee45ac0f5bbc7866cd098e437c81c20c96e0c418
║  18c2fb972b04e09f1cd7cd87c182af61ff41de48ba159788c93af3cc5e7c20efccd4d8a43b30eb689d320f9d1af3dcdd1f7230a0eb1485afa5883f355c0f789a
║  16d2794f8a8afcf023314d8d9284fea7b919c19dce9ac1399f261725036f55a49b9f62990f4acad17ab2fffb6e40c5c70abba621ad74939ac77c46da03b5cc0b
║  0383d18fbefa8324f82f2c7441c3e5c4d462eaae8566af4753ac2b1b1c3e457a501b513819af5522cd31f15adcc6a2fc4c0b1a4d74258411bb94469cd778d588
║  2df04e74acf500a6b10d73e0d3cdbd133c606645b753f657f137a39ae0500e0707acf65579a6dfdd128adbb888c7e88f6dbd25b802d146a865dca407265b4f12
║  cfd8bdc7ee6402bc0dbe277c2771a1a8042b09ddafbc986b8a78da34aef545aedbbe9e15d545d71ac50e4763ce2592662396787c7c16a4fdb7fd58e929ba9640
║  3228583ce95e2738b6eb1f3e7465ec2549a329fbc31e5d2a99ecb7a42bf582cbbf74add7c12ed35579d04f15b66dea10a1571bf63694141c8b6d016822bb3357
║  682b3abf4552484ef7cc4052dfac4df091eccabac0b581f623ba5c329d3c43a7401db24a55afd4dff9d2551b3f47cc25ad8f31dbb8495b31ca4782bbd04380eb
║  a6a8bb6ad90d9cd6be4e03d7503402a3c5b0e90a03ccd092c0888f287e1bbd5db01ca2a297bf352f257ce488fe788ed5cf526db8144fd961ffdca4ff3f3406f9
║  4073ef13d0a5022f60b84968f12b76c098f729fa13509709147fe053e39fc294a6f0d3026476296647db09eb9a5433e7d67f577c14cc08befa5c76eba43fd427
║  c0dc1dd2fe03bd490cb45946402521bd4e2c5a6f619c1f1a6c748588c82d0f4290db5841e6ee8b24dc858119d09a978f2fd9a719f29481631b7639557727be1b
║  6e1968558acecd37379d335aa8554e763956c71287b0081cc4ae2edd2ba718197df789ac7ec2220b8a2688a1a24d82246261b343893dd2016f7cad4f0d87f0b1
║  273a97dcc30c112d95df137db013f430ddc76dc76b274dc7057925393fbb08c56033005eef51f2ad0d8e7d5f152dba7e05aa5f066287c003d80133eaeb9876d7
║  a8c3e124811b1e9ff799fc762dab75db72a2ceaff2a578176dfefbee816195a11437bba31a76192d20419bf66d89a97834e7c368e61b21b4c9b77a4a7f026809
║  826242b413547ba9970c9ea4abd70b61a550080da058a0a7178dae0b2caa5d7f83e701d40b864038b7cdc61c7fd923b61e7a46e021b4da76d34b733e3439cd44
║  1c801feaf0b40127b3e6363dbd21a61292b8ec223851ec92e06c3a60546b47b33a84c27c95d10086963d25267400e28657e2c38325dc20824eb4640f74189a3b
║  8a696a44f233282859b997099f89fe9f317900ba5bafb006d9c981f40761ffcf5fd6c224f60a17edf7840470b1ddf33fd779c5dd99838e1cb48c0e7edeb120f3
║  b0c97592a398b95ed3b26fde09bf9e47ba4cf310e0365c54f1acbbb3dcc5e2671ad70dd29e6b01952c64d350ed584e3dc0a6bccfa3e916c77483bed28055cc5a
║  09992482d21d5efbf6cc7596920fa71bd71a2e1dade5cadb78f838049966cf26ce3b810b5512537c39e1373faae514a428eb8a59364980d999abfd2b7f711dda
║  5e46fecf21f783ae68f271b8a1f5d968f6f3d97c3aad8927c307f1bd35a8ea3fa49d3e830ee481d4e23cc5c79688a2e5452cf6a51066f939819e55aad3c80014
║  5ad5cc8019e846b56160b2ed92da79b6759e8bde32c2b7ab1a53e622ad1ae5216126447bbfeccb244a17148d028ac3586f3956c0b93b31ecebdfef1ae80bbaa8
║  4f2773602d3c85897d3fbef3acf39b5ffe46b99d4b6f7b23e3a3ef5127f7261db5c17a8b4a7b8bce5e0b8832e168442dcb28db86cf532e6196aa90dc309c85f2
║  ed3bfa9e151f5271d160d28567a9576d9b23ec831d86a4c4fe56493ce444a73aa02c4811b6254d0e48c27132e0c849772a105dd3b470f9142b8bc320ceda8100
║  4005a6b288be50a95e5ccc3a57a370b02eb7ddb0a452e5374a9861d3bf26039f317e8574cd643e864a0115ba9e01a5203c1b8c178a3a26ec5175150738e7d462
║  df6e4e05c443a72af09396b660316296cc4a5bbde0aa686749d12c4e9128e7886db19d7b77d6dfe9f7c5c8c966e6aba933fc03f2ca415c0164760e2b61fbc0af
║  3afed45eba860e2af58e4e665d4785693cc3802a65000c56b1a900914b815a42c2b3c6154eecbe1fe09667e169ded5c3620bdcce907a1b01c7e765231ac33bbe
║  23272f437f93a0b1c5dff8fb001f223ba2cfdbe1f3ff0b232933367f878f9eb1b3c9e1e30ba6b2bac4c9ea5783506b76c9f4ff1a3a3f4c09adb0b1ea00000000
║  00000000000000000000000c16242b2d33373c
╚═══ 1 ═══╝
*)
