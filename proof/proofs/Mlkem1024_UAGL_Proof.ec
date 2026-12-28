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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  190f81b00d43fe69b45f84e0c5bf2b9fe0279805106e1898cf66b733c2c8ad5bac51964aa419f8745a3c2db4fbffe1344fdb51d098b96693ba9de701984fcc0f
║
║  52cff40622ebd762da68737ed4a5157536189028fb5e9f2000b50859953e1a7b44a4c05419a1e6d17ce8ec0cce85af6a40566a4dd39695d0f012fd2946611ed2
║  73d6db91395c11f9af7277f8ce54a5de85b9646dca4225c2e45be7b8915b80014d75c2e4593d5b1cc89bbc7ed320b49f8548398752f9d7b07057737cae92eb6f
║  200cb82d931bbf774578b095f5c806993aa8f0fbb24a7765031a6d270b237d96305dcf1ec1fe056c998c4c6e2afdb303dddd5eaf3ea9cc8553ed56d53d364332
║  e8e47724df34986f125fe19d40cf6ca99951f59363552576d47ec25dec4f24bd2b1a0c433305656b788d249bc66e7e15c70e51e37909fc20efb269dffa23f716
║  e23d017e17fbb18bd431e73cd258818f846bbe6b323d26c4fe77cce476b4700b33d5df45050c4a985198da71ecf71a117ccaea449c1c7a554018d936374be208
║  f41fb0111e95f1f69559de80cdecb01233fcad4480efec1cbebe80bec249af343688660dc62e441d858ef9856c61e9cfdc59d957c3c7fb8ce649e69392c90e15
║  7fac4928d1844f2caf94058b9319ad4df5503bc970bc2c5a0b8d07cfde7fc58c220051d710a94c3ca3b9ece2fb70791a25e1e23f16ab8567938a840717d1ac9e
║  479cc7bb6c5e1a63ff01094019bbb2c69922364ecf0f660bde749d437361e904ade9389bfcd7006748670a4ac4bf1249ce00e6d3189c2c49daf79b5a9aef0e23
║  334598a7a6ee24e503affdf347ad9435a9b59d6e2125a4d675731d04062ec1156677b24dba0006a8616f48917bf4298550634f95f2e77d137915a844f83b249d
║  ac0048ddad70a365cc251e59dd14fef189beb0b79202f25fd013a8e3012c49889fc829f86eab9ec7e8b5dc1c23335cb564f2ffdc2251d8d77cd43f6baaa2ec2f
║  d471156d7c67ea895ac206021c3238537228bf8900fb3ee4ec220327479e339c912d5bced5d7a9bdaa8630ce436e8df8babc83afef505e8142f8156adcb3ee11
║  b7dc037f6054f111f2803709a758c4431d2c8105cd13becc881cc4eb84bfd23bdd33904b1c48cf1a540b7ea482dc0ea5f6215edd3095ee294ee710bb54c17602
║  3a70e5b5a394823f7113e752aaf6b278679d8102b874f258cb83709f53a3420d62f0b94139f23d0f145615cd443597b1891184c4adb416fe06cc4fa2afbe5b36
║  05e81bc245432be0fbff0c8ba0eb60c767a6e995f23ad2742f22fb3e100c264197016220991d637109f566540053c28340cd03d5b894a5732c8ee4a2a4603191
║  45f380ece25340ba5f0b5f321712fb7d28c05d49508f343ca30fd3f56946e7dc7384057d0e0dbd2031fbb8091254a6775c9097e920738f486ab96c60f43c8b6c
║  023698f88f721dcc2e714edebdf59a15fdc7f2edcabaf81138c43c2c544be2c89e9ea5d49dd79ede7d95e9ff56678d00d60ba12097532e0560061bd13c7864f8
║  e8e033652ae9459f31a8089856b7d96776717af7b5b6c851d629b9206def639ae6955d55460b7f85d93b94b8b14283ee74e745cb78080af984a25357cb26d3af
║  5c4ef08d94c4f2b523c9d136c23673f63cb7695ddbbb47818ab478068d9de646dba64fd3ed2fd3e0213e17291c7c20229a4af598220cb524776c886687f7669e
║  70b374878ceaf930c0be02e9848bdafa9ecefd60bf50e15876166abe3f2f1dc7b20f443c3557071c3677b1d77104e321229a23c1dd33094367384918bdafe8cc
║  aef692c199fa391369d71ea1278feeaa5e9ea3df82a1b1b08c41e6f66e71c2d629e46926cd5fe262047a3a98da6ea0c1320a7d94b0d346814e31909df932015a
║  1cbf43f928258f6b66a9c34df2a5fc8986e38413c8805cb78e88ea9e6b7fbaec62faa79d8bf4e5c61036cc84f9443f9b4ec4921c80054d88a977cfb6b5dda3ec
║  9a7e7875156948c9af310195f2a26e9147cd1df156191d5f83dda6d8f6dbf9b868c1b039f55bbe8137bac9aaa736ff9115690bcdfb51c55b4cd8cb3d8db4df8d
║  5b4b4a56aa280d77ab46aa8d3695962a4cde414ae9ead437cecd8bcb6b1083968ea5ce7c347c7707bafc5644981c942d8fe4e57a6420c57854fbe92d3bc39fe1
║  8d1dd25f3dc22fc589cc95a0f3c36048b9fbceca7bb2f81d23192635a0585e61d0925e899a00ab1cde224bb528e3e7905e436259eb17b0d90f1a398c55c3c197
║  612189dd62a33817c4df1bf5f5a28c0c58479e7b8d10b35ce3e95b3e4658d41bef50932823e7fcf2c62aeb146c0d3ce380e8f18165885ccd0407bf1b6ace7a4d
║  1b360b7b442fc59a02ce2249c6363b05425e9a574c82f38ca6ca37fd30cfed94895164216c535679ac25a7d88a7d16af9f0f3894e52a346cac7e55e2ab061a3a
║  4dcf57097e156250741673d1e2b04f464bd91907dfb704f57551aa69f90c6553874afa85b36c112ec8d6f270e6cec927d652277753821a5eabe024349bea05c3
║  8490e1910bc2adfd9521bb47153c5fa9d0d84429e4edd4734913d5790ddb9d457dfd30cd72ea023dfa05dd3040bff1d80bbb35daa19e7e7c54d54a4ee2721580
║  39136af574ff00ce9e22033a678d09fd7b6eace1f3aaea7b3d579d3dadc11f2a15838ade38196d36e6f30124851d7ec46916171c38e1bf9051763df36b3b0c0d
║  493e8c6b69ce87a51b2e01e13835a7e3736fbcd5ba586b8912526f51e91700af711e22b760b4ef4f241767761543b0fc588bd83e7dd4f45723bec983d451fc59
║  5c101fd63fbaa9c6dbd19e3e3212a585d86006d6dc78df2a878328fbbe5d394ed6bb8c0deab6e4c1a0fe1c32a36f01f126b088c0d3c0c7dd6639c86f6a258095
║  981714339d45d4658cc2c1517aef1ab2d9f9ffb24d53446e69ea384b6ded658ddb127393b8f35b6d2548563e7f0b653b5668177bb2eac7bef6defe2e26f9b074
║  84144cb5106f54b26e65ca5861cf24580bb6f20589c2a997707a924e12cee0a4ecf11e7c01a3dedf4211bfc5214ec1fb508da98cf1083582b6c59499ba0b29f1
║  b5fa6ac728da000b9f85a181e902dc7105abd6f4809906b3fb44c85f45ed1092d517b68bfcabaf37ab6899e1b9f9388ba4a4c0313ccd9de0120197d0d8486a27
║  9a108cefea05c0afe076cdf955462d814f1758aaceab612943d5d9c1043b2a8e1d6e8bfbaa1908103f1e8ef16ad96dc80ef58d04cc35c982902d187ff41ec6aa
║  8a03f7b503aabd9dafcc5cfbb97836691d9230a1736e5da5787289965ea6f7778bd3953f5a495c11e3bcf78d60f2ea47066ba5cbef59c8859b6d7ab8f3bb0034
║  5d7a27ba249c4e579de05610aad6a1ec743049dd44afb2de1b5dc07fa052889b6a88a4a16f092f0983451f88d0ac73d6da7211454f2a508346c651a7e801d60f
║  18836f476a0e9da7bcd9518080f086c6f97ddfc3a1f05dc149571afae29eb7c4f960b9d8dd27bd0c4158f08dae6ae9b82c947fe8b4fbbfd7f5dd75f685627fa7
║  3b650a901928e73f83d67a991adda2bf6adfb5a4deed59a91dca2150e7413bfd6a50d9064bb507f0e9d02691b894de721c21f7003ca59d332e8395c6b59cc6c5
║  7c78404aa6b990030d96bb96a7063336be8a487200f23c22ded39e6a8c8536be018efe5f95780a211f3a2eab07c862734a7fd522d455743c5c45207103f3e17e
║  6da4be80a56109680e7190d9a987a051e8ccfc5336600de81f4ee0367be6e276e8153f11965f0fc8a6b38f35611104ec029b710dfb1497e725091886a3da45f1
║  bd49240b05de18134ddeb2d8d33034e3722b36528d4e46a3c783dd1b8301011eecd211ce3631f56663053975929247a6e139f30f682af4c8dfec394bd74d178d
║  d45bfb050bc7bed0837885045a33a25d65a66cb25fe0ac1c13273ffd5be04b57868a7b19851aecf7fd4bd7f6f88c36f895d86763a480508c32918780b6ea5775
║  abf91e7ba62a9d987f358e0b580fc69d9bffc9c887d55ab5872d128a924c69b69608791f44d9f69f0a7175d5734f3b65a5f2ccf1eff25dcef05ba333dfaaffcd
║  7b88a9e536540137cbfca96d977ce4f6b65212c0bc0de154de2263964641df4cea807564784d0f9f70b90f96bd011cdef9a6500313572ffd1baaaea0c2561a3b
║  e1c840358df3997ddbb1969ff027f6852b3ef54c221d1d1c2c5207baeebf900e109dd1e80eb7111768a80a8cf934ffa0e1bcfc08c588931a421b19dfda709261
║  d960d36ea1371a229598f7de813ca29393fe9b704cfc9bf93e82725c310bcfdfceb73002ead93a735bd520c74cf6457d3fcbe6cac92a6f9cfef3c4fc335b2eaf
║  84e9e9f594d65dd78eeb0ea915dcd4d88096a58e1823be8f38d4f294a8179707b3b7499acd03b2a2283a0b1b0d9d1aca35a54f255cde843702ca249be4c0aa9b
║  d0df94192b2c5ec708f588ffd25601a20658a7997d62c443824516618b3f55907cb96873bb910bfb29f9091ff6881f209efc636347ab2830e5a9c142db58e3d7
║  37ef6274d330cba487814eb39e3045c97074afe89d633f091f8ecea2520817b14a2176709194c258f4caa29abce4e22ac6dabb75a63221cdf2d2fd839157fa87
║  4996006936b486aae9ecb6c767dff9e06e75d1dd140561fe1cf96a4eb8753b2330434f8fe4c421358730fdc17a73e2f7670d4990eebd77561b4c75ab37ae25b2
║  452c98171bf2d3d8ef3b9146f14c50adbf5bad42ea197b6dda4178cd0d52300889056ba93ecb393cd23336d48961f8012be47c3073e23c50ac16bfde80498725
║  e4c08855636b3aecc465ccac3f9c0b2b997f7ad2685f35ba143ee559c2242b596fe071782461437413f4f65c77231e8630f83e36f2ea0b9825f90c5465f3dd4d
║  c3cc473589b9323d8172d445ee384116ed8c3cd731eb99813500bf84d1eef0f68cae1d2693560a76ad7c0e41c03ab61685836b9c04a22a70dbccae6a2f80880d
║  c2f5b0effb495ee3e58e287bec44de4f1946895e3ddfabeb01b503c2c535b7f91d607d5e4044486df8d9356afb9c1946471e95ea2c30f0a9098088b6b762cba9
║  e8dec0146a6d688377ccbcbf4c026a184e00e54b1c02e92bc2556029a0e4480fd917dbc0ac4eb9daccbfd528611f669fd6fe6dfb4438366f4fe6d9f54a96e512
║  a9b2b62392be97ac50a22f228a78d401e765d01817e8d9937fe075c813f7abaa678a1fed8a49fb6f0af24b778f895c5e85af691662d8cf3bafa9fb1c0a7d2777
║  0a3c40f59968eea048e24e11b9119996d671117ecca75ff53272d227e416c6673344f8568db865a38bfa39b1a6072574f70b8a398c70258d38bf459ba8cb9baa
║  ace48d00664d9d8f4ac3d4f6510f0743f035158f598c80cdad7a5b167d370a013512e9f9e72327d404caeaa34545a45f166e84ecefcb9295f303defee8c4c13b
║  308b306fcb7ffb838f91c68a6533a6f64a0f72b8459388f48ec052cac6c56ee8f6dadfb674a5bf7f5f814906d6d5d5304d2a42a934db494bc64f9cbed99895ab
║  15364aa0f18ff8d1904505f31db489f89289d3fdd16b7b542a0230f634e2c3803b83b2a885ab2e9a5363709864a97e2856016707bca70af7ef3dd2949413b06e
║  79209efc59e1e24789f26a9edf9c312f5c9373629124cdad4ad7289057bfa3b1d7e94dd06dc2510d6961d27a791ffc88e62c8c08e8049de7d34cb6c334623bd9
║  dbd653f74cf576940a224e2414c56ab418b7eb7ce8899a5887881681fd136d6d268daff4d886257739bd1811bd3997b8dd0d9304bbd47bda78c390aa3456ff29
║  4c9a96d3e5d279490d7fb1c2d33ddd5e3793957d5848bcb86d2196e4a9e451813701e88964ca8e3175ed72ea9c22bcf75eb90b257fe82721b480d4620aafbd97
║  e4891ddc64c72a6e94e50e2d05a34b86d08635b546eac27d21dc25e1a5fa41e7d2e8fb769fd0154652fdf253ea35e1c6fafa653080c3fb87385baca3b5b7ec51
║  c387c5dc1133f6752ddbd5b5911f8753cee7a16bad534dca9255adc1a57a96bdf16ff27642d2ec4ba0d3a239c3ed367fe16ddb83771d872fe3b3eb3fc03531d1
║  8bdb424d3d2283d914ec5966032e8f5c0a03ff4fd61e70f7302fe45974348734291ef0391c6f4fb3f2260e44ebdf47a8cca61439f3301b13b323381f80e0243d
║  43afba28f39432f3168718f2e7e663ae6c1a88fecc803e83d420af9cd9275927c57b33554c1119b568ddf243ec192cd5b867ae5513541c63ce27aba884a1b5ea
║  b7ae08d5f0bf2b7eacdd7d81df9825e4ef5051f7ecb0b16e6d9b3856ad0025d1dcac92e27ed6353ec885c55a41003a3fd817342b1208aad8995484f5033a5f6e
║  1174c11f315582e2bf422654c3b67ca448690ac37eed3aa716ca09a9e88ae267671e51ca31961665081e8166b9f5c0823d3eef23b6091640d2db948b88abc2a8
║  b25d84cd9d936a94dc804fa194af28e61f27ad4d52098b3e152fea1c8b2893e64395c77643b428d8bad109def8ed59c08c902c0f0f55779ca212dec22923f581
║  43a2b9ccf2fa1c9fa0c9e20207548aa4b9c4014b575dda00152f347292d8eaeb4754636bac111c5b6a70839ab3c2183a517586879cadc1fb0000000000000000
║  0000000000000000000000060b121720252e38
╚═══ 1 ═══╝
*)
