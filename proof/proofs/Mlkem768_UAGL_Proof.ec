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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ad42e7c512c385e8b3b20f1d53840c7dc6a0d6ea34ca97a308007c1db05c78dab78e41a94df5af28eedf9537f1bb5e8e3421677627ec281c8184b152f581000a
║
║  acbd2409e238d0d6254ae2023012d7cf09439ecaaf661f715cb3c6d6ecef185f96a700b1f3fd2691f66f6731abf99a440620f27a5516835a19d863c3705ef7f0
║  041f424e875e73de10db726b806d1a48a34eb61dd84be6db5cf816911c350938bc780624ad6fe6bc8479c09d0e7dc76cce2c6875721630c3ff19987e7b8e7132
║  af0172727347c12208b59e1ff5cfe36965153f87b9599212cdbad669a6fbf5d139f8e55fc04214ce8cdeec62e6066d1ce264978e0f5e9b5d19c4ff6b48994d69
║  a614f81f16dd33a0838abf4c73bf6164f7d26a6de9eb03545cbce066a8be8d05c3c544a47807a19ee096210e3a905c3e4ee74082ec6645fb1a21c2e32f5c241e
║  70a53e4c02a5b5516ba3a0fa12bc457c28994cb34ae78919dcee12b8f3d25c5e83d8f2e604313b7c3105d6802302906de4f3055acab483b2b5e220ce2ad9ed39
║  928062c513ed8d2b16fde36032fccf8b281df015284bf9fed8148d00a021faa24cf901e76d9abf19236f990e62c8d7f7a7edd4c316fc4d15a32b89bae8183283
║  2defbddfe277f3ea6a504883993ac342faab68aed3684bf5bec0b79409d2cc9ddb24ca3e8c26d74b3587a42410e83b4a8b358d1d3c3950eaf0289fa23013b3d6
║  020d841cc43d4ea97b12e89bc02d68848fe7b2749e0c54f891004a94eb23b0640ac03b4291d2b4c2cb248a460526cc9df821ad99e1e65b8810c9c881a6acfb41
║  1d15b5512bf799a66064a300eb4ebaccb9f231839c36d6b6534ae702c8a0752c69d77dfeb8b6b8176100d07732030141d9f7f4ac21a851f885e57b84168cf685
║  e5fadc65eec01778bf27221d6ab876a0678a627c157f2e73d4600c08028d34f9b683c8f383de3885bd91dc9c67bdb7ea5e0999c824f281be24857e918830dac0
║  446473676efc2fc2cd005566a65f6bf319b574b2c12580c78e1a3cd6e5bf44f80cda2e674230454013a2087013c5322c3ee7e157d54f70f721e6652cc5758e76
║  706d97898670bf46865d7b615958205eab2761f3c6c65b5ffbb77e6704fec17277cd1d0147f4f4b24950beb31cee1bee76c9402cb1e53fd12ba4a6de84a53992
║  2343931f6f0ca37caee100f6788467b6ffa856c3c08239eca83735ebc93d1a1f98e1b6321d771d61ec3c6333105131c15aa2019e61266623809823415fe35a75
║  c7e053e008ec7820bb70892ecfe45ed4f4f5dd2c4ceecd035aa9b649a956f7dd1f324a6dff9a1fbf6912d1b8ccccabc6779ed1eef9067caae53c11f3e2728e21
║  5dc06975d2f7ec7daa62808b1d6900c95f238353f82ad233ffc14ad3756053bc3f2f1cbc766f3d74db12adb13fd454caffe9770905566ad8ad1d5fe32cb292e2
║  4d8549dd7bd504284aa49a0b5233fe1a54e9d7af033b47500f62444e6458aadd3333ff4f45f4d4344809ce9c26e814acdf46ef4b43ed37a59cdbcf06ced15f56
║  6b8e531ee9e6291be9c38bda115b076449275a56a0fe2f1ffa236627dbba6d83b751bee7d4615bead9b0f59ac0c18b317a2ad8b01483b7236b9ad6eb7df3d8f9
║  e3f390ac08b160f4b9f367579d1a470d1065c525df05f11ebff50f964f3122f47c7ba739878ed9891a9d43908557812400b08740cf379eb11cfe635f1b7c8706
║  435d519fd2aa66b88ee816122311dee82166a90c968bb85f953b9592b43eda58cd8e47b4fa9c91c88908b648c26672e3eef82c02a367a4b5fb25b8904978a693
║  0ab0edbf365a1551d53f14b51420b355bb84034af30ce74107a6def95390c129713ddc206f5b11d2755dd73ea3edb3da45f0ea243d0eebf989a476f3b1bb2477
║  249604d6385cd3ddfd49da5b1e81749277767176475e67c06eb66d386bfc72248b9b9f5b28cb42af575d78309c9cf579712fcf57361d2af8f0105312b4171d0b
║  3f12ac19017955dcbd10f2f35547f99c653b07d35b3359cbca3043f88d64e68bde83ba144c4c7d2d1365cdb7ba3e6ad465da31a95a820a5e5a7dddb16642e177
║  f1c9048b44e8723a679e8e2cfc6de9fad4fae495e34f44e579a91bc6b558833e6df0bb1d9e920d4df42895546eafefaf5959370cf4c399ad9a8441603c035ece
║  b98d4307e04399a0dc47e363cb695280284265fab27f2fef31859fb812a1b7b29de8b2fbd8a316f2a20665da679617de314a35b50d13605b5208df119b475777
║  a8f205c804ca72c91d51a214f76422001c29b066cc7c2a1eab5ca7c05f51c648d2102687679f7027b8af9e266b4057e3a6e35a58e98747d8dd81e0812794cfed
║  4fc57c748d21fa349ad94b0e1ec53dc2b41bafcf182803e47608c12de69e63e706e2911e6531a0069fd147aaaa31d574054d437757cd32729f3a0e996b3d64a5
║  bc5f6e7a9137dcf41412982cf2369b5fce19131e5b75bff7ae95f40dab2f5ba9783f0c176efdb4a4bff64d152f2040b4b21e86f29dd8e705da8c9303973d643f
║  a033228650f6c867d6be71c9078220c9b37d672897f5b23d5cfbe087c6fe9466438fd1a9ba6f3f11eb703914149e221a150cd69fe4a1e9cebbf2fe3943f734de
║  07356fcb8687d4a5437b0a2e62d8421a2960ffc1e0b0f8d9e8b2b2be7ca7309298cac0978a86e6eed4eeeb6f2da484d63ee03b0c5122ed14c94d1360deda5c31
║  cadaa702eebcad10db0499a2a21c55cabedd60b6b5d919d482132c641e566259421c67f5516a346d0ff786eb3636e55eb61625a12e32670785fade3ccbdb32ae
║  ed51c063478db389a640dfaf8cee8b589c04f17ea029f2359ce1b9656f09437db017bfc76b790d42d634c1d1439dd563ac66731df941402d80326be515491aad
║  e39037dd18d7ef50c1baeaaf8c1d3d3e8275aafc82ef8bf99bf283843f510ff5081d1e54a669f36d7eb506cb29e51d1839b389271d11b98c9b21dd701d75b499
║  f6bd368bc4e5ae78183ee38378029558622d971d7473b94d996864fa2976e10dfab5c0e90ed45e4107dd4b116c393c30a09102bb741459a8bb519bc3e58b024e
║  74410072c99ae6296ff483c4c8efccd7d608f803804750152b4f2e50e63b3c885b2df47cc47d35079fc6a020616ad599ff4e3bf09f1a8bbff9c1c698c07c796e
║  a0fd1f5328c8481d2a0593559f731f0dabcaae54b96f267fe7dd63094f9a558d1c86f4960599dbe67930ffb25ea2462b92792ceadfb45eee9018b649573d4312
║  d53a43f11efe2d783fe097b717d7955c10fa711aa8267b11145cc731473d40cca51975861284ed6f54b166f58806785a6423f8b218ff0ca684f3dd3910e188bc
║  dd359eea56ad44d9f829e2b52ee6de9dce0f35f8aae8e7b3bc325d55119a6df8f4f23f3da8a4a85caf6ed0b06685f0ba4a2ea833ff700b51751494a00bb049c9
║  2b3efd379ecefa1bb4f1b278774f4c072deb94759690a3fd71d5863d636133ed2a8af2c846e5759b861895f9b079c7cb6bdb8fd53c426e3d3839bb45a270397d
║  c777571c2d05fdff9dd17ef18eea2bbb671e4f5983f0cc9b2b2bc84c59e5703474040f5b1b0caae804dbf11ab031d548be9464d889ca5ad3dcfed4fd091149d5
║  e7b103763ff3c1912f98c27bcbecdec7a690d7c60bf6d850a8124615256f0367fb201b4274dc783cbd8b18bc1d661d8cf980a92318d7083d4741387635b59fdc
║  e90d4c5a0da74d7a3eab33b2cf5f655acbdede01d5327724e8b4e96e5ded253136cc7f84bc71d6c1b64bada7608598e6c093e39669ce4e5ce9ef5dbefe1b4513
║  2b85d36bc6b24480dedd29b708a93119933a706e15aeec1c63b737b833ff58e1aaf0f148ea36e6b1ddc9cb6ef3aeed8665e93ba0adf651e471806a5fc7233b11
║  1202b21af887c74db32a70ae431bdf3f4bc722a291fb8a9248f68de8b2beb4ad132fe094c16af5220e2f0b72b8bf23ca6467ac4f2a208b9e3cd311b077a986e5
║  b0defa1bad2e4ed739ed62072e81b5afcc47d3fe32c6e8e6df63a820361271cba53a7e39f9d7ed3eb5bef4beaa5c34deb08168067f5756202e3b2929a0743e37
║  00213ac523c147a2931640dc2a0a9304133175bc93be9d4db9f5e87a913d4ea6d92e26bbe9a9110097ee4eb2d92acf8aa8819278864e56317b4384fbf916fbf0
║  1eb7744ff80e0eb1abda40b41bedbddf285b02b96a0912715611b2305c7a83646ced29a1781ba0d38c8e5a2c1026ac081a25e3bd87e9464e6c8f8bfb35d4dd8f
║  16740a382783565e4f104a13550f24c2b567bff3b8c4bfec78a13e4da8d90b686b87e628a660e2c2966792c41bbae9a86c355bef351b57420fa44ab4d8b88800
║  6c95085b52ace37ac6f07086fac0863de62e4b8a70bddd84a192cd8d27eacf92799838d18e708a98ea7813744d7e366439a5b0d791b00d4aa007a73b789168b3
║  389dea50c227aa826d1b399a0951e427add49b0c329239861dd2673d884f4c28c1cc4bef9130e12447c7d325c9c062e9d90610c7542151543c34d9135898dc24
║  def762f65c63850fa305c978a09dbd7ca4451b2821e802d061dc2b224151be9abbc036c612d6a869c463e38c7b497f9f3a4b7baa172653be80057d2cf01e37f2
║  7ed51a8b6c7128f0b80cc3135516cd380f95f4a77e118ae5f44e646a68d85f9b30af5feb8d77392adc8fc2e5898cca9babf98625570648c214058dae23697c46
║  039d72b6c89b3e02d54a4d5981067edbb810aa911dff7c68846193149c91d7624dbe9490718023e3f24ba8c4996357e15d4e45fcc028b6cfa94a64dc0fd01835
║  7148c3775dd649166738b2d654b5563a7749b3924300b5221171764b1e8a67a7a52a45ffbd0b44df675170687b670c256f29f25ddc932b6a41d2ee103223ea39
║  50834ac6871f4534c2f89c824239d95d19e304842de95f35ee50bd32c3dd12b066c3dd5baac16d0d4c54590ee8fadaeb711d5c9c818288b2578affa91022b8b0
║  ce1f118dffd44ba764487bfd528bb2baa850b3a225a3f9d6a63452e32a2c13107e2b14f8398afbc9020336a7ff71153fd4215d948a0e662aa8c3b6b1da7d678a
║  9192ba69d1603b7e3c1dcd25e1774c9823759917bcb4489c60145736cb86f38e4baeb905b7ca0d7133ff57ffb2ae12481d3802c7380939b1e42a6f690f7e251b
║  61a6279d376ee89ef107d2d38c9137d11a86a73ae358ebcdb3fe6067949304b2ebdcb3b1b7c333904d31c9c3287fdeb20520494f452abb258c43313c878516af
║  5e29cc5b194ecee61a2f6ddb91a9b4a990e7fea30a14228a5369380f3fc2a5a978a1bed785e7ad9d420776048c029d4b0521559557e4222f855a11437b42c695
║  a731c5225349dce74b3be83633e94183bac36dc0d3e4ecb4743cf79eb4c63b6356d81459362cb48c755d466fe54a22aef339f8792a88da679a8ac3155aee676c
║  f7a608a053cfd80c4f1422d4bf05c47ccb3084de35522a451f32471b5cfb480f36c9aa256e73a3653d68f7bdeea5e704484570f3ea16810376ea96d98cd84e69
║  93cf6b9302fb2fadfeba78d1ec895ac92376cb4c747a99cb46b53b96544528d48dd7c45b2b150ce465792da8412e729f1640e6401e027967e0e8354f4b641af9
║  db70ea32e781d002d7d55c293eb8abc77900f500c2660049c26dc1d0b514240b81b47756305a0f5fd8d50c4be5365903eb7f61a378a3885d82e4f1e2bf6ce321
║  ecb4f82ea27b31b50d205faf5b273e7c6ee1fec79dc949fa3cee07a9b11c57632eaeaf6c2b970427572f6cf69b006b45d6ef5a54ff4f63fcec55c871ac68aade
║  65bb3480a94479d15288e590dc5d835c33605e7e0ce5a7e792aed4a6434a3fb6b69d26c28f3ad85ab87e659eed3da5196574af4de53185b4c477a8fb345464df
║  be9739b816c3d7aedef9f8f4f62e3ec3302a6fe9c0cbfea6b1053c97678078f5dcebf74fc422eff60403a6fd7d0fe7855ff9e1d75db861299b8b1fca10169779
║  2c970f2cb26294ec34b89a79de28599fc3a7721c91ccd195b503864c4167c84bc6c23846f95d94ecf3b2feb17f47f412b072eb48896cff53470cb31c872a9883
║  a5216ace352425443bf98a2dd103b85cc8e23a2a53cf499fe88465fed50c611e740449f16939bbdb51082b1ba50620cffdc75f0ba0f0d97ded0b0b39ae69bc50
║  c1bb0ecbcee3694027b2d23dbaf4590c1c0ab41e5310fe3a55a6dc00be6c02b34cb8666f5b95d9fac8e808e37efae7a5ca4e82197c300c60c5876b7ad5fa9bca
║  0148d1a58c6aca577c41501312b61e04efc3f31ac1beb87757782ff412cda46438802d8d6467c43140322c3da3cdfd8b8c36a17afb29bfef90def85f076d20fa
║  bb8472fb131b78fc0791b04f9c17f9a4f98e672622dfd08d4ced639355f6947266a099854b5a5caa2c9d8ad9879de3f9b454d293ce5474c98074129af37ef35e
║  ae2f4d83f2d476c90ec7e1d2399c3c0babaac42bab8acae6c3e04039943ca95b112e7eae190e993235ed65030a29ad2d893e0cc92f1d9935c410d78b6d9426dd
║  4147517b7c98b3df0988b5cedd253c3d5e7287979db2bb2d3b5989a3d3d8e9ed03707aa4b4bd2347818bc987c7d3282f34384d8bafd000000000000000000000
║  0000000000000000000000080d1720262b2e36
╚═══ 1 ═══╝
*)
