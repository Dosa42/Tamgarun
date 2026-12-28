(*
UAGL ─ MldsaApiSignSpec87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported signing functions against FIPS 204, Algorithms 2, 4 and 7 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof MldsaApiSign87_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* lengths out of range: the result is -1 and the memory is unchanged, for all pointers *)

lemma sp_ret (s : W64.t) f : u_add (u_sub s (W64.of_int f)) (W64.of_int f) = s.
proof. by rewrite /u_add /u_sub; ring. qed.

phoare mldsa87_sign_internal_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_internal :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (4294967296 <= to_uint v_mplen)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
rcondt 4; first by auto => &hr /=; rewrite len32 /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

phoare mldsa87_sign_ctx_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_ctx :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (256 <= to_uint v_ctxlen \/ 4294967296 <= to_uint v_mlen)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
case (256 <= to_uint v_ctxlen).
+ rcondt 4; first by auto => &hr /=; rewrite len8.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len8.
rcondt 4; first by auto => &hr /=; rewrite len32 /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

phoare mldsa87_hash_sign_sha512_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_hash_sign_sha512 :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (256 <= to_uint v_ctxlen \/ 4294967296 <= to_uint v_mlen)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
case (256 <= to_uint v_ctxlen).
+ rcondt 4; first by auto => &hr /=; rewrite len8.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len8.
rcondt 4; first by auto => &hr /=; rewrite len32 /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

phoare mldsa87_prehash_sign_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_prehash_sign :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (256 <= to_uint v_ctxlen \/ 4294967296 <= to_uint v_oidphlen)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
case (256 <= to_uint v_ctxlen).
+ rcondt 4; first by auto => &hr /=; rewrite len8.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len8.
rcondt 4; first by auto => &hr /=; rewrite len32 /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

(* ------------------------------------------------------------------------- *)
(* the specification                                                          *)

phoare ext_sign (k : MLDSA87.BytesSK.t) (M c : W8.t list) (r : MLDSA87.Bytes32.t) :
  [ External87.sign : arg = (k, M, c, r) ==>
    res = if size c <= 255 then gres_87 k (mu87 k (dsa_msg 0 c M)) r Params87.kappa_max else None ] = 1%r.
proof.
proc; sp 1; if => //; last by auto => &hr /> ->.
by call (sign_derand_87 k (dsa_msg 0 c M) r); auto => &hr /> hc; rewrite hc /=.
qed.

phoare ext_hash_sign (k : MLDSA87.BytesSK.t) (h c : W8.t list) (r : MLDSA87.Bytes32.t) :
  [ External87.hash_sign : arg = (k, h, c, r) ==>
    res = if size c <= 255 then gres_87 k (mu87 k (dsa_msg 1 c h)) r Params87.kappa_max else None ] = 1%r.
proof.
proc; sp 1; if => //; last by auto => &hr /> ->.
by call (sign_derand_87 k (dsa_msg 1 c h) r); auto => &hr /> hc; rewrite hc /=.
qed.

lemma gres_kmax k u r s : gres_87 k u r Params87.kappa_max = Some s => gres_87 k u r 9362 = Some s.
proof. by apply gres_mono_87; apply kmax_87. qed.

lemma some_ex ['a] (x : 'a option) : x <> None => exists y, x = Some y.
proof. by case: x => // y _; exists y. qed.

(* ------------------------------------------------------------------------- *)
(* The specification returns a signature within its kappa_max attempts: the
   program returns 0 and the same signature                                   *)

(* ML-DSA.Sign, Algorithm 2 *)
equiv mldsa87_sign_ctx_eq (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_sign_ctx ~ External87.sign :
    v_sig{1} = _sig /\ v_m{1} = _m /\ v_mlen{1} = W64.of_int n /\ v_ctx{1} = _c /\ v_ctxlen{1} = W64.of_int nc /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\ inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    arg{2} = (k, bytes m0 (to_uint _m) n, bytes m0 (to_uint _c) nc, r) /\ gres_87 k (mu87 k (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r Params87.kappa_max <> None
    ==>
    exists s, res{2} = Some s /\ res{1} = W64.zero /\ sigout m0 Glob.mem{1} (to_uint _sig) (to_uint _sp) 1536 s /\
      UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient]: (gres_87 k (mu87 k (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r Params87.kappa_max = None) => [h | /some_ex [s hs]]; first by exfalso => &1 &2 /#.
have hs2 := gres_kmax _ _ _ _ hs.
proc *; call{2} (ext_sign k (bytes m0 (to_uint _m) n) (bytes m0 (to_uint _c) nc) r); call{1} (mldsa87_sign_ctx_ph _sig _m _c _sk _rn _sp n nc k r s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
have hc : size (bytes m0 (to_uint _c) nc) <= 255 by move: H => [#] *; rewrite size_bytes 2:/#; smt(inp0).
by move=> _ rs ->; exists s; rewrite hc h1 hs /=.
qed.

(* HashML-DSA.Sign, Algorithm 4, with OID || PH_M given *)
equiv mldsa87_prehash_sign_eq (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_prehash_sign ~ External87.hash_sign :
    v_sig{1} = _sig /\ v_oidph{1} = _m /\ v_oidphlen{1} = W64.of_int n /\ v_ctx{1} = _c /\ v_ctxlen{1} = W64.of_int nc /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\ inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    arg{2} = (k, bytes m0 (to_uint _m) n, bytes m0 (to_uint _c) nc, r) /\ gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r Params87.kappa_max <> None
    ==>
    exists s, res{2} = Some s /\ res{1} = W64.zero /\ sigout m0 Glob.mem{1} (to_uint _sig) (to_uint _sp) 1536 s /\
      UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient]: (gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r Params87.kappa_max = None) => [h | /some_ex [s hs]]; first by exfalso => &1 &2 /#.
have hs2 := gres_kmax _ _ _ _ hs.
proc *; call{2} (ext_hash_sign k (bytes m0 (to_uint _m) n) (bytes m0 (to_uint _c) nc) r); call{1} (mldsa87_prehash_sign_ph _sig _m _c _sk _rn _sp n nc k r s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
have hc : size (bytes m0 (to_uint _c) nc) <= 255 by move: H => [#] *; rewrite size_bytes 2:/#; smt(inp0).
by move=> _ rs ->; exists s; rewrite hc h1 hs /=.
qed.

(* HashML-DSA.Sign, Algorithm 4, with SHA-512 *)
equiv mldsa87_hash_sign_sha512_eq (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_hash_sign_sha512 ~ External87.hash_sign :
    v_sig{1} = _sig /\ v_m{1} = _m /\ v_mlen{1} = W64.of_int n /\ v_ctx{1} = _c /\ v_ctxlen{1} = W64.of_int nc /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\ inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _sk) 4896 /\ disjN pK 648 (to_uint _rn) 32 /\ disjN pK 648 (to_uint _sig) 4627 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    arg{2} = (k, ph_sha512 (bytes m0 (to_uint _m) n), bytes m0 (to_uint _c) nc, r) /\ gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (ph_sha512 (bytes m0 (to_uint _m) n)))) r Params87.kappa_max <> None
    ==>
    exists s, res{2} = Some s /\ res{1} = W64.zero /\ sigoutH m0 Glob.mem{1} (to_uint _sig) (to_uint _sp) 1536 s /\
      UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient]: (gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (ph_sha512 (bytes m0 (to_uint _m) n)))) r Params87.kappa_max = None) => [h | /some_ex [s hs]]; first by exfalso => &1 &2 /#.
have hs2 := gres_kmax _ _ _ _ hs.
proc *; call{2} (ext_hash_sign k (ph_sha512 (bytes m0 (to_uint _m) n)) (bytes m0 (to_uint _c) nc) r); call{1} (mldsa87_hash_sign_sha512_ph _sig _m _c _sk _rn _sp n nc k r s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
have hc : size (bytes m0 (to_uint _c) nc) <= 255 by move: H => [#] *; rewrite size_bytes 2:/#; smt(inp0).
by move=> _ rs ->; exists s; rewrite hc h1 hs /=.
qed.

(* ML-DSA.Sign, Algorithm 2, with the empty context; the program uses the low 32 bits of mlen *)
equiv crypto_sign_eq (_sig _m _l _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  UMldsa87Api.f_crypto_sign ~ External87.sign :
    v_sig{1} = _sig /\ v_m{1} = _m /\ v_mlen{1} = _l /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\ inp (to_uint _m) (to_uint _l %% 4294967296) (to_uint _sp) 1536 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    arg{2} = (k, bytes m0 (to_uint _m) (to_uint _l %% 4294967296), [], r) /\ gres_87 k (mu87 k (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)))) r Params87.kappa_max <> None
    ==>
    exists s, res{2} = Some s /\ res{1} = W64.zero /\ sigout m0 Glob.mem{1} (to_uint _sig) (to_uint _sp) 1536 s /\
      UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient]: (gres_87 k (mu87 k (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)))) r Params87.kappa_max = None) => [h | /some_ex [s hs]]; first by exfalso => &1 &2 /#.
have hs2 := gres_kmax _ _ _ _ hs.
proc *; call{2} (ext_sign k (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)) [] r); call{1} (crypto_sign_ph _sig _m _l _sk _rn _sp k r s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
by move=> _ rs ->; exists s; rewrite h1 hs /=.
qed.

(* ML-DSA.Sign_internal, Algorithm 7 *)
equiv mldsa87_sign_internal_eq (_sig _m _sk _rn _sp : W64.t) (n : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_sign_internal ~ Internal87.sign_derand :
    v_sig{1} = _sig /\ v_mp{1} = _m /\ v_mplen{1} = W64.of_int n /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1520 /\ inp (to_uint _m) n (to_uint _sp) 1520 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    arg{2} = (k, bytes m0 (to_uint _m) n, r) /\ gres_87 k (mu87 k (bytes m0 (to_uint _m) n)) r Params87.kappa_max <> None
    ==>
    exists s, res{2}.`1 = Some s /\ res{1} = W64.zero /\ sigout m0 Glob.mem{1} (to_uint _sig) (to_uint _sp) 1520 s /\
      UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient]: (gres_87 k (mu87 k (bytes m0 (to_uint _m) n)) r Params87.kappa_max = None) => [h | /some_ex [s hs]]; first by exfalso => &1 &2 /#.
have hs2 := gres_kmax _ _ _ _ hs.
proc *; call{2} (sign_derand_87 k (bytes m0 (to_uint _m) n) r); call{1} (mldsa87_sign_internal_ph _sig _m _sk _rn _sp n k r s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
by move=> _ rs ->; exists s; rewrite h1 hs /=.
qed.

(* ML-DSA.Sign_internal, Algorithm 7, for mu = H(tr || M', 64) given *)
equiv mldsa87_sign_mu_eq (_sig _u _sk _rn _sp : W64.t) (msg : W8.t list) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_sign_mu ~ Internal87.sign_derand :
    v_sig{1} = _sig /\ v_mu{1} = _u /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1520 /\ inp (to_uint _u) 64 (to_uint _sp) 1520 /\ bytes m0 (to_uint _u) 64 = MLDSA87.Bytes64.to_list (mu87 k msg) /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    arg{2} = (k, msg, r) /\ gres_87 k (mu87 k (msg)) r Params87.kappa_max <> None
    ==>
    exists s, res{2}.`1 = Some s /\ res{1} = W64.zero /\ sigout m0 Glob.mem{1} (to_uint _sig) (to_uint _sp) 1520 s /\
      UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient]: (gres_87 k (mu87 k (msg)) r Params87.kappa_max = None) => [h | /some_ex [s hs]]; first by exfalso => &1 &2 /#.
have hs2 := gres_kmax _ _ _ _ hs.
proc *; call{2} (sign_derand_87 k msg r); call{1} (mldsa87_sign_mu_ph _sig _u _sk _rn _sp k (mu87 k msg) r s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
by move=> _ rs ->; exists s; rewrite h1 hs /=.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiSignSpec87_UAGL_Proof.ec ◇
║  kapsam ─ 15271 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  35c4446a68e431f600b267754948252b0ce87c6c7ec2329ef736ec2af58a6273bb9b046e41791952981131b0802d5af53d0a9407dc6f37174f2f5fe1e80add09
║
║  e2ffaebf0a7592c169f1b3983cca037c15b6ec8383e73279b597abcae87d33259cca916dd1e9ceb14db48308a12498041e00e4f2c7d0d1e524a88a150cbaf919
║  d77a5eb49a30edc84d961883b9f50cc2288d151947046cf4336b00cfe24963aedba6ae911b20d3c72f8a70e79dd55df22f691f858012f35acb7cedacf4eccf37
║  6bc0a94b4e0e94ff8e11f2f46a2acb2def10f4552e1c9283e4e8c98cfbe74dde40f7e04a31b8e247debb8683a62e2f3a9194ce7308697ba54506adc666de78a9
║  170e4a25e9b8c3a3d6b1e1f71aeab2f08beb12963cba4006ed52be57b1408a524a70257ec02a97465fd6c41fa723db1c6f31fa999bd639fc9094ad233f196829
║  a3351b69bcd8b0343b4c9443fe11e9a6b0acbbe90f21222447fd9937bd08bc1e181dc0e901eb56d30fc9062d981a54c7ace72294e6640d3f1b5617d3f927bc91
║  0c83db6b168c1f009cbb807b1b4a9555a20a46caef126d4bb0dce3528955c6c177aedeacce545855df08e34f9805df79a3b2aa490d6283bbee6f9f36dda683b1
║  cd8011c4606917c4254a6681c5dfe9b3a1585ecc9371a6913aab6deac8d7889789a753e5fb5d3ed772591e9389a4b9036130f0b098a2f9fe4725fef45960a3ae
║  e38e0374520b842cd4772d72e832c5b6680e29fb37f4f5b35ed8572f45c12ac9face46f5dfebe4c9c4c6ea1a92dafdd32c9571459a6ee80318f0266931cef6f5
║  b21ec36a4bd7f8a9a1eb954279e2ddab9f7320de1af97b8306efeb533d279fb9b9883a63fa7e1b7a1093e0a8a2956c53b0ed08fdc0d338bb1897953f451198a7
║  fb9d9d7b002158fcc941ea6177706e7c1d7c57eb4da2be8b9ed9389090c80deac932135f3edc187571f35ac0e990794ee67f92e5749244558151723eae5a2fa4
║  f5c16fd6aa683e500cd9e42dd50491d6beff66ff34a552c318355ded0ad1a903e8bffeacda55db0472946a20da4f19803f9f34ffd752322527d824d1354b1b7e
║  5e1251ab1a151dfdff544bd659aba78a1470f2bbf138ecf530d2c04226269f563c0af3011269646a7355eadcd8c68914cca624c26992824bb80184fd838aca91
║  2ca134b9c20433088dc1b1a8cb37bfbf6908ef2cea2ecf9026be4582c0137c9091eb644e172f006068fb8d253522dddc6974ef1a360be7c52edcdaae5de90e9e
║  2bd6c3b52cb1c80d0e7d53caa6f1fa1903b28b1767a3c216ed0c17695d56101befb8f5e88359930aed0008c5001948cae7d9e883b5d0e3c8adab998bc65be297
║  b1bd7e53ffd4a8dcb7275499b3328950c69511887439bba30f636a1b390ed1f82eb73b68ee2490dbe628480ab8d07910bd4279bf7f005fa3e4babcca96b4614a
║  24180ee800c5b29897c690fb36f043b01df234cdbeebc857bf307f3fa9e3ad1e8dbf7197ab8aec605a4d647c9775321cc3cc9f84365bd1838cee77ce906cbd4c
║  0982962b41383a842001c9e90cc219d5b425a13a2e86c1a0853ce42cb43d9e4b87ebe1d362505cbcc5acc65b0dff8a7b1f1115263d92da8302ab3e5818c3a084
║  dab1c0e2b1c1111e015a033b3a13254cbc685a22f5e74eff9b3cd96832ea1ec8c6090e42ac60d215b6d3c139ef5a01b6cac2130920cec9dab178c61b7b0f74e4
║  2b0c3483cf140a0f7c5b2c3081dbdb5bbfe5f215b6255f70e60cb20aa57c2fe81c70e517e92065ca3ab1354d57dfedf0f77a6bbcd5fba47592cb85bdcf7b0578
║  fea096434bc440b2ccce5ee74fd21ad7492423ee37fc5f7350d5b54c742a41ad968ba968907640e4d48511189f00b83388f8b9320ceb573771d53e0290b9fbaf
║  b0a258724bd5782f24e809fef40ff7501651ec1122be91979f390b1d318067fa13bd456d8cd7b48a0cba36bb4cc809d308d3129ec7e2dc2215b38259db53d913
║  445f33a0b9a73dfcf06270097408b439700a3246eea1043c6f2f6a51bc3b828ef1a21e2a947cf18fd2e728111ef88ed3b0791dc7513942a7ba2cc93b74437fe9
║  90e3155577b83d9e814c0b1da839a321cbf697e46dee394b3d6017800fd705a0013b54a3eb9d60a4f4c47dc922168be4e0e308ca0e4b82316c9ae1a90f9dda6b
║  749579ce0841e9f380152b7ff64c11d5b01f6f92c92fac9bf126201f73edaeddfdda826e5625c744405f549387ec6ddbf1df35f410c86b8f998677b1d6c5889a
║  0de9d78b0497a2ad487a7d3409c7e4a3a79ddf87c30d17f4f83604162c4a1fda2d4b30a94226362357d593d80846bf8dd855d5967fb9f10ba875ec4a05c732e7
║  32a08b0838345851c0990f528b64353160636f31aa111f7a7212eebf7947a844ec12ce2b929451e358612a7352b401985c9e1f57ae652be9027f8a2655e17013
║  16032d6b18d047eb7db0d85a1c1873350ce049ef43a12344bd2b841e38ca920f5631913e00ac5adcad0fea43af4645eea99625ee2069fbd863578522e5839d6a
║  8fb522f778ea1afbcbdc929a488aed61b6e4419a9d20e0820da3138b80003b5ba835041adc2d1b9b7ae472b4b2474db4fa27536766657a41f68300d3ef07138b
║  e5ad531fead598345e4797b05ffe2db5d1f77378554859239d17423617fcdcf9d155729d6592e8e698802123d30b57680b932b3c25e0025c350afd38306022ae
║  b27eae6721f6dce0e52261fd5424755e500846479d65009ee84dd5603e3c05665979aeb0f76aa20436191157f64e9f67f5723f740c9c3457e58c2825c09be176
║  97f63ccca29c26312e838871071847ddc666fa94f6a302f123bb406e82a2f33dd611ba0196c2b16ec725cdc4a3a85a9958d9aa67edc6a75066cc11a1f9b1cc1e
║  18dd1cefaaa81dbe22c95a58af190b5628d3b045752d55a8e21946d175eb824834d768d5855317e273292383549266a626ef7077377af5cb11a6c0b078630ebb
║  fd6561c635f7b79ac645e9511a7c898e0e26bf76fe623a65ca52d48b666fa3ea7cc2cf763c4bb3753ecd4f2bcb6ca2c9b4a592b3b3b59859745c0cb2fbfb3ef6
║  4c224cd89ae02ebd2065bfc60328216707c4edc658219a3079bdc8ee8d737082f60f21804224ddea4322bedff4fc350db791e20e956349118de293a4b30299d7
║  09034f149b6f813b9e99550c861096cfc86ba165ee7e133fd09bd8dc3e5cc3b868c55eb799713fa96c44015d441c66c6e69bb76d18d48b8115445889bf6fbe2a
║  db284c2c4b617084c0868a9d555e0b70641765123a49f4a8d3ff1ea475d3509ba5eab162026586cc5839ef8c616c99f2164c23ca70d135f3db2b326a390116aa
║  0d974577b6f9a0829529eed53dce45c56872742a353311abbb636bc6f25cd1491a3910f44bf52fc46b855d1239fd9ba8ddb1ad57524a7b5f37e0df452d23a87c
║  9e6a42a183e054f4458f4295b26ed6e97213fb6821dbcfb25ab7de1c69bccd94db89bb8610f45070d8869ab690989d4c9d5ef6cdca59589eba08f2013d47d3f6
║  e87e46dffece5420c292097ee0567877b551af26975f039605432642b80f432590c33bc8a7c87a5ddfc36cf59b61bdba65f3d8c202f559ebc8e4ac7cb9a46e66
║  32ad3c327844b1ecb372278ecbeb9aa8004f053cb10cc0ca409a5c03c21008c668018382b4c1aa0c6197f58cc47b4b23bf1e1b1af5b2cbcb9919ffdfb90be3cd
║  1fdde3a9e839d3341d7fc811ff2043bf41d44683f336c82a9b628bd76a5227e49e05ffafc6b9294d1fb86ce41e4a2a2ed2737851824be7c83d8f481da37716ab
║  02cdc41b9ccb5a8104124742b16ef655abc3a7f62141810a42d42b0bdf6ac762cc32234c0b98cf137dd7696217b3fec0a998d48e2cc81290fcc53c31959cdcab
║  37c3bf59509120e8a30b99a12c06abe6b74964935ec993427426af98d31a17d1f597d5d0ce57af1f6f0571e82b9cd7cf08fbc82b373539ee80bac1667fd28b0e
║  7ab4a782e134117fb669e2114e419d253ed706474ee2ae721540a97a16d29af3dd07b5351f0d4ae7665662060e8deeb95e7646a2851e8500fb218566b3ac02e0
║  4c4463fef0814c62d36262f3f081c9a69b15d90b92d27c4d6a63f73a8da3215c5a6c1cc08b054d5ab9d39d8d43bbc6f162df718a88970ff6fbfe2b6d88c006fc
║  710d838edd4f2e93e84aa3c3b287ad91e54a8c120572f51e92db17cea81ab1b64f7966a91718ff26f73fc4c42c9f50e6053b0e4b30e1fd491114854d156349f7
║  be506851d7514323a0a09e7bdcbf229ce05b3c63cd5c9f287ecbc19b6edc02dfe486e1ba57fe65f30847428ad8a5d9e4cb3fa686790346bd605d077d86729bb4
║  a4b94925efc7676906e99bbe39ac53e6cf1d4a0c0974436f5d6e00bb8be5edaee61aeac9e872b98fc95d23937bfd7ccb21f3c81bcc9d67b2493f3a5a1622335c
║  ebd3b2d125789a8324f8e15be5ce77f806f25f66f5ad65bd7c9807a8e1cb4e5d7edbba6f2e94ddc5614d32c0946227542d29a1fbc65724c6cfd030c49d7e9e90
║  7773e08c85d676e657c40cecae50221d7a0309e524730facd6434ab7c8c7d3596730a84a132e1ae6059cffd2302508f84467a4c460813278cd558ddd1a66d94b
║  ad7711d6b57bb2330a22fcae80f7a3ce22ff838c35860c6c6ae836047231f5ee2ee4e35dc473f8c7e68a8a9214312eb77371764c377e614ea8ca821563f64788
║  a5c52bcbe8f8055b1d8d543f215f35b8a26afb56c730ef250a8bac58394943897fbd38045664883d67e65f027553415dddd3661574f02ba4c0832dcda72b35ec
║  d3361fe70871a87a8207acd6e779c1b6ca5b41598608d18496fab7f2b64e09f5b8259de657f42588a9fde61d37f569cee0e97f8ec6ffdbef1baea9cfdc1ee721
║  0a9cb7a3d79069a4cd294a9bd9fa8f8ce19db7ae3dd6795ec25fdabb7f2d753eeae99125b3d12e8b7e95a7740f14e36f91d9aa6eda714536d9d59cc1c1ed5d61
║  f4b0f3a922271c39afdbec4623d9f5c4d71cdff6beee34a8e40e49a491bde6a251ce952e7c6581867f357108f58be34be63bd21a86acddcf629ebf7cf43e1b92
║  69c8f30ae354ceacf64b7bd1279962250551a01c177bf7191ee6f9b5ebe8e73d87c4e5bd110876aca083b14ac0da29853a2347a89573788d0af99ec3507f170c
║  6fd96e9e607618e26dbe280af668ca1fad17473e594ed0477ff8bcdb2e7ef590777789c00962b16b26b5b6295744d130007161c7860a6370542812c17e5a5396
║  a1c878eca8f7136144e581d96ff35f28b8e7051c89a6309852d7eda9991812563a76a73ae9dc4ebc402501519e2c1330b80fd43e74c1cfdf3f47527b16cca7eb
║  56197fd03e173b7760d733f3d5d334084f3561a1c5278dfda1b553cca74afaf9fa503a33cce817661ae5cb449ace26e21c6ab737eadab246990c52c9a0a18d23
║  8c802beafaa1b5b3cbaf4c056c8cece7073f3ad5483f71245a97de3f74b57ff37e0099a8d6d6a106a937a3e65e14dede1abd469cff254e82e80d1c9e77056e87
║  1722cde4fdc032a767f8e21b7387fd8ee195068aed5d6aac464adcfbd22c277ff206d171e3b11c114d338c86d6dc18637c0bde554972765eb46207c40b9f22b8
║  12f5d93e1d8fab0cad362d33a4d59efe6d9d07c30878a14f8497726ba26c00015572ceec6d3199ff92220e15b7c600c80767d74c5f873ad2d83b5a5151a8c780
║  ef2e51ee848592d87515c909f63b926923b03ae85067f4bf84c758f31016a0a84007cef89a344f1df6094ce4272c8886119e80e76455994931913ff1cc03ffac
║  cf5aa53838b7a35d41448b3c48c092065b7761fda7689680331db1b902b7b97b63ffa6f255f18c00fb1ffe463a28ecd61b486dc7158a4d9396898bc98be2c7ea
║  111b75f0d2046d2e1254fb123119e08fac288a55084b2e1b3b7b0e6a2de22d1e9229bf73417e9b8ee74a4f87cdf9249675fe9b98b9d81cd0d43bdced19c53e6a
║  1d07cff23d93c819c26925dd78754b7283fc9d2e2590aa2db06ea00bae712410caee4a89cdbc94bfafdc79fd364d2933abd388aec55310355c98246ad1589151
║  bf40cc2dd1382f8be809d409a723f7d88667a7a3b12e026de36670766b806868cd5d239fe8866104fc2cd935bec01f2aa01470a199bccfbb252c4a4cd4e9fe9c
║  e5f78eabd2d43d231914f308cf4736a993f0ad1bb36db67f3a6df83cc9c56d91a92e77528919ac4bd080b78743f50b9062a2c9da606698c9f57a3a9b7ba5b320
║  586bd9757e86045c760a1fef038200878519dfba281bc157338b1c3507dde638fb9d7abce0577cc278d8ec63161d273cdfd2c004c7bcf68a5d21377f391d56bc
║  7a26395be111bbf77cf1a8ad9786e2cbd434a159d1108820b1ef3fb45ad0d6e9e202f0f9bdbed6032f517958a60788fcf4e1c5dbd1970c406a64f5b1dbeab0a9
║  3d688946f82a8983f932fd1205d8fc6a1277796d6d6e128f413d1a7f1bbb645be4fd96ed24f71b2109da994f7e4428ffaccd33fc62b8edc95b67a711af9d7225
║  4a5d5e6398d9e7fc0248657aafba3784898dc1ed1720232c74a9d8dbed0e24cce9f05254869facb5d7f21636397c8d93d0ef4c8bea0000000000000000000000
║  0000000000000000000000080e141d222a3235
╚═══ 1 ═══╝
*)
