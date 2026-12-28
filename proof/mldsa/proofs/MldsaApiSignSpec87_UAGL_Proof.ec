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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  44dd4542f8e2d39d3b8efcca7d5a5680f578b9f850e78067808f7f1ad9b9d0bdd6b412c149b788b21d2f47f95b2ceda39bcbfbe572c94f3df18d9886fbae2704
║
║  eb263f1765a8ce8a4c6100facf05ac32aad4e0a07a241f7d794d460a56a92b8110956abdb8ae09ba935e9b806dd4fa7049e96c0158623ee31ab7abdaab627b54
║  2cdefcf9556ce52ab6679fc1f8e4fcd0e853e048f7ae51b2fd9daafd89fe07eb611087c19b76d19cee8d15c9afb327faccdbec3db992fe1e638c5572f8980168
║  501942fde8441ba34927e26d856a466e5bb2deb310d6a69f80cf84089ed62f6c9da72c4ad633f3a7bf997109d2654e6af762ab08c6c0b0b4583f0d776434dc0b
║  924b558b1b57823af51287672add95c1b82123e06a26f6ea1b3bcb088b7e0b204e96077306145b2ee5133e35c213c13bb9d88fbe994725379bfb976ac96aac51
║  5533dc8857b241caaf7a3b65362662becda11aa2e6d259bfa78ce28ec9346b0f3c4cc6e43758c5b2f9067c6efce3c9e7c78a6226724f13c24401eaee61d99978
║  978dc53c2d258c33daa8aa91c757e7fd94e4402883184087d86315f9505b329f1fd69255102d0045cf77dcf4a55738722d32c18ff3e150785c8461a9dda96de1
║  bf5cfbec4ee9a8af370836e3a19ccc4013b9f279031ce0a44e127f4b90c8f68a1af4c4ee2f5be507c1f960c168ea614627b75257239f94576bce9073bf05036c
║  371e226f24fd4a425906042537484de2729570dbda518ba56aecdab72663208ee7e4707feb4aedfa23907fa98a4932c13ac8702b1ac0e1ae7528469d94daa5bb
║  54b83505ceeef84fbf83e76a1a53532d8edbefb1f3f73a1b1a33f7b8bda5f44e5e62e3668ba0dbf338e35381f142e491beda7987103aba11a956e32156d591a4
║  2bfd5815e644dce8db5cccc09478b933c9dedd5a75db5e231a2f92bbb5405754204b11d42069ccec8ce843372bfa1bf66e5263a77d83c909528bdf08adab676c
║  ff4d01cdf08dd9baf76d447671eb37737132ddc9413af07f847404d2dae1efeea58fe8e93809f307c3b78d81fbfd09fa6d198a5394b9648393ac9553d551ca1e
║  1f323bd5445114263ceaeeead1c2fe2fda668f8f44d9fe7e08ac366de3bc3f40dd4e543fe2dcfe77d2a971c5ce197d108eb00b880d3907cb3ef013cf91aed96e
║  94e5dacd833a08e355d35ec0710b02ea0124b28b1f049d1ff91bbf18553896b23153a0dc0c13060649b21d5e199e86ed47d336f10fa93ab9c153f9e013f129da
║  096e70707ae5ea9e3a1238c9c1112b08faf396e34665d21a3cc4da114bce9dcbe59492de9479abf5dfc0fb4ae43ac91699c4cc5d50748a224aaf62af8634a93f
║  2dbb6444ff49a4650276c0796edab82a154ab6aee6de86abcbf7f91f2e52045f4cd33de09d5354325ca86f05e31df956a2519f267d8085f9494aef79887dc73d
║  72125638500b2a0dcab9e277a97e448ba42fc1633f73104c1dc0e7c31e4d2ca6e92e86f5ce7efebecc254d2e18ae88a9c61ef2a7e7da15402df1abf6a25e3cc0
║  3a972ac0fc353cd023206b1b4281ac0d5ef11123ca116fa14e33539bab9ac31c791c25b560a0c1bb9b90ec455ed553f5d4e52ff7d1e7c6fcb139cc982310c818
║  b64e5beab29cd2f1d77974dbdb9835c84d9ab3c1a7ec970de45caa8dc38da00641806648b81e008861daff6d35f3e6a166c2ebda130726319114f0640fc4ab8c
║  e15b393a9f1a437429ac7434837c5d1cab7d0c881fd68abb2bd6fa6cc20d8053433927047ecfb91eb6d19648b1cadb3e0107aa7b6d20bf5898b3b9f89a8a09d4
║  2b6512f5731204eb330b541b4d8cf29d8de1fdd060dc1daaff116a476d5f545af8bbbd8be9644ee3e3697fdaac1544e98262c3b5977572e7a18fb887e39dd865
║  6e7be4aea4fdb8ef6ad3026b31f96b76dc34258d9314da1a01b42938647c85398595a595fdc4b37da1b89468d1fad161543788c6000e4f91cabcfd9782ccd923
║  3f0a3d0a6c6634a015b1b6b2177e43786323c14958b08bd2ed7ebe5fa3f1bcc6ad56d567695a116aa78ce713ebaa45ff8eaed7e6136fef6c10d244dd1297b874
║  085ceeb90e49e4d0d1ec1b65d6aab763c2cb862b317f8a5625b4a1a489c1bb35759ff45326e96f7c66378d023ae2125094a69f0ebb6358f95decc66bb8308378
║  6a7fdd587f6521a143b4388642cc1709f70530e37db71b89020f3e98c26c5fe1fd346d0f3e13283d0fecfb1dc6982878ffa05b82a062c4bdc19bb9760aa28f02
║  2dc59c5448f2e11dde6dce21e17eeb743a6e4cd61fd2642c6efa910b41f313eca2939d23ac7406e4704b7bd953a9dd8d1cfbd25385824907cc02d26e003c92df
║  a229ec125064de384a51759e9b826382142a21fb587d23ec057c9c680152eeb0978dea57a20145ac13db3604b1a165569a7e32c76456c9608088b0c432b2ff5a
║  6677bcf58e78c105585341d59c66bf2688286203303a1086ed229ad07b89ff72d07b43a9940ee63f8b600baccef14ace2522385c9e6ddf906757f49f89d8cc65
║  949a6c8c98630275de07e77f90904cfef05a7dac873786f9f8c127b2bdc36d2cd33b1192b9a015d54aafd3ecdb7e432892a5752656fcd937cf58755cdb485db6
║  49614c86e0f280efbf844a5e5f00e4a8d9e5dd314cbb8e0f7c9707d01b1792a6df5c85ab01c8c1886bf43cfbe86c722c743f1dec0cbc6c57a1fe875715a55708
║  7a311edc3c342fb47ebeb0a49a496a3121275866fa3139326fdcf36a59d5187a7d7d8fbc13598d8594d8cb945bff69a49e04c0ff4571ba6f3dc35ba2c7bac61b
║  b504f9dcd1b800528a8f1293fa14efd2789378de4c41c9132343ca630c0138e57a4bb4260dc7ea6506dd93f2eabe0255a8e7c84cac995e75e9c85e2f5322d657
║  c912dccf882a8aa70c0aeaf601e1b29c133219a2a172917b4a25b416b00a60c945c041dbbecc5d67fee5752f8a7482f149bbba82783d353c41823909096c7a78
║  43b8533bbc679618c1d4f8cd4f1c65be1d87ced6b22ae3e834745a77acff03cfdc5d2f17005ef9cf948f895f01d07d5c0a491f97c6e5af37b4b579719ebd2557
║  7916e0b3cd213ea8af67775a98daa61de0581d171a5d4042fcfb7ef85540014c93ab8494011d537081dfdd9edf40d3c555ce683316e0d202253408a145315f75
║  41f5d5327c832599a51c0402bf9d0ded968d39ecdd1648fff166a6b0b1f9ade27cd616a8643f65a912d19b3722ea1624bab550049646591597e8a74b52aabe85
║  2f85d07c0323b1cb9b6491a880b6e4b1277c83b037ef16f69ef3362a2636f7dc9868a87314d885ecf259e0d523cca4afddd3d5145ad60688492bb5a6534616a5
║  08fa1aaa5d3d1dc6e5ca592bbba8eaa64836fafb621eb0a49925e05f63ebf300d276d67bc549c65f79bdf06f00d0d6e83ae85e99a125776babfaa26fc348e09b
║  8d8b11c28cd7500909d129b3a004f401791d42102bd0f43d89f29cfda71af3944b8dfaa8afbe8267656fa628365df40de1a182f6d10b03bab2a658c01e7b5c15
║  fe49d945ce443cf70680e6afb024efe7375cc5fd4348b5d139034ba8c881a98c3f70af4aee63c49decbb3c42cc636fe8bf94d5b5aaeb95a4e376a485c7593326
║  a35b990a0d53866f1edbf5639b3d995cd8b1eb6683ce882a19687f2cee0ada590726b8768f9cfd98353baccf31d0e3ae6b24218f613902bc1ea13554bbed5ca5
║  e4ced067731040eb47aa9e7e4ebfb4c6ac9ac619c183f33f7fd1a55ef66cde17ee664c1103f42d4aef67be201e919560eb8335a508bba9fbfd6d65a805f77374
║  667dfa50c3687107aacc4731efd212565679fd2779823604cb40eae29ccd17c84b482780316d7fc248a0e447b67123973eff492bcc439316bbb2465ae81349f7
║  ec09559d60ceec38cf45ced8ed181bffbcf64a1118772b484e36289803e38e4ca4bef429b4f1627162fa4db472f3e27f66e14f2364b729f677148adf3be9d261
║  983c62f4b1c54d377fb8bb5d87befe4be31209707fa7d99880ebf04b23297e6596d58f1002789561ddcf7200ee8231fa3585aafb2d5c0edbdad490bcaa501d5f
║  874e9e4e0849debaa00b53235bf22c130e348f1c9a044737f2fd132be74e4291c15d1acb27c2d64a94ae695c36c12111c701bb5928154e6447810582be1b434a
║  118a5ab19e47653502048c4ce59a7725ff996bb26a49e5a54ab70ccd52fbde9d54e382e02c6f44363df951d71a9c053669440ac4dbb480f1c7602e0ed168bda1
║  21bf5ce31204c81f0be1b3c42782c82f47af85f4187ea35050d1e62f5fc5839f393f9a3994e53aeb2791d16a216ec24d4fd47f65a75962220ed0e343a51a0e2f
║  3cd013b2c7aea61f227dd90ca907a6bd05cffe388cd99a4242f6600ae10ebc0b66a642bfc7e53ce5d9414e2ee6114f5223d536d2bf11f56a1f17f444a877ad78
║  ba0e96d6d3053aa57b4b24a6a5c9e20f00a54134d42ae1dd2ff3b29e36618edeedd559d8a7292e07dec2850c104477111e06688e2a664bdbecedd35743a87ec6
║  b16c248155a870a1ba33c6db9166a789f1955bcaf4dcc5ccdb03b0c7eeef9427b7951ae00b56738f25b745b3f89956068b864f81ae3078fe0d68619eee12e4a1
║  665b8681d85b3588f0a4254cec54bc7a4d219264e322b03f5c2d2a0b54c0819122b2b232f965b357e433242e4d9d8c5aa73cbc531e9634d227294eb49813e95e
║  0ff37f04abf8cc4951d247e08bb276c5abae0f3edd9adb2e2e814932df35b70fbd5535b364fc9daf4660190d16a6ff901bdd5f62884805e6fc24561118176d53
║  5e448d280552984966515c64eb858ecd2ebf919518033499873fd5cdc8f4c21a6bf9f6e07fb14f1e7dd1a69522f8d6c3bfb68b79facb829c50d474cd6ef7e780
║  eca86629eb63ef71ac9521dfe4fe79a593e4d66a6f08877e06540bf79a09664a4fcec53bae8c162329fa581f88c33e4e84a41d7892c54ca4d9228cdcbec34ad0
║  3b6f1db5d25c2fa05c25e7d92fcf6e1fb4682018373dd3bde9d81c023721784456abfded88aa3ec17d4a95a158db6eceec2aba8369c1b63a2674c60c913f7172
║  27e4259de493539fc67c0e552902830eb51744af71d57fd93fc4bfae37875a7ca2fedc887d4502d9936a30b9a1c21e60a6900e531ae59012fb85053a4dfbcf70
║  bd6f2c3b2424aaa6c25a1980a5b3a1e3e59804da289bd2edb2d6f9bbbb73c3f2dbed38e85a5041d7c5c90ef0d4ed8599fce3376b380b02290cd70d2118963748
║  7b0ffb0a22490a667bf92b42bc99ed6a398f1c69ac2406ab32b7cd9719319a80d25d9c0f01731e66dd4cd6b717f70594a3978fb7a129a4b0e748cd850ca2d7ba
║  78089a78a2fe9220fbc8982de39c3a38ff3224ee434f3238142d59aa1a1881fb06628c8799901463a63cc46dc5e655f732ba35dd55587339770a5923a5e31e9c
║  c68d10ba9453e54b58731ec8c28fd9cd0c320db56a1dc4b99caa80a2862b27dacb545675a0c7c67011139de699b642ede6deee764544e114e2fe0368bb95034f
║  eb1ca11fa0dc4f3b738d8463915d2976d6ac835630f6f43f05bb68a55545caa9ba2d6ceeaa9e4a15a6aee4afcea68f55413af7959932b2a8cccefd4de9f0e200
║  b8e22a82f64cef4d2032502913983d72979a733a86e9ceecb7c41641cccb4a336002a28ceb284cf3e56701e83ee63e5fd8576889263a628d05bf23c6c4ac3233
║  380ad000ee81542987558df8fcb2a747acdfad6da02b755a5b2ebe8320899715fa69027d2dd6bcdd6ecdeed70ce0f0e92c3d9d732534cf470b81f0154024eadc
║  69ba074cf52f00152596345be0f77aa6b7f663ab28bd8636dbf2d7f1a0c0f479b831ca943a6c621b2ab556317b77ee255d8b2e48d33a75fa0c7ba9e43b807978
║  42e37722c19a8f7e13c608df40861073dbc808ce36bc367a7d680d29a864da611c2689689ded5953a517c2bd3e9e0786edfbddb4db893ce4d50e4b36c099e72f
║  f474f0ebb7b51504e1b08040c29b1ed81acfa06a186fc6defdb1d3f3a87ed040dd8e0a0547a8ff6e90dcdf31a174c172f43af26410b64d5262f6efea93296237
║  36e69ab2c41769c178feb36ec5871dac8d55117faa0eac529b4fbda09ef3ace180a891e140f52c2141c9a7b8068647d0a8fbf9da75bddd6474b60a3b92cc2f70
║  b33954dc94b2ec9ebb957150c8c15b158d4a1f79627a40aa2ae6fcf20572b655d5006eeb4a034617c9ac215eb3ee43a594860b86a56a9f17afc3063d19c222de
║  b8372edc597d2ed775dc9ffef6631f91e76525dc7b188e5b00329b930b6fe72d2cc5b41cb2359098d0bd1d17fa5dfef69be9948171bd12144014469d3857f3cf
║  731c71411556948421786992c7b96ae27099350f082b0ee8b6bc160934fe220259e105c622e7d3795aa5a0ffafde2853193ab45606cf2b8e00311de159005d3e
║  535381a74f328559990198d74f2b480606bc03a8820b5cbbe5e0d15548ab672ae37eda4feada314b530208848348c7296f51aa1a16a44844e80f107c5ccd02e6
║  0c182736415d7eda0147545862697b85c5e9213c5563e8408797bbf81028637d8e9ff60a319caae7ff484cabda00000000000000000000000000000000000000
║  0000000000000000000000030812171c23292d
╚═══ 1 ═══╝
*)
