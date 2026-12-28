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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  53eb34dd45ffb653276046d4cd15dce7b7b3909d8d728c24737d0ae597b8673fcf6aa1c3abcfe679b61200ce1644db44677cb591d79cea6bbe243d6675a19107
║
║  1b03188032937c496d0918b684b2f0722eed462236272dcb95cb7c4c1b6a63d98983fbed9616f9e8134414a878cd2a49e120d54a1937e597ccd6bb101fc5adcb
║  08bcaccb3e33338bb4c4cdbe35a30bba90784b8af286fbb77ea59eff4dbd4d4d419a183ff58088e7d0b33d4d7b3b9738be2a4af0d7b79636b39aa69501e2576d
║  716c111ed6fb9636367f833be008b9ab2ccf75a19ac4723ba151c56e44342c5a8acdfcbade18f417bdf8b35f3ba4eedb98746ffd5f5896121fcf24b246a80355
║  f28ce16b2362375ab13af53e4b070d1153b079453a5d020f24fb81e951692507df9382fbab50de44064d276cd1d9bb8d78ddc7730e563e0aefc4ea43049cca56
║  e3761bd9296b34348bf54d9a6a1b89880612c73ce0d084a986f9ff19016b4db60ca799f77ce34525ccd2cc3dd4cb0a744857d536e7da30d6ef5d0f4ec061e15e
║  afe9b37c4329a010c1e7c3035d7d40668ca87a3c3412cba5f429a8129732bced7ccc3f38f23f34d40de9b9f3a58cd2c3dda7ad159543fe4f596fa656c90af1ac
║  31d7c222c655409d82050aea94ebf01b93b2cd812c5ed2a47567e44ed5d5056b281c7c7d57bcdd259bf2a8fadda3b2bbb54904f013b95ace85f06212ca74fd8a
║  7e530a108245f17a9f017f8497522370efb96c38c0bb2347bd806491d03bc120196314b34bea4d9593766fa61c07bcbebbec9d4f4b0995ea1a9ab14eed599ad2
║  9d94400a0760f6b8c9358d0ac85954d1ab640545a705d6b340330c79cdc63922d7ef9bffee09ff1d3b54d9f5646a0db939e7a5e0bdde3034b1e8ceebcaab2d6a
║  52c5403da3c2ac6ffaf34d56956266d65edf85267041a549d142536bf68baa53fb2665fa32180f1df096ea3abbb6f57ccffef6230a81dfebff6093faa6abb01c
║  732e3ff00e69afbde089450ffcdd2b618fb221711e45fe62c7ae4cd01d696effa75914bea4f69f548a4a89a50d5fb29bd9be0e410580b9551b2316fa0a968f1f
║  0709b1f6a5239b71094f7d6e0b23b12cc98632ff185c61a45f8d303905f9dc4a428b5448356e51df3645b80724dcf7dd22f33e47fcdd78c880aa09f4912bb307
║  a020cf881af85cfd342fc5d8e350e1875c424276d72e414923117ad63d8805fdebde89bdba786300f4d3feb18565abfe3423be1b728ea1dbb14ed260426361de
║  ff2dff95b1b156ca8072bd0599735506be430141ed1205161259887292e1956d607754566185bab19b050cacb0619742596323c1cbcbe7bab8bdabad3b010e50
║  9ba6d8a5acbd0818b4f9f94c8798957993a9205e917ab717742ec4fb3f9b5b3b8ba9c14c1ac000ff39a07e851b981ec6711b2d6f8bdca780927f7f6a04e23e93
║  0eaa147e4bf2c6bcccc1bcad8ed0a6a85eb3abe8a49518d1d69c69085c2a5fa6c61f7fa78cf0b720b7cd4f063db445a74f19e64333200a06f3102a1d3c3795be
║  ac221c785d8aafa5b9191100a515ac7718a82d8b10a1950a3784a5c650c0ac3b2e8fc8828cdc60cd2d1383777f90198d372feeccbabeca75f3a55f64390be151
║  a351f29b3031ceb7ec9d5f38c4eb7fe5f32a0066e0b4fcc10c235753103d35719ff9757e63c735fff4e80e25656f50b2f00d088b7d477a945734bfafa9e91b3c
║  8c83a4b5540059377afeff78b1b0a533d87dc7939f336ceec6861f83ab1c82a13fa2e27ab52c7ead408fbe5d19edd7ababb5daf44137289555cd8014e4b79466
║  0fb2152fc2dbc0c04950f27e3480a63f3ff694d2f190d3159fec0843a00ada9f5bb1533fdbc56ab1745ce2f167ae048e4ef3009512524e1896d5b3830a0d55d1
║  84ac83a4830c2ec201bd0e739b0d2c68b37c6dfebba44f775ffd9603ec04460a6be3cf0bd8fac6a334dd7f2bc08b16a0d03cd6a823094feaecde386213c012ba
║  e8ea6a13b3583fb5a0011464c67eecda6fff17495ac191e4d1a1a5fea5e48b65a0634f34c69bf60ed6dfc4a63f0676ca7a9b71e22ffd32a707bfdc5d687348b0
║  305fd1105e7c9e9bdbc9c4ec0301301d8492d3a34aab1758066199c74bc62efd1b465c990512d23589b6597b286b133b1dd0717a5bd9fb1cb631570e823af429
║  7579dae97e40d117efcbd369323c56d2b53cd32ec1bc1c982c8487863b68aaccd4b0af519ed4e9ffc2adaa87572bd8ccc9de955922125f9b5a21190937578285
║  18f8f749ccee6b0d320448d61f9ab3ad2d505d1302ede899ae557da87ef154aa50df5d341bc0702ec424d48a88d1fecf7621efca1148aa6bbd2ea65a9f5b6b21
║  dd34cd3d9716b651876e75a36e1429f49955102f2c4cee036325054ac04ff1644670ce2ecca7e7e020826ff5d4a3e46405f2e0fef4dfda3c81d90d481c72b32e
║  c65e11be32c67377d297d4f2936a51fa2c82739c2c814423b5fe325cfb46ddb1642a05558eddeca5b4b1facbeea27bcdcd0566f65325842e40e8d7db66f3ee4a
║  1bae80a9f6133acea9b33225054cf0d438d922933431382462df28fcf4869e2c03d9cb660acb1e62feb78a6a2b8bdc89e51b3e557a2946c0bb7bb92676c1cdba
║  5a0f65c04e69b4bfe5a968b2766e997fc06f49904dc4024a11c27c9c7e15aecc9f932a56ef8132539fea6e2cc6dd0e4ad9df6c1721e7d8e38d8ee13b63723736
║  2b711a01164c16cd61ad34b8e1f1dfa49a6ebfe3a6707025098f50cd1df2d1d95ac3e432f987fb9bd70c93f0bf019bfde6bc650eb5303bd486960bb58ebc9f34
║  f3e5cda09304df999e61354832b55f2184fe4523eb1a35d09f188b93ad67966ee1fc7af8e69fbb274b9d66c3b9171fe0866cdaccdf93ba7f3e67dfb9a844d0fa
║  befa0067713c8cacff82f93d204edcb8d14db3db067d2ddf84482158b4b65978e5c9dc0eca7d28badfbac723ade61bfc9f7c63fc4478a925d774e261aab01f33
║  9f48687def4bd378612b695cec9e466b0a0f9bfda127c884dff1b019eb2f8d47d7de94cac63af7c90bd6f4abe3ded1c662153f0c049442b910615c84ead995fb
║  883e7b978167be0316e914fa7194dcf122a0cd6c6a3afd312a3ad9c2c5ae9069ef0d1db9d73faf27563d1ebc0233e9846c4971b2c2385894497a6dcf9c0e88d0
║  34d8c782fb4eb7daedf3139e7a5a23a803793ebb8f67661829b49150370e3a916e52e7324e1b8f38b5ea327d9cd92f665bb129c65476ce79a442fb3b29d6cb1c
║  d7a6ac6e26f75843ea5aee185ff8d9dcc7c3aa875ef887aaec630b7f603a45a69e15765a85be816b81eb0fa9ec830691da8348cf9e08b274afd260db196c078e
║  d76a79a4e2fa54fa89591d620fb4db9cfa3251706ee247bafc7d56a6599179fb6695fca5dfdc92d5db8241e6f6461032144898e028c186916adce729111353a3
║  edbcc695929aa75504e850213a2713fd4973e00814e47a704e7ed6cf33f6a944e3b691cc09c57ad653254aec86b3cafd6dce579542cceb625cdabb2fb3a75285
║  079c7d3714726ceadcc5816b9bcb5f5332e974ba3c7ad0d630af2db8076f9c52f3fa7f0b8e03250845271b4cd5027210f68936aef35f6f6378f2cf6f9cfbe1c4
║  eb85a8c6fe80ed2406d482e8aa17c4fb755ca0dd1c9b7472410ececf6c2ed610a0ad7e95ea4ca245c1c525591dc26c513e99a79b4c489d1f7442e9a73e0b5a79
║  04a68a267f43e39c100ac4b5691c6ff0a4b27f997052d97bdb407fb0004d7b201f4739100fcaec2d68b5591ad5752dcae4e7dd7cde9365dad149d0ffb872f0b5
║  5f5df64b9bf2dd24a8ceda3690985d2fcbbf2a487cfeac8517e3ce5c8b57da56fa4c03c6d02db563f6400412f80e192ecd0ceb86204c0cf6b2678eae5c513731
║  c5ef04b689a53a0dab390932d61671b08cba588fa1b8dd21483921719d3639156df1eb1bac809366f88ac462de7a939c5fdc4d4a22a07dbbb97c85ec4f173bdb
║  8e5e96a58d97d2193edfa61c28d516b668e5eec0442174024f598bce9aaa87b7c4ca6cc3d38d43c300c433833ae797fb82f1a1c5d74a4b48f6b50c6b214ddd43
║  a15945a78d6f73216cd23b36f83288cbe186ecda3a75f695f71af255c43ba60675c666d2744570db7651d5d1bda554c62b208e83d53e118f6d83dfbe2c581ebf
║  ccd40fbb02d931d5d43c8ace693fad533822ed0b0d99f399573f6bb0e4c3f778c114049d70531700d74d17d9c38d78fcf7d1a5edd5842bfabbc4f846e57c869e
║  f2604b144c44adac6ed16864261274568951fec84ba7be20dea7642701b7b8b08e806642a1911f09b45cec5e29804402e380e2bb84a81b83aee7f7683c2d0688
║  d19ba47862aee0e587be39376b78ffee8f7c55f3ad0417007aef72820d2ed8b4992965a70b0e4e158489b51383b403d424f6243409169748b9c271c2e852f014
║  22b8bb3254fad55ff349bf870d4563de308d7d3646b40a142f8fafb610b071fcc9334170c56961f970e4dc0c814db6a6901e384ec9e200b5433744defeca4277
║  a1d0b553ee4c805e121a364c50e42305641d0c53f7eeefabbb9ab119d674425ec58acdcea84c6943ecd717918486feb2cc58a724d3761e710c98d05ab3626102
║  069ae4bdb6c89255128da9d2aab00ee9128a7550823ad5c05414a600bcb20eac1eca09c94c98bccab83ae8e5fb7c8c5f4d55a9671db9f50afc87c1c72a8d5c28
║  4f7836f914ed6a40cbc7a622f39c73dfff87414fb11ac051b60f041974f3d0b0c5b3105c856135e396af4a2ca71cb472c2ea502b62fb2bebc481173da94814c9
║  54c1d7279494e613e47973852e41cbcfda6933485d128211d2054b9deaa20b90dad8eb4a59a892821d094650ba9ef52bdd0d7d58eeab29e28b8642f2abc57e4d
║  43248363e46e6a37959d3af58fce4ac8444c5a798b386f20eca398e837db62cb4850e7624772d86fd4f69f3cc682c3986f60c30713d5701fcf44db16ad27a2ae
║  cd8516f0f2077797e8cdf07ea217d9c0825900e6bb54dfc5b9a465c1943f093c72c01b64e57fe71220bfaecaab4f664c9c65236b0d78fdcfd8b1259721d38020
║  62005ac3138e3a9bd804ff6064be32afdd24ac1ab0e09a3c612b53897b8254014807c73cd664fff288d999af2dd9bbebefb0249ba75c58b54c4edcd313bb1ac2
║  89e14448855c672df19f22131de408bb0a6aef5b3859ff151e997a4d71311be4a64f19706a00d371d783fdeb92edf1043ab524d4d665a55d9b7c46e5fa63f7d0
║  98ca760c8124617631237efa629f5ff15e93c2b841aa4d388b85df29cbaf7b14e31799dc8ae17fca0f240e9c0d904c6361ce73882979c6cb3043031fca1e8b1e
║  64f0e93b15b60a7b53bc7fc37eaeea088deb18d180e06c6ce4a26e97c3016bfa3559b3ff012580338c767cecff3196c6045f5dfccffa9c1b138baf0a20e4e917
║  b821b8dc7d9d0fe0f12c74764af40fdac41bf357c7f00ac2275444da50738f16cd97be5c8f74dd57cfe32ca85178ea44292592ba2a0eb77e5f3c10bad31684ba
║  29dea9a92bab62dd27d22c74da399f9f4c4d61b0409ce388b709340015581372e8cea62618470f641767e8a9f243e9b688f382169dc0b4ea22007a58907ea922
║  22dd76935e543e14dd69516333c3874e2053978962396fca23592b67378fd6b4809caa1a2a37ba7f5ca3a2ceca0891023bace8f2a5c65606b400d37f8c3b3198
║  181a543f52d4deaf81cc421463a7ff14a6b4c791704d0a2b32087bcd13c6bd3a93ae4f1ddc6a42ca01f7ac634e3c24eec7ae3f16440033de25f03d235857839f
║  e4b61823a3bc0539fef3f847ea9c75f4693c9f03f74881a2f8a30c45b03488baad9195e3266911d92aca226bcceb4c35f2697bae03b6563592a1483a67198a34
║  b0ad1285faa9e103814a99cbd4728fe8c36f8b488cac37bbb6b555ced11e7c7df46a07e89d6f8d5ca147292a197f715a04e68dafe729de5817843d4c3b93ab3d
║  9c70f5fe742fae39fe4a645f4d39a10703ddb3858e2793f8d04020d5154e160b0fe9efe2c2bb092b33d5db9ac776d8b8e3c4dc5945976060634a6e8a8b92b710
║  b17064a9c7e63acf08432612fda74bd380150f448980072c3258016036097ab5a2623de54b2eb4d8290894bb397aad07d81fe5a2e6da3557ad77f5f867041bf7
║  0fbb8e5e93cd6a1727933ef3aa10d1c6aa1f6297c51d0534918ca26b67b0a66df4385bb041e62e1ae9fe7ae32ce1f8260b34c4c246d81c547e325b3b8f8402f2
║  5a623789aaa130df9820eba706989eddfea4c56e07bd0a7d84ef16c8a8c4e84fb84c8ee095f877ca49e498e72a8bd40377d47b36260a0b6a443a0d22d4bfb9d8
║  3ca181b78f67ca8d8ed327d4580abba6607f1bbdd34db70cd7256b0f310be42ef7f26de74b9a8d4333eeb1430c6f0a62595129fe33b907b53efa704085bb1b63
║  e34adeee743bf20251e54831e9a822fc6766f3db41c6b5dd5404818189161ac2cb60914dba1168440fe74c8820c9317a1e65f6f127c45ccb7d69b6d5cafa181f
║  12999fd4d6e4e8162e3f4d76929e585c7bacd10103a1c0f11e3ea7c3ccfbfd1923494e76c0003453bef5ff1a1e44576400000000000000000000000000000000
║  0000000000000000000000070e13181f252b30
╚═══ 1 ═══╝
*)
