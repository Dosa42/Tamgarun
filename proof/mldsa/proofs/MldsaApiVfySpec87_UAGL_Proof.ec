(*
UAGL ─ MldsaApiVfySpec87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported verification functions against FIPS 204, Algorithms 3, 5 and 8 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import MldsaKeygenSpec_UAGL_Proof MldsaVfySpec_UAGL_Proof MldsaVfyMem_UAGL_Proof MldsaVfy87_UAGL_Proof MldsaVfyAcc_UAGL_Proof Mldsa87Vf_UAGL.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External
  MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof MldsaApiSign87_UAGL_Proof MldsaApiSignSpec87_UAGL_Proof MldsaApiVfyMem87_UAGL_Proof MldsaApiVfy87_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* lengths out of range: the result is -1 and the memory is unchanged, for all pointers *)

phoare mldsa87_verify_internal_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_verify_internal :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (4294967296 <= to_uint v_mplen \/ v_siglen <> W64.of_int 4627)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
case (4294967296 <= to_uint v_mplen).
+ rcondt 4; first by auto => &hr /=; rewrite len32.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len32.
rcondt 4; first by auto => &hr; rewrite /u_eq /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

phoare mldsa87_verify_ctx_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_verify_ctx :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (256 <= to_uint v_ctxlen \/ 4294967296 <= to_uint v_mlen \/ v_siglen <> W64.of_int 4627)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
case (256 <= to_uint v_ctxlen).
+ rcondt 4; first by auto => &hr /=; rewrite len8.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len8.
case (4294967296 <= to_uint v_mlen).
+ rcondt 4; first by auto => &hr /=; rewrite len32.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len32.
rcondt 4; first by auto => &hr; rewrite /u_eq /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

phoare mldsa87_hash_verify_sha512_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_hash_verify_sha512 :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (256 <= to_uint v_ctxlen \/ 4294967296 <= to_uint v_mlen \/ v_siglen <> W64.of_int 4627)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
case (256 <= to_uint v_ctxlen).
+ rcondt 4; first by auto => &hr /=; rewrite len8.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len8.
case (4294967296 <= to_uint v_mlen).
+ rcondt 4; first by auto => &hr /=; rewrite len32.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len32.
rcondt 4; first by auto => &hr; rewrite /u_eq /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

phoare mldsa87_prehash_verify_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_prehash_verify :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ (256 <= to_uint v_ctxlen \/ 4294967296 <= to_uint v_oidphlen \/ v_siglen <> W64.of_int 4627)
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc.
case (256 <= to_uint v_ctxlen).
+ rcondt 4; first by auto => &hr /=; rewrite len8.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len8.
case (4294967296 <= to_uint v_oidphlen).
+ rcondt 4; first by auto => &hr /=; rewrite len32.
  by auto => &hr [#] -> -> hs *; rewrite sp_ret.
rcondf 4; first by auto => &hr /=; rewrite len32.
rcondt 4; first by auto => &hr; rewrite /u_eq /#.
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

phoare crypto_verify_err (_sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_crypto_verify :
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ to_uint v_siglen %% 4294967296 <> 4627
    ==> res = W64.of_int (-1) /\ Glob.mem = m0 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondt 8.
+ auto => &hr [#] _ _ _ h; rewrite and32 /u_eq; apply/negP => he.
  by have := congr1 W64.to_uint _ _ he; rewrite !W64.of_uintK /=; smt().
by auto => &hr [#] -> -> hs *; rewrite sp_ret.
qed.

(* mldsa87_verify_mu copies mu before the length is tested                   *)
phoare mldsa87_verify_mu_err (_u _sp : W64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_verify_mu :
    v_mu = _u /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\ v_siglen <> W64.of_int 4627
    ==> res = W64.of_int (-1) /\ Glob.mem = u_memcpy m0 (to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0))) (to_uint _u) 64 /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; exists* v_siglen; elim* => n.
call (mldsa87_verify_core_len n (u_sub _sp (W64.of_int 64)) (u_memcpy m0 (to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0))) (to_uint _u) 64)).
auto => &hr [#] -> -> -> -> hs hn; rewrite hs hn /=.
move=> rr mem safe sp' [#] -> -> _ ->; rewrite sp_ret /=.
by have := ldrsw_small (-1) _.
qed.

(* ------------------------------------------------------------------------- *)
(* the specification                                                          *)

abbrev vok (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (msg : W8.t list) =
  vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) msg) = 0.

phoare ext_verify (k : MLDSA87.BytesPK.t) (M c : W8.t list) (s : MLDSA87.BytesSig.t) :
  [ External87.verify : arg = (k, M, s, c) ==> res = if size c <= 255 then Some (vok k s (dsa_msg 0 c M)) else None ] = 1%r.
proof.
proc; sp 1; if => //; last by auto => &hr /> ->.
by wp; call (verify_87 k s (dsa_msg 0 c M)); auto => &hr /> hc; rewrite hc.
qed.

phoare ext_hash_verify (k : MLDSA87.BytesPK.t) (h c : W8.t list) (s : MLDSA87.BytesSig.t) :
  [ External87.hash_verify : arg = (k, h, s, c) ==> res = if size c <= 255 then vok k s (dsa_msg 1 c h) else false ] = 1%r.
proof.
proc; sp 1; if => //; last by auto => &hr /> ->.
by call (verify_87 k s (dsa_msg 1 c h)); auto => &hr /> hc; rewrite hc.
qed.

(* ------------------------------------------------------------------------- *)
(* the program returns 0 exactly when the specification accepts              *)

(* ML-DSA.Verify, Algorithm 3 *)
equiv mldsa87_verify_ctx_eq (_sig _m _c _pk _sp : W64.t) (n nc : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_verify_ctx ~ External87.verify :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_m{1} = _m /\ v_mlen{1} = W64.of_int n /\ v_ctx{1} = _c /\ v_ctxlen{1} = W64.of_int nc /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\ inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    arg{2} = (k, bytes m0 (to_uint _m) n, s, bytes m0 (to_uint _c) nc)
    ==>
    (res{1} = W64.zero) = (res{2} = Some true) /\ keepV m0 Glob.mem{1} (to_uint _sp) 1536 /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (ext_verify k (bytes m0 (to_uint _m) n) (bytes m0 (to_uint _c) nc) s); call{1} (mldsa87_verify_ctx_ph _sig _m _c _pk _sp n nc k s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
have hc : size (bytes m0 (to_uint _c) nc) <= 255 by move: H => [#] *; rewrite size_bytes 2:/#; smt(inp0 inpV1).
by move=> _ rs ->; rewrite vrc0_87 h1 hc /=; case: (vok k s _).
qed.

(* HashML-DSA.Verify, Algorithm 5, with SHA-512 *)
equiv mldsa87_hash_verify_sha512_eq (_sig _m _c _pk _sp : W64.t) (n nc : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_hash_verify_sha512 ~ External87.hash_verify :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_m{1} = _m /\ v_mlen{1} = W64.of_int n /\ v_ctx{1} = _c /\ v_ctxlen{1} = W64.of_int nc /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\ inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _pk) 2592 /\ disjN pK 648 (to_uint _sig) 4627 /\ disjN pK 648 bV_87 108800 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    arg{2} = (k, ph_sha512 (bytes m0 (to_uint _m) n), s, bytes m0 (to_uint _c) nc)
    ==>
    (res{1} = W64.zero) = res{2} /\ keepVH m0 Glob.mem{1} (to_uint _sp) 1536 /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (ext_hash_verify k (ph_sha512 (bytes m0 (to_uint _m) n)) (bytes m0 (to_uint _c) nc) s); call{1} (mldsa87_hash_verify_sha512_ph _sig _m _c _pk _sp n nc k s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
have hc : size (bytes m0 (to_uint _c) nc) <= 255 by move: H => [#] *; rewrite size_bytes 2:/#; smt(inp0 inpV1).
by move=> _ rs ->; rewrite vrc0_87 h1 hc.
qed.

(* HashML-DSA.Verify, Algorithm 5, with OID || PH_M given *)
equiv mldsa87_prehash_verify_eq (_sig _m _c _pk _sp : W64.t) (n nc : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_prehash_verify ~ External87.hash_verify :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_oidph{1} = _m /\ v_oidphlen{1} = W64.of_int n /\ v_ctx{1} = _c /\ v_ctxlen{1} = W64.of_int nc /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\ inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    arg{2} = (k, bytes m0 (to_uint _m) n, s, bytes m0 (to_uint _c) nc)
    ==>
    (res{1} = W64.zero) = res{2} /\ keepV m0 Glob.mem{1} (to_uint _sp) 1536 /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (ext_hash_verify k (bytes m0 (to_uint _m) n) (bytes m0 (to_uint _c) nc) s); call{1} (mldsa87_prehash_verify_ph _sig _m _c _pk _sp n nc k s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
have hc : size (bytes m0 (to_uint _c) nc) <= 255 by move: H => [#] *; rewrite size_bytes 2:/#; smt(inp0 inpV1).
by move=> _ rs ->; rewrite vrc0_87 h1 hc.
qed.

(* ML-DSA.Verify, Algorithm 3, with the empty context *)
equiv crypto_verify_eq (_sig _n _m _l _pk _sp : W64.t) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  UMldsa87Api.f_crypto_verify ~ External87.verify :
    v_sig{1} = _sig /\ v_siglen{1} = _n /\ to_uint _n %% 4294967296 = 4627 /\ v_m{1} = _m /\ v_mlen{1} = _l /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\ inpV (to_uint _m) (to_uint _l %% 4294967296) (to_uint _sp) 1536 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    arg{2} = (k, bytes m0 (to_uint _m) (to_uint _l %% 4294967296), s, [])
    ==>
    (res{1} = W64.zero) = (res{2} = Some true) /\ keepV m0 Glob.mem{1} (to_uint _sp) 1536 /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (ext_verify k (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)) [] s); call{1} (crypto_verify_ph _sig _n _m _l _pk _sp k s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
by move=> _ rs ->; rewrite vrc0_87 h1 /=; case: (vok k s _).
qed.

(* ML-DSA.Verify_internal, Algorithm 8 *)
equiv mldsa87_verify_internal_eq (_sig _m _pk _sp : W64.t) (n : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_verify_internal ~ Internal87.verify :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_mp{1} = _m /\ v_mplen{1} = W64.of_int n /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1520 /\ inpV (to_uint _m) n (to_uint _sp) 1520 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    arg{2} = (k, s, bytes m0 (to_uint _m) n)
    ==>
    (res{1} = W64.zero) = res{2} /\ keepV m0 Glob.mem{1} (to_uint _sp) 1520 /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (verify_87 k s (bytes m0 (to_uint _m) n)); call{1} (mldsa87_verify_internal_ph _sig _m _pk _sp n k s m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
by move=> _ rs ->; rewrite vrc0_87 h1.
qed.

(* ML-DSA.Verify_internal, Algorithm 8, for mu = H(H(pk, 64) || M', 64) given *)
equiv mldsa87_verify_mu_eq (_sig _u _pk _sp : W64.t) (msg : W8.t list) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  UMldsa87Api.f_mldsa87_verify_mu ~ Internal87.verify :
    v_sig{1} = _sig /\ v_siglen{1} = W64.of_int 4627 /\ v_mu{1} = _u /\ v_pk{1} = _pk /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1520 /\ inpV (to_uint _u) 64 (to_uint _sp) 1520 /\ bytes m0 (to_uint _u) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu (MLDSA87.H_tr k) msg) /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    arg{2} = (k, s, msg)
    ==>
    (res{1} = W64.zero) = res{2} /\ keepV m0 Glob.mem{1} (to_uint _sp) 1520 /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc *; call{2} (verify_87 k s msg); call{1} (mldsa87_verify_mu_ph _sig _u _pk _sp k s (MLDSA87.H_mu (MLDSA87.H_tr k) msg) m0).
auto => &1 &2 H; split; first by move: H => [#] *; do ! split => //.
move=> _ rr mem safe sp' [#] -> h1 -> ->; split; first by move: H => [#].
by move=> _ rs ->; rewrite vrc0_87 h1.
qed.

(* ------------------------------------------------------------------------- *)
(* The verification functions accept what the signing functions return.  x is
   the seed of the key pair; msg is the string M' of the called function      *)

lemma accept_87 (x msg : W8.t list) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (N : int) :
  0 <= N => gres_87 (ksk_87 x) (mu87 (ksk_87 x) msg) r N = Some s => vok (kpk_87 x) s msg.
proof.
have [eS _] := kv_87 x; rewrite eS /= {1}/ktr_87 => hN h.
have [n [_ [[_ [_ ha]] ->]]] := gres_ex_87 (ksk_87 x) (MLDSA87.H_mu (MLDSA87.H_tr (kpk_87 x)) msg) r N s hN h.
by apply vrc_sig_87.
qed.

phoare verify_ctx_fr (_sig _m _c _pk _sp : W64.t) (n nc : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (C M : W8.t list) :
  [ UMldsa87Api.f_mldsa87_verify_ctx :
    arg = (_sig, W64.of_int 4627, _m, W64.of_int n, _c, W64.of_int nc, _pk) /\ UStack.v_sp = _sp /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\
    inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes Glob.mem (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem (to_uint _c) nc = C /\ bytes Glob.mem (to_uint _m) n = M
    ==> res = W64.of_int (vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 0 C M))) /\
      bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mldsa87_verify_ctx_ph _sig _m _c _pk _sp n nc k s m1).
auto => &hr [#] -> 7!-> hsp hs hg hm hc hn hk hsg eC eM /=; rewrite hsp hs hg hm hc hn hk hsg eC eM /=.
move=> rr mem safe sp' [#] -> hv _ _ /=; have [_ i2] := inpV_pk _ _ _ _ hg.
by rewrite (keepV_bytes _ _ _ _ _ _ i2 hv) hsg.
qed.

module CtxPair = {
  proc f(sig : W64.t, m : W64.t, mlen : W64.t, ctx : W64.t, ctxlen : W64.t, sk : W64.t, rn : W64.t, pk : W64.t) : W64.t * W64.t = {
    var a, b;
    a <@ UMldsa87Api.f_mldsa87_sign_ctx(sig, m, mlen, ctx, ctxlen, sk, rn);
    b <@ UMldsa87Api.f_mldsa87_verify_ctx(sig, W64.of_int 4627, m, mlen, ctx, ctxlen, pk);
    return (a, b);
  }
}.

(* mldsa87_sign_ctx, then mldsa87_verify_ctx on the signature: both return 0  *)
phoare sign_verify_ctx (_sig _m _c _sk _rn _pk _sp : W64.t) (n nc : int) (x : W8.t list) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ CtxPair.f :
    arg = (_sig, _m, W64.of_int n, _c, W64.of_int nc, _sk, _rn, _pk) /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\ avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\
    inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    disjN (to_uint _sig) 4627 (to_uint _m) n /\ disjN (to_uint _sig) 4627 (to_uint _c) nc /\ disjN (to_uint _sig) 4627 (to_uint _pk) 2592 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list (ksk_87 x) /\ bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list (kpk_87 x) /\
    bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 (ksk_87 x) (mu87 (ksk_87 x) (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r 9362 = Some s
    ==> res = (W64.zero, W64.zero) /\ bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s ] = 1%r.
proof.
have keep : forall m a l, inpV a l (to_uint _sp) 1536 => disjN (to_uint _sig) 4627 a l => sigout m0 m (to_uint _sig) (to_uint _sp) 1536 s =>
    bytes m a l = bytes m0 a l.
+ move=> m a l; rewrite /inpV /inp /sigout => -[#] h1 h2 h3 h4 h5 h6 h7 h8 [#] _ _ hf; apply eq_in_mkseq => i hi /=.
  by rewrite /bat /loadW8 hf // /outs /= /#.
proc; call (verify_ctx_fr _sig _m _c _pk _sp n nc (kpk_87 x) s (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n)).
call (mldsa87_sign_ctx_ph _sig _m _c _sk _rn _sp n nc (ksk_87 x) r s m0).
auto => &hr [#] 8!-> hsp hme hs ha hv hm hc hn d1 d2 d3 hk hp hr hG /=.
rewrite hsp hme hs ha (inpV1 _ _ _ _ hm) (inpV1 _ _ _ _ hc) hn hk hr hG /=.
move=> rr mem safe sp' [#] -> ho -> -> /=; have [i1 _] := inpV_pk _ _ _ _ hv.
rewrite hv hm hc (keep mem _ _ i1 d3 ho) hp (keep mem _ _ hc d2 ho) (keep mem _ _ hm d1 ho) /=; split; first by move: ho; rewrite /sigout.
move=> hsg rb mem2 [#] -> -> /=; rewrite vrc0_87.
by apply (accept_87 x _ r s 9362 _ hG).
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiVfySpec87_UAGL_Proof.ec ◇
║  kapsam ─ 19648 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9b4ca9f100b687e028e3c84623566d5c9f7297b1d9b969c33e6f6e68b2475a5839e40a5407af83f983d16dc9b8d2838dc2a200dc1d8372beffcde9400619eb0b
║
║  13dd0d207b26183592cf5235a43ed3f7937cec2b1aad81f58f6325fb741c311f107661aa4a34a5e372bad73ca133c7fccec482afb1ce1a5e32fc0ecb38f6898d
║  7a7c0d34fc9f5fe33a1d2cc11d9f61fa7f1442eb4eba0be6d37d5c409f19e906330133b6c1df8d8ad256e190025611060e935f04367b149198f5484837e289b2
║  49183309d3a0ba434e29089283560c2ce8d12b021e6438f9aabb6758405bec67ae433a5dafdbd01d33e51464648cc5f3e3af5893f6adcee3346bb28fb6f74078
║  e8043c7946f44b25c814c39e1399ccd0be22055751ca7015f78487a1420ebb049f933887de4e1f705648b91762883da668c5934b7190866e1797c6a3dfa6badf
║  4498887194831aeaff2f365113530950cd12aa04028f8144051a5cf6a29955c9173207e04e4e4eda5e7bccbf489a91c998b57e965fdff16f594e1b97bebf411f
║  0afb2d6fae8c3f087ffe825b14799431ef6df15603804ceb67660e7002ace4e3d71985deca7ac759790925c7abf799442308fc80135ee4c6876e1efa8ac40b3b
║  cba70af389a33ba0de676445aa23589bfa08a8a8eece8d4477b661046acc63cd772e3fe49207598251731877269c37d7a780e6f6c6d64c0625a81934b52cf98f
║  a0be2ae0bc021349a98c62a88896593054d217b746ff7f6876601345e939337e321577edb3a61503aa624eaf8e2706cfc006dd5cf79b47ab07163965a2cae7f2
║  027045efa348283565dea7f2be6b69d70f5203fa5e871539286e0d9abf72983f8e7745fbe5a130c9e2f292dc63a9127b12614556519639706b42199301fedeb4
║  66b247dfcef279944ba19e68ddabcd558baaa720843f2eb3139d472e4e37629d06a803da877508d485a40543bb08c8b2f29f2f1515c4e24c92e41e97aa75c54b
║  89fea6585465411af9c82bed0adc16a9603ed83ad2ba080229ba0d809112127529c080191aca32f53fb7eb81689f332574da20758fa7f9a103ea8e0d3e3ad9d0
║  5d8874d17a725e79ff77a6e699d2a7351ea0070289c6b042630a5457922e2d8d17ab5d448b51015cfecae7093487a0a158139a32785e9e67fcf32b45f9fcd7ca
║  66b95ab957233010e86c1ed98f3f09778ed7934fa61c21bc0a1c4e002b104c886e88a5f9d4702293ed47601e366957f0e918ade687d7ea8c1dffba67209710fc
║  c55857e00ff819e3546dff32f4ed36815cd0d9410be87e4a3354843f0c559e29df21116d4e508c1510769698c25818a1ae8302f4d3cb382d42c320727018c247
║  b984a00124a6fd2df79960ad9b30176d397c1ba7b8d0e24faca3a8d855f6eec92d347af9e506e6cd9e3896d522f1920b608495b526e4d9498c6fe5490cfa819f
║  8c4dd92fd5779943bf5795e1776653b74d5e4c7f1258578d28ef8cb84688c9aa089722061e56d5a704d43a5213403b77e8471a57dc261582988ee9547de731a5
║  3f8ce70dae02179f9346f0c1591ba4f9560e3602130b5faa03589d6198325e973e24a784f43dcfc665f3f213d4030a330dd42bff017575b5cd76c296cfd3b47c
║  9551ec375d5715612906eb479cb0070fb13d08d9336607054f7cb72c866545d61b7e59657691b69278d27caadcdc2c59fa56fd5c37ceeb1f4ad08f89d5ec6b68
║  de8ba2314fe80230209fe64bc68a5a8bcdf4c36218c5216b53e795199508f3b6278cf4734b3cda3c94282ee44d2c73a807290bd61dadefffe0f16c934f7faee8
║  96fcdb419011755d172ef389f518c3293669e5d5941a791d8b1b8cddf95184df23ccb7640ea4cd03db29dcd9157a73cc69bf49d3d51c9b2c6eadb7fdea072817
║  9bc21c3624bce8b3a9e35b2f75a9784a7b6a226e1d161e7efb15177e559df81f8f51a9779545a8300fd280c1a5e044956bb7e2c757e6aed29bc573b0488ce2d6
║  e2372c3ec4529704cd22b407971602f6e326a376859d463785937c7e4ff16b004d6924331ef377edb72888fdac22bce8cf0ed3feb98d9b29ee68175dfea44e6c
║  134aaee8e7835943e33f9aa2cddbe5621fedd0897e1891158b5a116467e516201af34afccd272bfd49a650d14c80c8b9bc1e1d66e9c4fe4af5535f3c13ea072b
║  b6bc54d1c704b66ed0440e18a8ca20b643c7a668ca90cc702edcd7fd8c59e24fb8e0b54170d3a3504aeaa1fd0bf768f13a5ce53cfaeb1385fabda073ab789b28
║  b5b2a989ac2a803fe72c9c53795b22fd83c5ea36f1ebe5c90ada9507494022a588018d89070e8a922bebff2afa1119a5ef3da8a4fe321537c377d36c0ff65dc1
║  404789b32bc0d529013842382bddf46d4c792ac8b1a109834090cfa40deeca785754709affbfede25502f8e81fef3f72a97f4dd6276f5dd59986e45798e2738b
║  cbf8ba5f715aeee1f4c38c314956cf65b7b60d83723449df17ddae5502035621eb1b4be30d5bf9a8a036a01c4947def5ed1b9450e232782a5dc7ef6c80a2d528
║  b4273c927b3030f92ff6138e2b23c17f9819f72ee918dc0b1050f3c72912d878da98c1af64528e90dbdc79c843d94ed01157a81d0eedc47428219291f3da8185
║  0cd7ba02692080475277f415a93c73753fa38c9c17f2723d7e7f4320643a4935e6d33315b20db931773c441857bdae42f6f1caf19fc8429e7ab46e0ac2fe11c2
║  59fd0bea0bf76a01e3b4f54e3d6f81c660838aa83b3af67c8eabfca841de1d06d778dacd85450acd07ee888cd7cbd2c159f1db398285bb88a2340670bf343b69
║  80c6ca205ce5783c9cac883457623dbc69664de6e1a40068a66f1d94ca1037c934ab75560da7ba75e57b2d9f894240c2de39de985c3308a344ac0e5867319fef
║  260851b4dca1b7b52bb1b0a0f1fde799e176e03553b8a887d2dd852047e661477834765e6247d86809fb9aac618a5a8e5ac121eb3baaec4b9e130df5d644cebf
║  8f050ee722fb69df5e99647231152601fa60dce960c4adf2983eef7935ffa61d4af137ef72b81785ebbbf8ef7c9729f66bb80e5a0b1295778e50d48378fa8318
║  87412a04388086939b60231a664032a9412dc4bb1ec4b5dbd1e4fcf0c18028e1c46c3faec797b9f954262d080e66a2dca219c8df6f31b4f8908e3e1655ded5c6
║  efb9b014179c35825013d3651b0ef24aa7c709cae45e52287b59ff3b19317a08b22ae00a3987ac36790d977ba5c355837c23e223c6a6a7e152d337a1fcba3e99
║  d40de9a675bc34a709cce6207e3c5bf27173720b655778614fbfb8804939dcd515446b04e599e512371b2885559e09fc888e769ae241cdee8ab61eabdd74323e
║  574df83d1481190679d10fd32fb48deac5e78f37e968725bccf17d51092a3629bc3d0934816be599b0953f66c49c5febf00a490ff86de801e324043e6f7e8b81
║  aa16d6f76ab6c582f5308fbeab52cfbe42567095f18a1368c01acb96f026207ad8645acb377b1309fa93fd3f3c6cdb409a3dca4e4d5c69b85557671f0016b56f
║  112911bd2061c3c6f313fed776e4c845591984e69285ad295bd441ffecc08449aa09acc88e75fdf37c247023c39db0ec356a21150b5ca39bfb24554892150387
║  b213910aaa22c1d1fe956706e9674027ac6f182f11f79c7bece013a2a71b3a7ccf554e59a3490e390e69dbe2764790643d771e394652caf620496e8683091ed9
║  d99bda7eda2b79134af9669499668e2e730368ee54fd5942ac63a7d04c0ed757d74bf982d695bbb4c6910519fd06df29aa5084941dc23b2fa3c44d42f6cf2c16
║  1a0ca353fc25ff891067921e220531c5ceb6b22e8a08c9a75a5f92083a42464da89d3f12ddc4f40909310a3d44e576f12c1c54e93592b7c2dcb5c005f823c6b3
║  0f7e345a88ca0aecc167015617c70f044a47fd460709083ad9e8c5ccfd558a928185c56100cb2ea06b20ce083e02909f6f7203767a09bbd78b737e4dc9ef65c7
║  d0f86fd75c33f7cb81a9fe313dcdb189e6879e23d1d489be2a0e89348185eb526a53c558230962bf108710ed0bd80548f4ffdcda6a9c0a7acb3704db243f89e3
║  ed768ed13d3b8810b310a4034e839aa55df12e0927788f45337c4a0620b9a6400cf43fd49e5365a026773a9fe9862b022ae8c58454e246d36b0e978a65a8d9d8
║  76067c3be0888518ecd921df97748467ea61fae5833385aaa4faacad4e837f0b4f07cac16126326b1448f029a752bdfa618fd2bbb4a82b90e6fc5b33c2b4fa90
║  da86577ad1e7fae54a8e5fd6d86b263ed5cab9191a2c195801b2733d4132a057c99bcce03d8a83c3b7ea522d556957948ad194ad52487d3493f402119336aece
║  3eb33efe936450476a1a4d496178f43302d71de4d94ba3bf1c047ef22392152987e6e624c2b799eac9908b3eb3dcadaf4651276e9af1503f2f5bf1649c3741a1
║  645c20a9cf46d8e21a571c88937852fd0cf505d17e0f8fbed195de61e6eaf38cab9bf67b4fe69d4797b5bf07e8e09b2053a48f74ded37508babfe11ad06775d2
║  891cf18c10260d4b744a540998368de5dadf878263c56ac165aeef205ab7c94bf086c67a5e4a3944b1f915e4bc2c0346267087631f1a5433deb5121caf7a2bb4
║  0ea3edc9e218f217c8de5fa722bbbfa05cd32e3c26d67023ef37c6ce304eb8510b338b4f5236b457ba870262893bd56cd5a2426b3fbe0c5a94e5e225f36c5bb2
║  7102e853487d49da9be2f4b0f64cb37b2605f74d123afe43b5cefb2a9c02cfe8a78c732f4fc0eb45d6fb78dd7fddbdaf3873077a0db0caf0dec3af72cfd5d79f
║  d8b467d27aaab4a97acb4b32533778e5199572aa3290df0ad46a261239e1cdeb30a5f014204ee3066ae4e08d6d120fd3e4042a466c517dbccb59db965512de2e
║  45dff1b4bbdf0a864e0b5af76344c286c5cad6c0c24a448a9d2ea63ee8042141ab3380f730d36ea12ae688ade389a7822edc4bbc8bf32ea762fbc70a4bb7dac2
║  ba795fdfe574c0cb3fbbc004fb779a9c2f36d3e55aafbaaefb684317226fa7bd9554780288ae2c68ac19319a7ecba2657a34fc7281bfed1ca2a23b63c901d96b
║  bcd86401fe26f993680e2227109f861985e8fc1211ca3b67aee5a07734ad67d56c37a67e904e7be2978eceb14b280351302c381f01c2fdec56e40d40571d17f1
║  5c521c7274e95a242efa68f0ed6a6008f5a0cb04db457506dca4395c366e4897245de27fe708d647c6965b005dbbee8172d40d5bc23d47b8ac464bf80c042f5f
║  a843811dfd0767173a5921a3c9d885bb9b758997c69b3be895557146a5c9885baf68cc7b415b0684328b1ea550e2a5df41dbd965138ef06b3cf09594904255eb
║  f84563ae053fd0b2698ab53fbda1530808daba27dc39269fea1103ebfec22f57b7d67d3812360563c0358e0bd63d1ab9b2675cfaa7d46ed12baeacbf655c0834
║  c5673c16588e1a490e0626ab7750bc193fc893be46b388fe85a4cd3919f2c74f047d8b52dbbc70e4f0a1a6469f5c8da59ac16bfc961bbf7277126531122fb609
║  85db88ac367b94e9af695d620b2d3f51dc2ca264a9a1504992e30621527ce34fc5e1549ac9f04f5caa8fb4d918182ee7727c437eb80bd25e5d3fddf7021dd917
║  e8b6fffcdd418330745791f85eee421d29dddc5653050386043669634dcdbace8c4ffcca174eebbd36e9f1be37efbb9244ab51e6a15b96e4d1968431bcf2b0fa
║  aa041155c5803592a4fa1f688f9be18e0b9d884386c93c82cd0548b3ac1bdd59548a9e877436d6793dc3691dc234330dd264ff2084acbc2f00663d8554417d6d
║  9dbcef6b6a7aa9b941b8e8888df58d374532b5b36e6deab4936dc97dd0f8be101e1b5c1988420c4db66b006b91c333e120b9b6a8db33b3601e610eaead12f30f
║  140dca44a27eac3960d8fbb67e95dcd533cc8700e4b779888ebe3c2af13cd788ff01e65d18798a5d8a6464920cb2ddfaff42d99e72e740b3e801eade6da69bd0
║  beaf0ac982237106be1d2ac578463f375cdf204c334a4c2d242d408adeab58914f166d4ce40864ddf4006754f788724723ca8445bfab3131c0320b43138d3da6
║  5f86eec1ca6ef8d2b3a0aacc0b81afd6c9823f7c601c4b7474cb061c47e4ae6cd630b6a30faf44c2f80b2abdf0fec5e6f63647b80176afc150108aab5484b42b
║  695ff31cbb5c975cad27969f0c67bf84e248fd469f0b6042c3aaf06bd16f3373e15a2e264abe3d1f61742161c7af04f1c79af5d01d9ea2621ff82b19ffa1b88d
║  f20d7d159e550e261f0cf71f9b6238f3049efb6a2a0c165f98cce1972a8898a20d1eee280a148549db346c0179feb59a6cded2a28e1195c8816035583e465786
║  eb8307761a2972005b2cf759c12b1b02d2ab099c4e7861024647b20afb67e7fb6f52aa1944f9bff140865019b0032cd2184b058741bf7a9dc36e38d491e96b64
║  97bca8dbb710154b875000cf8f2ebb16966a14e60143df01844aa443c5f20d937c65a8e1c310cc18321fe0342a28e14490d6e74387c42563add08ca14857cfdf
║  06213542535a5cbbf744e10a2c3349547b8aa8b3d3db388bf07cc9caf1216fd0f1203796a0adb4212e3371809cc1ef0000000000000000000000000000000000
║  0000000000000000000000090b16191d21272f
╚═══ 1 ═══╝
*)
