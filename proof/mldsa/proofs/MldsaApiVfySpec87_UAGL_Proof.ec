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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  dd9f97e04499fdfde49bda46e95124966cd076bbba7c1b350257e2a48447aaaea03bbf9d83f4a7ef9ea051a8e715ed191ec182adc7565eae5872a2325bfb4205
║
║  9d6dc17055d99cf7f1755614616ab41341b173924eaf120f34cb64d68642e18798168f226a9358b92056d0cf7ce4d0cca858dca98971971dc55e89f0503ff554
║  414ff045a9ae5900b557b03d42b08b2ab04ebf5d9f2507c1926cd01a6824af5b66200f3b500cb13d7f163edb239735fc32870869f8f35516faa664d9c90705bd
║  8fbc4df17a98b1d9850e230e2c3faf2a545eca8f07d42be8252f6010a51620e11a47bdd25567dd211d23d060f4ce7ebd4b716df447ef42684d9d7943475f2cbf
║  a7e45ef7e6d1c1b69e52d6ec5a38426eec6370dbfea061f1aa5338017fd16bc569506359f24d9326bea25b8d67e37a6bd56962fce367d3d7f6217984f6835bd1
║  dd52f1fd91a6ef648e5c12b4f8a8660ea87f357817cea41d75137a37d57ebbe53bd89cd288b3c1d3802dfab3ce721a06f9270a64b733bc2e68660f53e2a6a5c1
║  da5f9291ed9e7e49e50c2bd664eba6dacc73a4377573346f606d16bb1c7dd6ccd07db64b23433131e276ea960090342b3d3bf439847085d1eed258d43ca7a839
║  9e81277df24c95c8987db86613f39bade9a652f185a4578f022daa00f03181c51352c54ac6b73e1f5f8cf810e46441c5f171d573803f6f321893a641a57debfb
║  f14872517e4ee3d2445623e1c5d574576e6a1cebe8528e62b07f9af856bc90dcdcb573ac71643238240552c824a69e24203457ca56e51e3bd07ed8df9587aced
║  b6279cf733eaf023eeb7ca9b40c5c576ce6b614a1a388d04f087144099e1aa281ab8da421705ead0b35130edcb9537f19707ce2db453279c48403759b60decc6
║  393aa56a8ebe610f38926e557731c5565298da94376284ab9be51b4f2eaab6b7634da283e154d8d3521d246333496877768a19dd2da6695300ce959f28470aa4
║  2d7dd636e6ac001e36c0cbb3883935b451e0c9b3a2a2ec80ed4d65205de99924b14599129b6cefc0d336fcc3820c6dcefd0466cb182635fa7013c8206d6763ed
║  c41f4198cadd03c7a9001af09e695e9c02b0df150fec9bb4bfa3c991aca3e4495fb2f6773afd81a4113de292b42a20b7af18ec4f30b719b29f9cd83ebc030026
║  68bf3a4b2def0366d70fdd3b77aa6fc4cadb45909fb0786a4336432afb21599f02b2c3bd16659591efb17c0f7476e869945a68aaf2c88b2c4548203a55077e02
║  9c0b82a2ff32526f9565cad0479d23104d8e8ed837ab4a77266a7c7b0a24ee9fd3e914c8ad85e85499497d006c0478c5c8f685d2eb6e6e9c2946fdbe5142b031
║  4362bc0435d35bcb68e722f0c5e8157054f886c5d6a7620fb1f2b629e52a9a8844f6f3b40d50045a7d03aeda3924a26249046b22ef60b9711d79cc9b584ed840
║  644e0b7233ad1e020434b264d54f89dfb1bd165619dd2081c865401e2c442a91fcd7e3f89a394cbe49d59d4d303f3e37bc03d1a4383a8157a22bc407ea9fbc10
║  2301a93b16f2dc4b88aef4903d46a08c0b5e74b7a2eca02d7487570699e156e0009728d1d05e5747bc07176ecc54e4c5c470809e13af4d1c84f0e42fcd0a3b9c
║  0acfcb20b4bd4727de57eec003a3bf9692d33b20b47506d3319a8255e84e9fe8c8b814d1fc9bb028d4b01597e9b9412b2ee91022c7b71e771e4a79365e6daa5d
║  076fe165b5c0f118af09ebc7f14c8fa55fedc8ca7f03f5f26c3fa1c1bfbdc6546e9edbcd3366945d384fe58c2c16bd5b7efa0de5edf7f40e9ffd26db66caa441
║  b7e32b587ecb5b9aa3e932eec4a7e7b32e87dd01ef7868c81f4d80a1e1e1a2a77ca0a66d8173465caec00112debff11bf0cbfb8c6119ef57d488e95fb64ef830
║  2860a27e877d48bedcd0e2593a5253e693c5da7a317c3d02c70caac57b7c4bc6f7f5d93ebbc61f17b8f95143b72881a76dbd67523706f23f2dae7617523117c5
║  a8c0b811f8bc4f3d33f52a045cc7490f96805ed440ea417274f2b5604af5189d623162ca064b234de231fa04fdaa06d60c9a8806ee1dcf2462cb456efd7ab4f9
║  b54b6d777ca2e1d93690b2464e46e4afe42ca6810c1320755e09d9805975de38fc2159829f7a5966f3829e9a86932c4f62ca07c583983ab5d2f5f0ef24017a51
║  514198f55f5184dd653cd98ab890bda741882820f04ca59ca8ea2c66fc38b3a5ff1986a101ab267a8995f517f1398134fac7d55c631f24f081ae8cca686d8912
║  3e3c50aa375294a640fddad6c12a114e39d57058dcfd84420c7b6ff9c97b83cce8ec0ddc53b62de9a6304367b9b1f4a73a8d1698fafe9a22fe5745542c566e9c
║  431b3e25da8c4d2d4db320accdd291a0225defe4045272d58736dc49dcd82ab321424bc4d1cbf958b952c8e2cf008cdf9d78a39e0c4ab2368b546b45a1b794e8
║  d1db3e46fe27c099d1acb00a30e78f1536d94bba36198f8295b49b22fa1d5932a931020661480a632e7a0cda2cb830d7b28f08e73655a29e431a4f3c809526e1
║  e95098d08c85f54c21198fe23181ee304b7b62f112e736637462923c1a51558de0993c2c697ac7782c565793720820775230bc1a4b42bc22bf214e7d1aac92c4
║  6b7b7067d5af03aa1a9fb35542e4d1cccd1e131cba2a1b806ddb2301316859aca72915516914cf2243fb85eb2b48ac02c6750b587e38db016a9ea0dce04d48f8
║  5ed2ca1ea37c6709f17346f5a2d1976ff539fa68fff4a525e5f2ee79b2994d8b6c4c4b99c346ef783642e83e06c41b2fc1f58ff4585e0c10e46b140b8a6f78fb
║  78cc80a0e1356a84eda95bdb7e480ee8627d02646a87f6c39ddf9cdb61710ef11a22711e62a6a07558adbc22733bcceee2558c20c397cdc5db5dec8a3fe192fd
║  d07b1f60756f048d291e873ad3ffa38528649c07b6259d8055ddd09973440ad5cf2de45388e380672b3aead7a4b5c257d90ebff246f2f45c41434225e6cd0fcb
║  7ab91ab1ea6e41b2947e47d9bb9097cfbd374459b944d083666a69da64c865aa351aabbb53b68ea3f7e4cba73315cf66ee9edcc53daefbaaa3134bd4e71ba6bc
║  888afae90a768e9d92aba040b3d7534203172be801844e2a5ac467039fa1db77c7fbac54533327bad9a1e17318aa9aa9b3a2a417507ad2565d8b6b75c56cad35
║  235e19daa5a29154f1da98e5134d243b120a54f5fdeb3d4c1bde2c2fa82559904ad8f14952ec6b8c9886aec7d8460c788257c517ea3e1cdd0cb8e555c42f9d9f
║  ed75d2747c637c9c412662b86a519e7aecefc210ddffa837d237f8e354ecd0fbd4627fa144b86d3938d10aa6696788d5dd1d1dfb39a1ab53182230e45377b87f
║  f7eff0c41523c632af8c95be6cb408de45f242626ef3688f9947f1b69dbe6e26b227a9efc8d2dc3a36842241af7842c7d2c91a3b72a5bf5db1fe07f5f82e88b2
║  f5db3686fbbfb2ee54cc24f2d6f47b4d342e59774b7bfb0fd48b7c946619d066531bb067a787156ef3810e791649afd0f6ea5763a119f758cd50a83d64a475d2
║  b1e484645d7556cd86b84b4a886edb3d0a63709cfcd5d952f510f71fad0d521f00bdbe249f2a3b53e15dc0c9dea40dbed7a78c3aaff19fc90d89b228184db269
║  6a886fcee8b2433628c9d1f60e9256b2d229296bcd68f04f18eb5d4cea1dad172f6d9cb0c71d1c8f470ff1bccf808087a9fbe366ff414e9cae99f490cdb14995
║  4c98125cf0f7dc3061430021770f92cd595d971925e9b420dda4a31ca68c17bf9dc07e1e01dbed20836470dfe333a581c3a65563b7772b9b6deeba5fe51fc5a4
║  285cb9592f5b7fc73376142a7a55b2a7c3048c482af25b3febeee0e9d2e48b95c6d9074c181ddcbbc5ede435f9787c14b94068a3bc54d149652bbaff55899202
║  3773bacb6ce23c4344fe00257708418f04ee668f6286c34004dc0d3a7f6c7b53bc3c688cacb2d8c93bfad5fb4400705a402f3e3063347d33f015e1dd6d0720fa
║  cbb19019b0ae34b672b5005f049d9cb5d193b2983283966012f5d8b71bb1c8496e2c6570f7b2a009a614be5eba5b30e36e56cc42dcd3b18e4d0c5306f33a8dc2
║  d139fb8ac4dff4b2a730963c4833f4a7eb5936c928587d8ab260f2beca672c81d3dc98d07429f296d267d1dee7996da100621485b0c0913a5ab3a969e5e2b62b
║  b68b86750a267dc3708ed2c02fbafe7f8fcc9c1a625c2e193ed69a897dc273b78b80007e13069095e38c3c05e94184e8a19481400abdb1a0a3a190540133f44a
║  2a0675e2cf69c38d8e630604aa8b06843b934575b534ec243eca80b41c69ed0083825cade3163f7b8720fb33bb40efbf71ce01feeeabc7d5ff90ad94f1b955b5
║  2202190a95b384e701621751ab3911458c430b0d5f170aa49d0b17f5a3cdf18096475f073184d4a2de8d3cb5a44486daaa56061759d795b8bbe84f59d062b76f
║  3f7dde41189b0ec9655a103242e7acd85003a27370a82ba6819cd15a91781197d06834b7f50dc5eb2d5eb73d7fc8ee31af950ef96e60a92f5b431c2021eb770f
║  d14fe51721af0db4d0ec4f03fb4c292612f7ea2c92936fb643c481610b7eed173a4bdf6bd1d6eb51c0a831f81d4a3a1485d5c4eaa3397fb9f5d19f86e32bab96
║  d13ca0740223c1644c539b54106889d7a06979ff80b3a4e91c72d5d91b698b57b1caeb6ecd23a175b7cc6ceb52be22855647f46fec67feb59c0850a088999ea8
║  0e85b3358cc2083c67125e3fbdd93581f4eb36d67203aabf5d93f2aee51aee2d6fc2be5781b2df692b3367d68c741514da00ea33f50dcf0d238218f4d3f20128
║  91fe497b95e72a8ba3441e4ed5e680311622c4348516c2f5a1617288a8ffc4b7f64ffa1dc1e9b6dcc145c97bc4f77af07c7b2b423677570ddbe4e6f0f55523b4
║  aef05b21812dccb184550131c3bd226721e854cd406318a73418421287fde4b33cde0e08992a4a3eb2543906447cd2258a96af6b9ddd98945ffaf4b5de74c172
║  1a5263068475c91fb728bb41cc5a819cab83f59b4b47554c7662bba91411e0d751c90e7337dcf4a1d0846844ae93013ef72a8b75d30f9b2c4663ae6c0e94576a
║  d108a9f2190bf915d3f4bd52d50817580560b46850feaf421079a77e6ce804cb6f15de53bda8331c0ef268f18990ba47d06dbbe63822bd972029f07fbb8a82cd
║  8f76b20d2fadfae420ce4d7d3e158171e60b321e83985c59ff2bf20de4e5f9bc21d704e2356cf9398459af583282336cd3585e41005d846ae406a66f39a0d2dd
║  22c7ed2d2639baef53ccb93adc3e158b2b7567ad0604d536dd5eac7c776dfb9c7b9667fb8e59bf56073356775edb7da93f5431eedd7c0ea0d1cb343739e78e15
║  399e704c6831d49625587cb55780519c0f94fa029a5b243be931cf76a66bb70617dcd65ca9968ac4f261ee5e8fa2097b471de38a55143cf26ac9a1962b54e4d2
║  0f667fa211120bb7fa2f0b51bf07665aa38fba9c6c607f0f6105d78319a43abe20a71c2a34457ad58368cdcae3b225cc938c19c6929e0505a442b224cadb0013
║  d917e67ccb9e2a884409066b592d6870b000e93667681f4abf746a6712bb41230cb640d6bee8f4719246daabcade0396b08d2e6e365149a1c76c845e7a03073b
║  340e76ca5a9b9cdb29dd67b0ce908b6af5f7fd95bf178babaa1475c261a6e7fdc72aecaea9969e57cca55a27676612aa741155b67757345f5d4bb968639c5412
║  3307f3b13102cadb8fa45a11e52127ccc28e59b970bd672679d5bf007a65998f8285228e51d6b77c01a0109489e8c30dbc6be9efabb31d029ae53928f023597f
║  01c6d94ba0f59e97b1e2b09ec25623081d8125ac44c20fa9249ad1178c3a1b233f698d40185917c1c51f0ee86d7dc512a9505cba3f174068e6f291c11e80dc18
║  1997b386f648da1c5043ff15748cebc8e2b9e9b4ab5c7a2ef55e35054a213e9170368043d449d9268f99705750a1bb6960faf721644db2fc658557b568959dcd
║  ea38ffcf54418ef3b4acc25d3f080fe15c86c40431e468ed78b0098848cdc7969662b54f3235eeaebcda62452f5a0cf7a71364774fd54804d3b4046c4cd462f8
║  42a34c6ace3ffaf14a98ad9a9b9f82377300a6106ed9bf4da0e2d388e5b999818e75f280620c92e3c02b85104b2786e35524a47fb6827b1b579ce648d8453ecf
║  de7781dd4f9b3de79661140e21de1580c826de45280a6f3de7ec850bfa910701ddcca0bc95cde158660ac97467d09d40a6c5b18c30bad50b0e7f5b3e627fa9f7
║  f4a9de0eb2520a8a4477dcbbafdffabf10b75ee2064ab6453abfe6a29bc99b81f10c1cd94026489450ca13b56de54b2eac54640754956cc453de66997af0d1ff
║  9e02f9181d0affe155b6a931ef5b25997672f3ca60e2b399e4fd61641e0c7be4718ead33e1b273889d4805bb95a775d84bc230933ee7061d1ccb543fef36d527
║  1ab305286fc67eb06254b5454cd5baab0c539420ca385261640d24ea14e01e1e5a7a0517870a08441eada77bd2aeb0c573819ed232e14f956bc8801fcb30eadb
║  6da0abb6c3ced41c52d8f3126a90a7b5f90a3c426bddff0f219daab207174868969a9cb5c7ec2a54607579cfed1a2240464b7086878c949aedfb000000000000
║  0000000000000000000000070b11171c262d3a
╚═══ 1 ═══╝
*)
