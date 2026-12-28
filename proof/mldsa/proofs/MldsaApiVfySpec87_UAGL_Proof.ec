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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  34fabf40c620030f6db158344f39fc632595a038a9662696656e5d1f5c4b6c9e8606be75a807cb2248fb4090579ec9cb006762bda522bbd1b903e09e2c013306
║
║  55812991f5228124794038ae67b07c110563f9b52c3699496d23cc09330d72a0df4deec4586470865a8f4fc80392d00cbb3bc60a54e3782a9813506290ffd05d
║  49ed1e142e6c907e1fd0cc1ac70bcb57dc062952ef080e298c1b8eb9aad60047fa9b3d0d8acc05beacc77cdd4390a8ada8a901a3fbe2524738819ef705621b1b
║  d935a29a95a445a04284f04812f5996d69a87eb9ebd424d2a508066a1485cf812a7e32f46e9d2ef9ed5ddb93a754813ea210b16d8b49923275e0b9e73c68c51a
║  ec4b477ef370cb6893637655fb715b627c535dce970479a4342a55a74946fcd7036981ea3e84220dab8c441d2f9f259f4e1241a0403746ccee9f943a6b527ec1
║  636db579606d70ca0fec86d2fb8016cbdc1ff403a9bc8885291ff19a3ca74f117cc5d7bc2425fb54f675dd534cbc6c1898cd1a1ee7d90dec34e37815e547496a
║  c4cea683669b46e780a1f49a9ba93eeeb8f317ed82ea0ddafe289992ed43f1ae6a655abf4e2d2c9dd1a816a1fe8a15d37cdf56d811ad14e2e9f987b236f08591
║  04f80b70b6dfd4c9587570af050e5a496fcf379dd00858bd74282d250d00fff3f765def58812ad95c90672307403fc4b83cd74943c6cc850efe4ffe0ca2f2152
║  4c5990aab786301ff67d111676cfee3351c6b531b1f24b74b9ef2e3e7bec9d7c6ec4d9deeae01f28b1f4facef40bf0e1d900de87e90143e499724635632e1eb9
║  12502c5551613fb158def340c886ef2667d1ce055d5c15b5b619c8a99c826b648d9de94d8a29b2b13302b3dd7945954e1c9756ed30bcf53c97771524349509de
║  b73f2ff1d6154ad7d5a45ef1eeb7c743fd561933e9fddffc846dbf6c84e03b90b6ff53d6d695d2b513df0abcbcbe61aef459403ba162d941bb4c9372a0af12c0
║  1dc381937fd9c7aedca4edafe2e78bf7a626f562fd366fbc102cf7b597293a5ad5f190652ca89cc6d791e960fdbb5223eedacd6e717b2f5e4dcfeaf333101828
║  9a8def189364ff0d412511b4a272a490e172c0b74f61951d5ddb4643bc9177afa7d412cd5527bfa4589df62953c62b7341b6a024a87c2ade213966e11ef9ebbf
║  98686bb2bc81f0a2874ed80f0c72f5c3f09608523f7344195e4446035a956c804fa45c9bb864413a1496a1a6c1df56968890e1d493a9a88779358b20dae8a7db
║  560abc33ad24da8287dc73b79f1dbe3f6e44ef8ec9009e8a7bed945b986c0673eb8fb5db236b86f358fcc5233cc79b80a061dcfd6a36122f8198459ad27b60f7
║  7e0549c8657dcd8f2917ceb46ff2181ad482f20e21ad29fc7a82b4cf584779f5de35841109c43f3a7f220ca80553fa699cab7ce1a3468813a7afce981d55812d
║  08278e7783e87fb99b73141300e44c7d89b17cb83389a288c2d0759652708791d9048f9379fd3dd780122bb7fe2c189130bab68e4ea9a281c854f5346a344a41
║  a51a58b19c07068696a3aceb83cfd14bf6021fa6f9114e0321d4521a2043f3df66ca4804eb4a1a942495c4b1a98ffcbe97aaaae7fbf1adc171c0f7faa090cd39
║  2ac05d6de15e0261a1451cbf224ed3023fdfa1c5350568f627abb87583a06b94477d52251603a977c09f7d5e3f6506103ef1ce5d0a0d0e25ed3a0d4d9aac17e7
║  b37583a93bba8a7c191607fe21748b47c62b5ecd9e8f0ffa3a4fc90708dab660fa223890a1fbc0d1fec8dfc1e30c5071a84cafa3bee24935a35c18df01616fe2
║  9b4e2639d189c63652a54892d86e361e1f130fe4d3d7f58e4a2db2655581e9d84693f5392e096182c96eb9ca8195629d3a592b0ba5ddace127e606384e51b7c0
║  fccedf54e32d8940d21277e825e1ce0ad50f5bd5bd5158bb3520ff634d1bd2e06136d86bf79dad72524c30825b2365871b89fa185decbdcca9612d41236a1e99
║  160f222c5661654e3d3e755e002dc36bf3481f3d8a0382c6423af3cd640101d3a4d43741689411abf23a6a0a1ccc0eb88223988da8ac6f415fd752756cba1729
║  9dca493f14de0001aab8d2a06e4873f55aedfc4124244b78446f9d942880ecde44d048d2b2b0c4ba31ae892042a974d78ec0018a7feb088b30f6398b15a0b471
║  5ef1e957e782557164e93171fde0f66d64e27cd876399e18c401b74d18cce80aafbe1e99f6d9b9ef5517790b21f768f44a4e4def88d6c527ab081d406777205c
║  2b9f35abb0b617e936978155f980fd2b1597c5178c13350b688037beaa51de9bd674e99071c89e460d5639dd2a544fbe28d059d0d2b2e29e3daadc947ffd15be
║  9827af71ce9bf2f765e812c05bd403c1284d5941bad772d59648ecceed7ea93a2930c55944d1d0a87ca9531b6a84864c71cb6f1fbf4618c4775951ad25082f9e
║  82b8963ff2f83663ac41a98bd9f9d740d8b29fcd9504cc3e99f8977fb81a6b1bfc46a4c064cebb7eeea7ebae447589852b4dc6be3514c50907f52a6f3e069821
║  0f9ac967baede1ade398271e4a42def8e5a5dabc10d41c7c2d2799fe0ea3667668fa954ee995e7404b76be72e513c2bf9332047941756d827633521e778dee7f
║  4e2f0351aaa91afc8105c19057f3757308398d1b071c0f0ae2845c7439168b6386d8d26c908ed06d85ba324f20905fa4c8930d06a17160160e1bd886dba73101
║  0da3070550c01e85f6bf8270c844a3eb473a24aeabb07fe328a396d0eeaef19a8828533fa070396531d04f3cc204e3722bb5427916b2badfa7e97260d4f02129
║  805c6ce5ed1e40a44f78f0f737c979b2f729827fc7d65276c37015a66980ed630085b9ca9e2e3bb7891d1c43c82987564ec76a41e4290026732ca66ca503e7ae
║  80a69bd53a5dd95284e551241f574b228c00a2e474dcbcb4647945b8401e69372de57549d3878a7a95b531173c7d2dbdacedda325db93aa12ca08bb9c11df908
║  3d6e5388f1da5cdce0d9f0654b13460193d64b91718a0fbbdd8b7f4be682e829b6c52ee2ee5ea9ff3d1e1fbf57249ef8c562623caeab3943052ff9e68dfe233f
║  b451bff2b4f58193b877a558837320d13cdcef8d57315dd14e5ecaecc46e8ec03952f8f69c4ee2210b9422e306490bf1b79a80b5b2aa9207758ffe6689d28b9e
║  0ad8e394c23b21f75921ae3a4a2450bfac0191a1abe6facf1afc488235f3f816cbc61f6901174206543d9320785a849a091a919f8e457515b51975be486265a0
║  0adff5739ce55e4a088c5f1c59e67dfabe44f3e821b6a3626c9c539537a7bf5865ad022304d58cd3be591a42dafce449e48e8785ac03b3abcacd02a80d2814b3
║  c31b89361047d19d9d5a4c7207b4eba1d8d3bd0a9d4c4403fc9033126a4b148fddf0cb8fd3f5e2313d154d3a8465c10710af1d5564fb2b614331a4ffc2b5001f
║  6076ebe95a339ea409a0096e5e96d8f48f64780c13405b58e14e2d6bb025f4e1735c53e870e788d7e2d1722ed3518354361fb42211a73eb73c75cf9bb0ee7036
║  c91ce65c3ded048d7e208e7d38960e227dabc98c291d0c461b669b5f96c9020f4a38c85585de6ddcf02497755487dfff505f91235887d0e9379b13f81e5de90d
║  a3bdd3096605bb7f98b31d38f3de8079ee80b2f63565f1a2d44e8e1013f148f6d380e207a8b1ce0e5abd8877d48287ab977bbc1522e72d3d7a67645e20209dd5
║  b4426475c6ab3ddd3fa6e2796c9bea2e7d8a77ac39923544927b41692df76c5b05e6b0100ecaa0a3bc505865a1e6d7c819b54214540bb7f75c0e073cefe49c14
║  8b3ab252d0c0f51820814d9d99ec4c7555185fd352ea6785ed87052654ca714d6db7668069bf3d988e69385339e8a9443e1c580f5a13c7462ba79747f4804f6d
║  faeaaf9eef17323b2b54b9fc727cb0ff7592d8f19eaa4a0bab54a904bed7d068c8bafd03780ee9e9b047e0a812260815181ee5d7776e900a089f5d6663fbd82b
║  108f7844bba2406b0dfa61902927b50b248e66e08b93ff04b25b48e693502ab0885ffc89d7a3deeeb8abc1dd5f0d5d1496d32ba4b7ed9d3e70175e591ed90f02
║  45a6ad5e1d0cf67a06cd513798cbf58da74564e45a4086018b27c6a3413c585a6d970f548099cd21df47d7762d76dbc5ac41c32efb6da531ad0dc6db594100da
║  c0ee7156c903054ef62e4a467a05aa2118f3fd790716e9cbc9d3c605670ed02fa194d26d13d68dc3c2df784563fd8c939b35a84919795735b5b9a209e0ae666a
║  78a78853aab7769335d212842bc484687a46b3b23766fc875aa29b0ef0b609aeae13aed89f13ae8d9844c5ed822562e1683efdfb5ad6cd404c0e3b4c57a24ccf
║  7a03d27727cdb1a43eecb4224abb4bf475ac04645ae7f83e079191e7ede4c3e13a23222d0e1473ab267f4dbd7f47702de6cd7a8cee2d5c1494c46570a3670dba
║  aed38c93aab8361e74b5c1a1cb0ea7443acaf72b426462a811cc7794dba134e6d21eb7031b7324102a597a0be03f598984e2098952f21c9b84068975fd83c862
║  c6e2fb6f635281d7eb26205fe7282f9cc15f48136f153d9d397d7c4f170a460189f7ee364e6e43b56f564c269f3a7ece36fd99c943e1f330edb7a7396a78820f
║  e367f0c82c549296926a701f04fc5fc45ea3e685a3291197b0475e2238849ae4b734b9296fe23493da01a3b131d92702e12229b72567a416e399d1b29aa79402
║  a07d752a28998e1aa96c7efb78ba0fb3e7279789acbd4db4c211a1598afc7ee73098a0b343a20b564cdac962d747497004f5257cc7614e382dac740bd4cc5042
║  f882379a60ec75e3754121e9c0eb6720dec7c264750f20ceb181554a0daa3f20b06960ed3f9abbf690d0de40c43fecff4b18d69cce0cede729f657b5b89faeb8
║  7ea9e48a3730db068faa9977666a0d900a52d120e9bbde25489616c434c5876ee148138a100cc90c2b38f1bd51bbe0190f106a07c5678fb70165df3906e8b20d
║  39ba464041244734e5cb35bbddfbb9d51f905a2583aacda40f572b5f5680fdef3fd221321cb158ce903a6f82f9678ebf92b4b30808bc94c2856cfd7b627aba09
║  57a9748346eb44c396ba0852bf316334843d89d852f63fcbe5bda3e7a75362a838338fae67e857825e8178ed82c794e827c949119f3b8940e7884c6857534eae
║  9c0d289e6ff5bb00d416ae8714c4a99da3680e228cf7ccf14a6f38f9828ee1725028ae68919ea0f216cc28ae73a7a110953a18acb19468c2f1041d1e7c0d1bd2
║  3cc9da0acb3f5dce63b39a7b78bdbc21fdde723d3bcc639a755a524cd2ef9306b01351f8ede36206036c3344c4d680eb1e6a70c63f194f1ebc002247656849bb
║  28524dc6aa4e43d63b567bafddab562ae5d87a85aa2c308947cf68ac897371ac93d01571d8418574ebfde89d5b601e65c5a856b3a80fb5d1c4f2260b8cdb5027
║  9525b2292f7b8b9a329eb13bc8c41774b2273daaa13e10297deee80c859c99e9cab02b4c3993a7113bdf8927d9a55b913c967f7cffc8bf494e23f80b923bdb36
║  1a70a6d5a4348f9380d1fd49467d6e4cfd3c3f0022fae311bfb31b5f523807e47c0a0d5320ee0f4d8a857fa51e6bbe00d22952623d4a41b9d8315cb98e29a0b8
║  2fd1da198144d6d74026579955e1dcf98bed5bd105fbd46b80a76861ad68f164580e66ef7c6420223aec529e9b76c729a17d26b524784a284f5922bed267a984
║  d90e41adb3862f79b0609fde41a5be459b038938adb412d7a5521527f424c184559c4b26f19e1cf8a020e2b867b18d193284667ea9731bfcb7a902873a36b84e
║  c5991041de4b9d17e6ce02aaa36b198b119c5bc204e2f003652c13f86072f18db865629b7269ad310e8fc02db5d2908d64ad51564678832c3bae4d22070d1e8e
║  c0ba56b8f6b4b1f6c4495b953051aea0e17407a4b2752272dddcb23d91c3ec890b4c4d402a410325af5051b945737d65fc5bc5ce230f415bf93ac6ffc48eb151
║  fc2de22ba45de5f11a4339192356c2b610af2c0e48c9cd2a4de9f8bb0630c82a967d3615aff00906d962f6774a61878d210bd8f0736aa7f4f9c4f62996da4a5a
║  60f3340cbd27cc66f24a84c423a8da88a9766fdfddf82790950c0005dfc730415d70b05b69d35dfff98d462841ca43e5014cc968c60f6c9f9422196e90218fe1
║  95740b03c677584bd42af03dadec28d91f2f431d7f231c56862ea13101c7547cddd56fe2dea8f8c2fea524b7ca6e66cc3560bb073e340e11f35a168dcaa789dd
║  d4f0c358547ebf9d9797dff0779de30bfb6745a0f493249533e2e0412e6cfbebf6b06148d4e709594165c274565174c4d8590d9e9f829709883bc91c5f500d56
║  d38fe1764ecb2b4008e520e0c6a26600b071938186d6a5f4337a783c08b92a7ca8b22593609318910596264c89e4dc819ff13ecfb7c3d5c05f3af38e7480b8d9
║  53aea75b90b6aa8c8b9d49dbbdb7084e0f2fb8a07a52d02984b10ff240bb1f1930a475c37e3c411829af56054c943988ff0d8755a46249dc79ec44fc15a262bf
║  0225345fb2da186471ad1929343d6276c1cadbeef9288588d1dce14b4f5b929399b0cee9284497ace2fc0e14748289999ad0d2dcf010222642454a57707894bd
║  ced6ecfe00000000000000060a151b242a3544
╚═══ 1 ═══╝
*)
