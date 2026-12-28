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
