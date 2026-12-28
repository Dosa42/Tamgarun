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
