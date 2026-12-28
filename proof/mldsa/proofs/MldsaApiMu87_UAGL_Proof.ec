(* mu = H(tr || M', 64), the hash value of the exported functions of ML-DSA-87 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaVfyMem_UAGL_Proof Mldsa87Api_UAGL MLDSA87_External.

(* the state of the hash function mu, 352 bytes of the global objects        *)
abbrev G_mu = bA_87 + 163136.

lemma at_must : bA_87 + 163888 <= 18446744073709551616 => to_uint a__dsa_mu_st = G_mu.
proof. by move=> h; rewrite /a__dsa_mu_st -/bA_87 at_of // /bA_87 /#. qed.

lemma tr_87 m a k : bytes m a 4896 = MLDSA87.BytesSK.to_list k =>
    bytes m (a + 64) 64 = MLDSA87.Bytes64.to_list (skD_87 k).`3.
proof.
move=> h; rewrite /skD_87 /= -h (bytes_part m a 4896 64 64) //.
by rewrite MLDSA87.Bytes64.of_listK // size_bytes.
qed.

op [opaque] mu_in (p n : int) = 0 <= n < 4294967296 /\ p + n <= 18446744073709551616 /\ disjN G_mu 352 p n.

lemma mu_inP p n : mu_in p n => 0 <= n < 4294967296.
proof. by rewrite /mu_in. qed.

hoare mu_h (_o _t _h _c _d : W64.t) (nh nc nd : int) (m0 : global_mem_t) :
  UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ Glob.mem = m0 /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ mu_in (to_uint _o) 64
    ==>
    bytes Glob.mem (to_uint _o) 64
      = SHAKE256 (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) 64 /\
    fr2 m0 Glob.mem (to_uint _o) 64 G_mu 352 /\ UGhost.safe.
proof.
proc.
case @[ambient]: (bA_87 + 163888 <= 18446744073709551616) => hG; last by exfalso => /#.
have eG := at_must hG.
call (squeeze256_fr a__dsa_mu_st _o 64 G_mu 352
        (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) m0); wp.
call (finalize256_fr a__dsa_mu_st G_mu 352
        (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) m0).
call (absorb256_fr a__dsa_mu_st _d nd G_mu 352
        (bytes m0 (to_uint _t) 64 ++ (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc)) m0).
call (absorb256_fr a__dsa_mu_st _c nc G_mu 352 (bytes m0 (to_uint _t) 64 ++ bytes m0 (to_uint _h) nh) m0).
call (absorb256_fr a__dsa_mu_st _h nh G_mu 352 (bytes m0 (to_uint _t) 64) m0).
call (absorb256_fr a__dsa_mu_st _t 64 G_mu 352 [] m0); wp.
call (init256_fr a__dsa_mu_st G_mu 352 m0); auto => />; rewrite eG /mu_in /inside => />.
move=> &hr *; split; first by smt().
move=> _ _ _ mem safe _ _ _ mem1 safe1 _ _ _ _ mem2 safe2 _ _ _ _ mem3 safe3 h3 _ _; split; first by move: h3; rewrite -catA.
by move=> _ mem4 safe4 h4 _ _; move: h4; rewrite -!catA.
qed.

phoare mu_ll (nh nc nd : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_hdrlen = W64.of_int nh /\ v_ctxlen = W64.of_int nc /\ v_mlen = W64.of_int nd /\
    0 <= nh < 4294967296 /\ 0 <= nc < 4294967296 /\ 0 <= nd < 4294967296 ==> true ] = 1%r.
proof.
proc; call (shake256_squeeze_ll 64); wp; call shake256_finalize_ll.
call (shake256_absorb_ll nd); call (shake256_absorb_ll nc); call (shake256_absorb_ll nh).
by call (shake256_absorb_ll 64); wp; call shake256_init_ll; auto.
qed.

lemma H_muK (tr : MLDSA87.Bytes64.t) (msg : W8.t list) :
  MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr msg) = SHAKE256 (MLDSA87.Bytes64.to_list tr ++ msg) 64.
proof. by rewrite /MLDSA87.H_mu MLDSA87.Bytes64.of_listK // size_SHAKE256. qed.

phoare mu_ph (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ Glob.mem = m0 /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ mu_in (to_uint _o) 64 /\
    bytes m0 (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr
    ==>
    bytes Glob.mem (to_uint _o) 64 = MLDSA87.Bytes64.to_list
      (MLDSA87.H_mu tr (bytes m0 (to_uint _h) nh ++ bytes m0 (to_uint _c) nc ++ bytes m0 (to_uint _d) nd)) /\
    fr2 m0 Glob.mem (to_uint _o) 64 G_mu 352 /\ UGhost.safe ] = 1%r.
proof.
conseq (mu_ll nh nc nd) (mu_h _o _t _h _c _d nh nc nd m0) => //.
+ move=> &hr [#] 11!-> h1 h2 h3 h4 h5 _ /=; rewrite h1 h2 h3 h4 h5 /=.
  by have := mu_inP _ _ h2; have := mu_inP _ _ h3; have := mu_inP _ _ h4.
by move=> &hr [#] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h mem safe; rewrite H_muK h /#.
qed.
