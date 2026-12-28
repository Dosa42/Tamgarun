(* The exported signing functions of ML-DSA-87.  s is the signature of the first
   accepted attempt; the program returns 0 and s                              *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof.

(* the result of a signing function: the signature s and erased secrets       *)
op [opaque] sigout (m0 m : global_mem_t) (sig z F : int) (s : MLDSA87.BytesSig.t) =
  bytes m sig 4627 = MLDSA87.BytesSig.to_list s /\ (forall x, wreg bA_87 x => m.[x] = W8.zero) /\
  frL m0 m [(bA_87, 163888); (sig, 4627); (z - F, F)].

abbrev mu87 k msg = MLDSA87.H_mu (skD_87 k).`3 msg.

lemma dsa_msgE d ctx b n : size ctx = n => dsa_msg d ctx b = [W8.of_int d; W8.of_int n] ++ ctx ++ b.
proof. by move=> <-. qed.

lemma asgeo0 sig sk rn z F : asgeo sig sk rn z F => 1456 <= F <= z /\ bA_87 + 163888 <= 18446744073709551616.
proof. by move=> h; have := asgeoP _ _ _ _ _ h. qed.

(* the tests of the lengths                                                  *)
lemma shr_nez (x : W64.t) (n : int) : 0 <= n < 64 => u_nez (u_shr x (W64.of_int n)) = (2 ^ n <= to_uint x).
proof.
move=> hn; have e : to_uint (W64.of_int n) = n by rewrite of_uintK /= pmod_small /#.
rewrite /u_nez /u_shr e pmod_small // W64.to_uint_eq to_uint_shr 1:/# /=.
have h0 := W64.to_uint_cmp x; have h2 : 0 < 2 ^ n by apply expr_gt0.
rewrite eq_iff; split => h; first by smt(divz_small).
by have := leq_div2r (2 ^ n) _ _ h _; smt(divzz).
qed.

lemma len8 (x : W64.t) : u_nez (u_shr x (W64.of_int 8)) = (256 <= to_uint x).
proof. by rewrite shr_nez. qed.

lemma len32 (x : W64.t) : u_nez (u_shr x (W64.of_int 32)) = (4294967296 <= to_uint x).
proof. by rewrite shr_nez. qed.

lemma uK64 (n : int) : 0 <= n < 4294967296 => to_uint (W64.of_int n) = n.
proof. by move=> h; rewrite of_uintK /= pmod_small /#. qed.

phoare crypto_sign_ph (_sig _m _l _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_crypto_sign :
    v_sig = _sig /\ v_m = _m /\ v_mlen = _l /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) (to_uint _l %% 4294967296) (to_uint _sp) 1536 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k
        (mu87 k (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)))) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _m _m
        2 0 (to_uint _l %% 4294967296) (skD_87 k).`3 [W8.zero; W8.zero] [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)) m0 (to_uint _sp) 1536).
auto => &hr [#] 7!-> hs hg hm hk hr hG v_fp0 v_ml0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [h1 [h2 h3]] := mu_hdr m0 m0 (to_uint _sp) 1536 (u_trunc8 (W64.of_int 0)) (u_trunc8 (W64.of_int 0)) g3 (keepA_refl _ _ _).
have [_ [h4 [h5 h6]]] := mu_sk m0 mem _sk _ _ _ _ k hg h2 hk.
have [h7 h8] := inp_mu _ _ _ _ hm; have h9 := inp0 _ _ _ _ hm; have h10 := keepA_bytes m0 mem _ _ _ _ hm h2.
have el : to_uint (W64.of_int (to_uint _l %% 4294967296)) = to_uint _l %% 4294967296 by rewrite of_uintK /= pmod_small /#.
rewrite /v_ml0 and32 el hs h1 h2 h3 h4 h5 h6 h7 h8 h10 g3 !t8c // bytes0 /=; split; first by smt(W64.to_uint_cmp).
move=> _ mem1 safe [#] h11 h12 ->; rewrite /v_fp0 hg p1 h12 hk hr h11 hG /=; split; first by rewrite /dsa_msg.
move=> _ rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

phoare mldsa87_sign_internal_ph (_sig _m _sk _rn _sp : W64.t) (n : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_internal :
    v_sig = _sig /\ v_mp = _m /\ v_mplen = W64.of_int n /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1520 /\ inp (to_uint _m) n (to_uint _sp) 1520 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (bytes m0 (to_uint _m) n)) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1520 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4.
+ by auto => &hr [#] _ _ -> _ _ _ _ _ _ hm _ _ _; have h := inp0 _ _ _ _ hm; rewrite len32 uK64 // /#.
wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 64)) (to_uint _sp) 1520 k (mu87 k (bytes m0 (to_uint _m) n)) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) _m _m _m
        0 0 n (skD_87 k).`3 [] [] (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1520).
auto => &hr [#] 7!-> hs hg hm hk hr hG.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 64 _; first by smt().
have [_ [h4 [h5 h6]]] := mu_sk m0 m0 _sk _ _ _ _ k hg (keepA_refl _ _ _) hk.
have [h7 h8] := inp_mu _ _ _ _ hm; have [h9 h10] := inp0 _ _ _ _ hm.
rewrite (uK64 n) // hs h4 h5 h6 h7 h8 g3 (keepA_refl _ _ _) !bytes0 /= h9 /=.
move=> mem1 safe [#] h11 h12 ->; rewrite hg p1 h12 hk hr h11 hG /=.
move=> rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

(* mldsa87_sign_ctx: M' = 00 || |ctx| || ctx || M *)
phoare mldsa87_sign_ctx_ph (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_ctx :
    v_sig = _sig /\ v_m = _m /\ v_mlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4.
+ by auto => &hr [#] _ _ _ _ -> _ _ _ _ _ _ _ hc hn _ _ _; have h := inp0 _ _ _ _ hc; rewrite len8 uK64 // /#.
rcondf 4.
+ by auto => &hr [#] _ _ -> _ _ _ _ _ _ _ _ hm _ _ _ _ _; have h := inp0 _ _ _ _ hm; rewrite len32 uK64 // /#.
wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k
        (mu87 k (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c _m
        2 nc n (skD_87 k).`3 [W8.of_int 0; W8.of_int nc] (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1536).
auto => &hr [#] 9!-> hs hg hm hc hn hk hr hG v_fp0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [h1 [h2 h3]] := mu_hdr m0 m0 (to_uint _sp) 1536 (u_trunc8 (W64.of_int 0)) (u_trunc8 (W64.of_int nc)) g3 (keepA_refl _ _ _).
have [_ [h4 [h5 h6]]] := mu_sk m0 mem _sk _ _ _ _ k hg h2 hk.
have [h7 _] := inp_mu _ _ _ _ hm; have h8 := keepA_bytes m0 mem _ _ _ _ hm h2.
have [h9 _] := inp_mu _ _ _ _ hc; have h10 := keepA_bytes m0 mem _ _ _ _ hc h2; have hc0 := inp0 _ _ _ _ hc.
rewrite hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g3 (t8c nc) 1:/# (t8c 0) //=.
move=> mem1 safe [#] h11 h12 ->; rewrite /v_fp0 hg p1 h12 hk hr h11 hG /=.
split; first by rewrite /dsa_msg size_bytes 1:/#.
move=> _ rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

(* mldsa87_prehash_sign: M' = 01 || |ctx| || ctx || oidph *)
phoare mldsa87_prehash_sign_ph (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_prehash_sign :
    v_sig = _sig /\ v_oidph = _m /\ v_oidphlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4.
+ by auto => &hr [#] _ _ _ _ -> _ _ _ _ _ _ _ hc hn _ _ _; have h := inp0 _ _ _ _ hc; rewrite len8 uK64 // /#.
rcondf 4.
+ by auto => &hr [#] _ _ -> _ _ _ _ _ _ _ _ hm _ _ _ _ _; have h := inp0 _ _ _ _ hm; rewrite len32 uK64 // /#.
wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k
        (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c _m
        2 nc n (skD_87 k).`3 [W8.of_int 1; W8.of_int nc] (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1536).
auto => &hr [#] 9!-> hs hg hm hc hn hk hr hG v_fp0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [h1 [h2 h3]] := mu_hdr m0 m0 (to_uint _sp) 1536 (u_trunc8 (W64.of_int 1)) (u_trunc8 (W64.of_int nc)) g3 (keepA_refl _ _ _).
have [_ [h4 [h5 h6]]] := mu_sk m0 mem _sk _ _ _ _ k hg h2 hk.
have [h7 _] := inp_mu _ _ _ _ hm; have h8 := keepA_bytes m0 mem _ _ _ _ hm h2.
have [h9 _] := inp_mu _ _ _ _ hc; have h10 := keepA_bytes m0 mem _ _ _ _ hc h2; have hc0 := inp0 _ _ _ _ hc.
rewrite hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g3 (t8c nc) 1:/# (t8c 1) //=.
move=> mem1 safe [#] h11 h12 ->; rewrite /v_fp0 hg p1 h12 hk hr h11 hG /=.
split; first by rewrite /dsa_msg size_bytes 1:/#.
move=> _ rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

(* mldsa87_sign_mu: mu is given                                              *)
phoare mldsa87_sign_mu_ph (_sig _u _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_mu :
    v_sig = _sig /\ v_mu = _u /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1520 /\ inp (to_uint _u) 64 (to_uint _sp) 1520 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes m0 (to_uint _u) 64 = MLDSA87.Bytes64.to_list u /\ gres_87 k u r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1520 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 64)) (to_uint _sp) 1520 k u r s m0).
auto => &hr [#] 6!-> hs hg hu hk hr h1 hG v_fp0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 64 _; first by smt().
have hd : disjN (bA_87 + 160768) 64 (to_uint _u) 64 by move: hu; rewrite /inp; smt().
have hm : forall x, mem.[x] = if bA_87 + 160768 <= x < bA_87 + 160832 then m0.[to_uint _u + (x - (bA_87 + 160768))] else m0.[x].
+ by move=> x; rewrite /mem at_smu // memcpy_get.
have h2 : bytes mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u.
+ by rewrite -h1; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hm ifT 1:/#; congr => /#.
have h3 : keepA m0 mem (to_uint _sp) 1520 by rewrite /keepA => x; rewrite outsA => hx; rewrite hm ifF /#.
rewrite hs hg p1 h2 h3 hk hr hG /=.
move=> rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

op [opaque] sigoutH (m0 m : global_mem_t) (sig z F : int) (s : MLDSA87.BytesSig.t) =
  bytes m sig 4627 = MLDSA87.BytesSig.to_list s /\ (forall x, wreg bA_87 x => m.[x] = W8.zero) /\
  frL m0 m [(bA_87, 163888); (sig, 4627); (z - F, F); (pK, 648)].

lemma keepH_bytes m0 m z F p n : inp p n z F => disjN pK 648 p n => keepH m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inp /keepH => -[#] h1 h2 h3 h4 h5 h6 h7 h8; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h8 // /outs /= /#.
qed.

lemma keepH_frL m0 m1 m2 a l z F : keepH m0 m1 z F => frL m1 m2 [(bA_87, 163888); (a, l); (z - F, F)] =>
  frL m0 m2 [(bA_87, 163888); (a, l); (z - F, F); (pK, 648)].
proof.
rewrite /keepH => h1 h2 x hx; move: hx; rewrite /outs /= => hx.
by rewrite h2 1:/outs /= 1:/# h1 // /outs /= /#.
qed.

(* mldsa87_hash_sign_sha512: M' = 01 || |ctx| || ctx || OID || SHA512(M)      *)
phoare mldsa87_hash_sign_sha512_ph (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_hash_sign_sha512 :
    v_sig = _sig /\ v_m = _m /\ v_mlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _sk) 4896 /\ disjN pK 648 (to_uint _rn) 32 /\ disjN pK 648 (to_uint _sig) 4627 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (ph_sha512 (bytes m0 (to_uint _m) n)))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigoutH m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
case @[ambient]: (asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _sk) 4896 /\ disjN pK 648 (to_uint _rn) 32 /\ disjN pK 648 (to_uint _sig) 4627 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (ph_sha512 (bytes m0 (to_uint _m) n)))) r 9362 = Some s); last first.
+ by move=> h; exfalso => /#.
move=> [#] hg hm hc hn hh d1 d2 d3 d4 d5 hk hr.
pose H := ph_sha512 (bytes m0 (to_uint _m) n); pose C := bytes m0 (to_uint _c) nc; move=> hG.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have hm0 := inp0 _ _ _ _ hm; have hc0 := inp0 _ _ _ _ hc.
have hr' : inp (to_uint _rn) 32 (to_uint _sp) 1536 by rewrite /inp; have := asgeoP _ _ _ _ _ hg; smt().
have hk' : inp (to_uint _sk) 4896 (to_uint _sp) 1536 by rewrite /inp; have := asgeoP _ _ _ _ _ hg; smt().
proc; rcondf 4; first by auto => &hr [#] _ _ _ _ -> *; rewrite len8 uK64 /#.
rcondf 4; first by auto => &hr [#] _ _ -> *; rewrite len32 uK64 /#.
seq 4 : (v_sig = _sig /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\ v_fp = u_sub _sp (W64.of_int 80) /\
    UStack.v_sp = u_sub _sp (W64.of_int 80) /\ UGhost.safe /\ bytes Glob.mem G_ph 75 = H /\ keepH m0 Glob.mem (to_uint _sp) 1536) => //.
+ call (oidph_ph _m (u_sub _sp (W64.of_int 80)) n m0 (to_uint _sp) 1536); auto => &hr [#] 9!-> hs /=.
  rewrite hs hm hh d1 g3 p1 /=; have := asgeoP _ _ _ _ _ hg; smt().
+ exists* Glob.mem; elim* => m1.
  wp.
  call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k (mu87 k (dsa_msg 1 C H)) r s m1).
  call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c
          (u_lea8 a__dsa_ph (W64.of_int 0)) 2 nc 75 (skD_87 k).`3 [W8.of_int 1; W8.of_int nc] C H m1 (to_uint _sp) 1536).
  auto => &hr [#] 8!-> hs hH hK mem.
  have k1 : bytes Glob.mem{hr} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k by rewrite -hk; apply (keepH_bytes _ _ _ _ _ _ hk').
  have k2 : bytes Glob.mem{hr} (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r by rewrite -hr; apply (keepH_bytes _ _ _ _ _ _ hr').
  have k3 : bytes Glob.mem{hr} (to_uint _c) nc = C by apply (keepH_bytes _ _ _ _ _ _ hc).
  have [h1 [h2 h3]] := mu_hdr Glob.mem{hr} Glob.mem{hr} (to_uint _sp) 1536 (u_trunc8 (W64.of_int 1)) (u_trunc8 (W64.of_int nc)) g3 (keepA_refl _ _ _).
  have [_ [h4 [h5 h6]]] := mu_sk Glob.mem{hr} mem _sk _ _ _ _ k hg h2 k1.
  have [h9 _] := inp_mu _ _ _ _ hc; have h10 := keepA_bytes Glob.mem{hr} mem _ _ _ _ hc h2.
  have ep : to_uint (u_lea8 a__dsa_ph (W64.of_int 0)) = G_ph by rewrite lea80 at_ph.
  have h11 : mu_in G_ph 75 by rewrite /mu_in /#.
  have h12 : bytes mem G_ph 75 = H.
  + rewrite -hH; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 /mem (at_hdr 0 g3) // (at_hdr 1 g3) //.
    by rewrite /storeW8 !get_setE ifF 1:/# ifF 1:/#.
  rewrite hs h1 h2 h3 h4 h5 h6 h9 h10 k3 ep h11 h12 g3 (t8c nc) 1:/# (t8c 1) //=.
  move=> mem1 safe [#] h13 h14 ->; rewrite hg p1 h14 k1 k2 h13 hG /=.
  split; first by rewrite /dsa_msg /C size_bytes 1:/#.
  move=> _ rr mem2 safe2 sp2 [#] -> h15 h16 h17 _ ->; rewrite ldrsw0 p2 /sigoutH h15 /=; split; first by apply h16.
  by apply (keepH_frL m0 Glob.mem{hr}).
hoare => /=; call (oidph_h _m (u_sub _sp (W64.of_int 80)) n m0 (to_uint _sp) 1536); auto => &hr [#] 9!-> hs /=.
rewrite hs hm hh d1 g3 p1 /=; have := asgeoP _ _ _ _ _ hg; smt().
qed.
