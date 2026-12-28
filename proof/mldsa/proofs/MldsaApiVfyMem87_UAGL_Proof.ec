(* The exported verification functions of ML-DSA-87: memory *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import MldsaVfySpec_UAGL_Proof MldsaVfyMem_UAGL_Proof MldsaVfy87_UAGL_Proof Mldsa87Vf_UAGL.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External
  MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof MldsaApiSign87_UAGL_Proof.

(* sig and pk for a function whose stack range is F bytes: 1456 bytes of it
   are those of _mldsa87_verify_core                                         *)
op [opaque] avgeo (sig pk z F : int) = z < 18446744073709551616 /\ 1456 <= F <= z /\ vggeo_87 sig pk (z - (F - 1456)) /\
  bA_87 + 163888 <= 18446744073709551616 /\ disjN bA_87 163888 bV_87 108800 /\ disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 pk 2592 /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F bV_87 108800 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F pk 2592.

lemma avgeoP sig pk z F : avgeo sig pk z F =>
  z < 18446744073709551616 /\ 1456 <= F <= z /\ 0 <= bA_87 /\ bA_87 + 163888 <= 18446744073709551616 /\
  0 <= bV_87 /\ bV_87 + 108800 <= 18446744073709551616 /\ disjN bA_87 163888 bV_87 108800 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= pk /\ pk + 2592 <= 18446744073709551616 /\
  disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 pk 2592 /\ disjN bV_87 108800 sig 4627 /\ disjN bV_87 108800 pk 2592 /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F bV_87 108800 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F pk 2592.
proof.
rewrite /avgeo /vggeo_87 => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13.
have := vgeoP_87 _ _ _ _ h5; have : 0 <= bA_87 by rewrite /bA_87; smt(W64.to_uint_cmp).
smt().
qed.

(* the objects of the hash functions, the objects of the verification and the
   stack change                                                              *)
op [opaque] keepV (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (bV_87, 108800); (z - F, F)].

lemma keepV_refl m z F : keepV m m z F.
proof. by rewrite /keepV. qed.

lemma outsV z F y : outs [(bA_87, 163888); (bV_87, 108800); (z - F, F)] y <=>
  !(bA_87 <= y < bA_87 + 163888) /\ !(bV_87 <= y < bV_87 + 108800) /\ !(z - F <= y < z).
proof. by rewrite /outs /=; have -> : z - F + F = z by ring. qed.

(* a byte string that the function reads                                     *)
op [opaque] inpV (p n z F : int) = inp p n z F /\ disjN bV_87 108800 p n.

lemma inpV1 p n z F : inpV p n z F => inp p n z F.
proof. by rewrite /inpV. qed.

lemma keepV_bytes m0 m z F p n : inpV p n z F => keepV m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inpV /inp /keepV => -[#] h1 h2 h3 h4 h5 h6 h7 h8; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h8 // outsV /#.
qed.

lemma inpV_pk sig pk z F : avgeo sig pk z F => inpV pk 2592 z F /\ inpV sig 4627 z F.
proof. by move=> h; have := avgeoP _ _ _ _ h; rewrite /inpV /inp; smt(). qed.

lemma ldrsw_vrc k s u : u_ldrsw (W64.of_int (vrc_87 k s u)) = W64.of_int (vrc_87 k s u).
proof. by apply ldrsw_small; rewrite /vrc_87; smt(). qed.

(* the core relative to the memory m0 before the call                        *)
phoare vcore_fr (_sig _pk _sp : W64.t) (z F : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa87Vf.f__mldsa87_verify_core :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_pk = _pk /\ UStack.v_sp = _sp /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) z F /\ to_uint _sp = z - (F - 1456) /\ keepV m0 Glob.mem z F /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u
    ==>
    res = W64.of_int (vrc_87 k s u) /\ keepV m0 Glob.mem z F /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mldsa87_verify_core _sig _pk _sp k s u m1).
auto => &hr [#] -> -> -> -> -> hs hg hz hk h1 h2 h3 /=; rewrite hs h3 /=.
have hF : 1456 <= F by have := avgeoP _ _ _ _ hg.
have [i1 i2] := inpV_pk _ _ _ _ hg.
have e1 := keepV_bytes m0 Glob.mem{hr} z F _ _ i1 hk; have e2 := keepV_bytes m0 Glob.mem{hr} z F _ _ i2 hk.
rewrite e1 e2 h1 h2 /=; split; first by rewrite hz; move: hg; rewrite /avgeo.
move=> _ rr mem safe sp' [#] -> hf -> -> /=.
move: hk; rewrite /keepV => hk x hx; have := hx; rewrite outsV => hy.
by rewrite hf 1:/outs /= 1:hz 1:/# hk.
qed.

lemma keepV_fr2 m0 m m' z F : keepV m0 m z F => fr2 m m' (bV_87 + 106560) 64 G_mu 352 => keepV m0 m' z F.
proof.
rewrite /keepV /fr2 => h1 h2 y hy; have := hy; rewrite outsV => hz.
by rewrite h2 1,2:/# h1.
qed.

phoare muV_fr (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (lh lc ld : W8.t list) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\ mu_in (to_uint _o) 64 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ to_uint _o = bV_87 + 106560 /\
    keepV m0 Glob.mem z F /\ bytes Glob.mem (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr /\
    bytes Glob.mem (to_uint _h) nh = lh /\ bytes Glob.mem (to_uint _c) nc = lc /\ bytes Glob.mem (to_uint _d) nd = ld
    ==>
    bytes Glob.mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr (lh ++ lc ++ ld)) /\
    keepV m0 Glob.mem z F /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mu_ph _o _t _h _c _d nh nc nd tr m1).
auto => &hr [#] 8!-> -> hs hG h0 h1 h2 h3 h4 ho hk h5 h6 h7 h8 /=; rewrite hs h0 h1 h2 h3 h4 h5 hG /=.
move=> mem safe [#] h9 hf -> /=; rewrite -ho h9 h6 h7 h8 /=.
by apply (keepV_fr2 m0 Glob.mem{hr}) => //; rewrite -ho.
qed.

lemma av_mu : bV_87 + 108800 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) = bV_87 + 106560.
proof. by move=> h; have h0 := W64.to_uint_cmp a__vfy_A; rewrite lea80 /Mldsa87Api_UAGL.a__vfy_mu at_of // /bV_87 /#. qed.

lemma av_tr : bV_87 + 108800 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) = bV_87 + 106496.
proof. by move=> h; have h0 := W64.to_uint_cmp a__vfy_A; rewrite lea80 /Mldsa87Api_UAGL.a__vfy_tr at_of // /bV_87 /#. qed.

(* tr = H(pk, 64) in _vfy_tr; the 75 bytes h of _dsa_ph do not change         *)
phoare vtr_fr (_o _i _sp : W64.t) (sig z F : int) (k : MLDSA87.BytesPK.t) (h : W8.t list) (m0 : global_mem_t) :
  [ USponge.f_shake256 :
    v_out = _o /\ v_outlen = W64.of_int 64 /\ v_in = _i /\ v_inlen = W64.of_int 2592 /\ UGhost.safe /\ UStack.v_sp = _sp /\
    avgeo sig (to_uint _i) z F /\ to_uint _sp = z - (F - 1456) /\ to_uint _o = bV_87 + 106496 /\ keepV m0 Glob.mem z F /\
    bytes m0 (to_uint _i) 2592 = MLDSA87.BytesPK.to_list k /\ bytes Glob.mem G_ph 75 = h
    ==>
    bytes Glob.mem (bV_87 + 106496) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_tr k) /\ keepV m0 Glob.mem z F /\
    bytes Glob.mem G_ph 75 = h /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (shake256_ph _o _i _sp 64 2592 m1).
auto => &hr [#] 5!-> hs -> hg hz ho hk h1 hh /=; rewrite hs /=.
have [#] *:= avgeoP _ _ _ _ hg.
have [i1 _] := inpV_pk _ _ _ _ hg; have e1 := keepV_bytes m0 Glob.mem{hr} z F _ _ i1 hk.
split; first by rewrite ho hz; smt().
move=> _ mem safe sp' [#] h2 hf -> -> /=.
move: h2; rewrite -!/(bytes _ _ _) => h2.
split; first by rewrite -ho h2 e1 h1 /MLDSA87.H_tr MLDSA87.Bytes64.of_listK // size_SHAKE256.
split.
+ move: hk; rewrite /keepV => hk x hx; have := hx; rewrite outsV => hy.
  by rewrite hf 1:ho 1:/# 1:hz 1:/# hk.
rewrite -hh; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hf ?ho ?hz //; smt().
qed.
