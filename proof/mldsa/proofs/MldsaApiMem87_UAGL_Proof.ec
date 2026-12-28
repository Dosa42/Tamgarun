(* The exported signing functions of ML-DSA-87: memory *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof.

(* sig, sk and rnd for a function whose stack range is F bytes: 1456 bytes of
   it are those of _mldsa87_sign_core                                        *)
op [opaque] asgeo (sig sk rn z F : int) = z < 18446744073709551616 /\ 1456 <= F <= z /\ sggeo_87 sig sk rn (z - (F - 1456)) /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F sk 4896 /\ disjN (z - F) F rn 32.

(* a byte string of n bytes that the function reads                          *)
op [opaque] inp (p n z F : int) = 0 <= n < 4294967296 /\ 0 <= p /\ p + n <= 18446744073709551616 /\
  disjN bA_87 163888 p n /\ disjN (z - F) F p n.

lemma asgeoP sig sk rn z F : asgeo sig sk rn z F =>
  z < 18446744073709551616 /\ 1456 <= F <= z /\ 0 <= bA_87 /\ bA_87 + 163888 <= 18446744073709551616 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= sk /\ sk + 4896 <= 18446744073709551616 /\
  0 <= rn /\ rn + 32 <= 18446744073709551616 /\
  disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 sk 4896 /\ disjN bA_87 163888 rn 32 /\ disjN (z - F) F bA_87 163888 /\
  disjN (z - F) F sig 4627 /\ disjN (z - F) F sk 4896 /\ disjN (z - F) F rn 32.
proof. by rewrite /asgeo /sggeo_87 /sgeo_87 => |> /#. qed.

(* what holds before the call of the signing core                            *)
lemma core_in m0 m1 sig sk rn z F k r : asgeo sig sk rn z F => frL m0 m1 [(bA_87, 163888); (z - F, F)] =>
  bytes m0 sk 4896 = MLDSA87.BytesSK.to_list k => bytes m0 rn 32 = MLDSA87.Bytes32.to_list r =>
  bytes m1 sk 4896 = MLDSA87.BytesSK.to_list k /\ bytes m1 rn 32 = MLDSA87.Bytes32.to_list r.
proof.
move=> hg fr h1 h2; have [#] *:= asgeoP _ _ _ _ _ hg.
by split; [rewrite -h1 | rewrite -h2]; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 fr //; smt().
qed.

(* and after it                                                              *)
lemma core_out m0 m1 m2 sig z F : 1456 <= F => frL m0 m1 [(bA_87, 163888); (z - F, F)] =>
  frL m1 m2 [(bA_87, 163136); (bA_87 + 163840, 48); (sig, 4627); (z - (F - 1456) - 1456, 1456)] =>
  frL m0 m2 [(bA_87, 163888); (sig, 4627); (z - F, F)].
proof. by move=> hF h1 h2 x; rewrite /outs /= => [# ] *; rewrite h2 1:/# h1 /#. qed.

lemma ldrsw0 : u_ldrsw W64.zero = W64.zero.
proof. by rewrite ldrsw_small. qed.

op [opaque] keepA (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (z - F, F)].

lemma keepA_refl m z F : keepA m m z F.
proof. by rewrite /keepA. qed.

lemma keepA_bytes m0 m z F p n : inp p n z F => keepA m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inp /keepA => -[#] h1 h2 h3 h4 h5 h6 h7; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h7 // /outs /= /#.
qed.

phoare core_fr (_sig _sk _rn _sp : W64.t) (z F : int) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Sign.f__mldsa87_sign_core :
    v_sig = _sig /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) z F /\ to_uint _sp = z - (F - 1456) /\ keepA m0 Glob.mem z F /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes Glob.mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\ gres_87 k u r 9362 = Some s
    ==>
    res = W64.zero /\ bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    (forall x, wreg bA_87 x => Glob.mem.[x] = W8.zero) /\
    frL m0 Glob.mem [(bA_87, 163888); (to_uint _sig, 4627); (z - F, F)] /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mldsa87_sign_core _sig _sk _rn _sp k u r s m1).
auto => &hr [#] -> -> -> -> -> hs hg hz hk h1 h2 h3 h4 /=; rewrite hs h3 h4 /=.
have hF : 1456 <= F by have := asgeoP _ _ _ _ _ hg.
have [e1 e2] := core_in m0 Glob.mem{hr} _ _ _ z F k r hg _ h1 h2; first by move: hk; rewrite /keepA.
rewrite e1 e2 /=; split; first by rewrite hz; move: hg; rewrite /asgeo.
move=> _ rr mem safe sp' [#] -> h5 h6 hf -> -> /=; rewrite h5 /=; split; first by apply h6.
by apply (core_out m0 Glob.mem{hr} mem (to_uint _sig) z F hF); [move: hk; rewrite /keepA | move: hf; rewrite hz].
qed.

lemma outsA z F y : outs [(bA_87, 163888); (z - F, F)] y <=> !(bA_87 <= y < bA_87 + 163888) /\ !(z - F <= y < z).
proof.
by rewrite /outs /=; have -> : z - F + F = z by ring.
qed.

lemma keepA_fr2 m0 m m' z F : keepA m0 m z F => fr2 m m' (bA_87 + 160768) 64 G_mu 352 => keepA m0 m' z F.
proof. rewrite /keepA /fr2 => h1 h2 y hy; have := hy; rewrite outsA => hz.
by rewrite h2 1,2:/# h1. qed.

(* mu for texts given by their bytes in the memory before the call           *)
phoare mu_fr (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (lh lc ld : W8.t list) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ to_uint _o = bA_87 + 160768 /\
    keepA m0 Glob.mem z F /\ bytes Glob.mem (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr /\
    bytes Glob.mem (to_uint _h) nh = lh /\ bytes Glob.mem (to_uint _c) nc = lc /\ bytes Glob.mem (to_uint _d) nd = ld
    ==>
    bytes Glob.mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr (lh ++ lc ++ ld)) /\
    keepA m0 Glob.mem z F /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mu_ph _o _t _h _c _d nh nc nd tr m1).
auto => &hr [#] 8!-> -> hs hG h1 h2 h3 h4 ho hk h5 h6 h7 h8 /=; rewrite hs h1 h2 h3 h4 h5 hG /=.
split; first by rewrite ho /mu_in; smt().
move=> _ mem safe [#] h9 hf -> /=; rewrite -ho h9 h6 h7 h8 /=.
by apply (keepA_fr2 m0 Glob.mem{hr}) => //; rewrite -ho.
qed.

(* the two bytes of _dsa_hdr                                                 *)
abbrev G_hd = bA_87 + 163704.

lemma at_hdr i : bA_87 + 163888 <= 18446744073709551616 => 0 <= i < 8 => u_addr8 a__dsa_hdr (W64.of_int i) = G_hd + i.
proof.
move=> h hi; have h0 := W64.to_uint_cmp a__sign_A; have e : to_uint a__dsa_hdr = G_hd by rewrite /a__dsa_hdr at_of // /bA_87 /#.
by rewrite addr8 e of_uintK pmod_small /bA_87 /#.
qed.

lemma at_hdr0 : bA_87 + 163888 <= 18446744073709551616 => to_uint (u_lea8 a__dsa_hdr (W64.of_int 0)) = G_hd.
proof. by move=> h; have := at_hdr 0 h _. qed.

lemma at_smu : bA_87 + 163888 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) = bA_87 + 160768.
proof. by move=> h; have h0 := W64.to_uint_cmp a__sign_A; rewrite lea80 /Mldsa87Api_UAGL.a__sign_mu at_of // /bA_87 /#. qed.

lemma at_skt (p : W64.t) : to_uint p + 4896 <= 18446744073709551616 => to_uint (u_lea8 p (W64.of_int 64)) = to_uint p + 64.
proof. by move=> h; rewrite /u_lea8 at_of //; smt(W64.to_uint_cmp). qed.

lemma hdr_st m0 m z F (a b : W8.t) : bA_87 + 163888 <= 18446744073709551616 => keepA m0 m z F =>
  keepA m0 (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) z F /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) G_hd 2 = [a; b].
proof.
move=> h hk; have e0 := at_hdr 0 h _; first by done.
have e1 := at_hdr 1 h _; first by done.
rewrite e0 e1 /=; split.
+ move: hk; rewrite /keepA => hk y hy; have := hy; rewrite outsA => hz.
  by rewrite /storeW8 !get_setE ifF 1:/# ifF 1:/# hk.
by rewrite /bytes mkseq2 /= /bat /loadW8 /storeW8 !get_setE /= ifF 1:/#.
qed.

lemma inp_mu p n z F : inp p n z F => mu_in p n /\ mu_in p 0.
proof. by rewrite /inp /mu_in => -[#] h1 h2 h3 h4 h5 h6; smt(). qed.

lemma inp0 p n z F : inp p n z F => 0 <= n < 4294967296.
proof. by rewrite /inp. qed.

(* the memory before the call of mu: tr in the secret key and the header     *)
lemma mu_sk m0 m (_sk : W64.t) sig rn z F k : asgeo sig (to_uint _sk) rn z F => keepA m0 m z F =>
  bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k =>
  bA_87 + 163888 <= 18446744073709551616 /\ mu_in (to_uint (u_lea8 _sk (W64.of_int 64))) 64 /\
  bytes m (to_uint (u_lea8 _sk (W64.of_int 64))) 64 = MLDSA87.Bytes64.to_list (skD_87 k).`3 /\
  to_uint (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) = bA_87 + 160768.
proof.
move=> hg hk h; have [#] g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 := asgeoP _ _ _ _ _ hg.
rewrite at_skt // at_smu //=; split => //; split; first by rewrite /mu_in; smt().
rewrite -(tr_87 _ _ _ h); apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8; move: hk; rewrite /keepA => -> //.
by rewrite outsA; smt().
qed.

lemma mu_hdr m0 m z F (a b : W8.t) : bA_87 + 163888 <= 18446744073709551616 => keepA m0 m z F =>
  mu_in (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 /\
  keepA m0 (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) z F /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b)
    (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 = [a; b].
proof. by move=> h hk; have [h1 h2] := hdr_st m0 m z F a b h hk; rewrite at_hdr0 // h1 h2 /= /mu_in /#. qed.

(* the stack pointer in a function with a frame of f bytes                   *)
lemma sp_sub (s : W64.t) f : 0 <= f <= to_uint s =>
  to_uint (u_sub s (W64.of_int f)) = to_uint s - f /\ u_add (u_sub s (W64.of_int f)) (W64.of_int f) = s.
proof.
move=> h; have /= h0 := W64.to_uint_cmp s; split; last by rewrite /u_add /u_sub; ring.
have e : to_uint (W64.of_int f) = f by rewrite of_uintK /= pmod_small /#.
by rewrite /u_sub to_uintB ?uleE e /#.
qed.

lemma and32 (x : W64.t) : u_and x (W64.of_int 4294967295) = W64.of_int (to_uint x %% 4294967296).
proof. by rewrite /u_and (_ : 4294967295 = 2 ^ 32 - 1) // W64.and_mod. qed.

lemma bytes0 m p : bytes m p 0 = [].
proof. by rewrite /bytes mkseq0. qed.

lemma t8c n : 0 <= n < 256 => u_trunc8 (W64.of_int n) = W8.of_int n.
proof. by move=> h; rewrite /u_trunc8 of_uintK pmod_small /#. qed.
