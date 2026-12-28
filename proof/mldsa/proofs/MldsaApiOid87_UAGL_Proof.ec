(* OID || SHA512(M) in the memory object _dsa_ph *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof.

(* the table sha512_K, 648 bytes: disjoint from the other objects and from the stack *)
op [opaque] hgeo (z F : int) = pK + 648 <= 18446744073709551616 /\ disjN pK 648 bA_87 163888 /\ disjN (z - F) F pK 648.

op [opaque] keepH (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (z - F, F); (pK, 648)].

abbrev G_st = bA_87 + 163488.
abbrev G_ph = bA_87 + 163712.

lemma at_phst : bA_87 + 163888 <= 18446744073709551616 => to_uint a__dsa_ph_st = G_st.
proof. by move=> h; have h0 := W64.to_uint_cmp a__sign_A; rewrite /a__dsa_ph_st at_of // /bA_87 /#. qed.

lemma at_ph : bA_87 + 163888 <= 18446744073709551616 => to_uint a__dsa_ph = G_ph.
proof. by move=> h; have h0 := W64.to_uint_cmp a__sign_A; rewrite /a__dsa_ph at_of // /bA_87 /#. qed.

lemma at_phi i : bA_87 + 163888 <= 18446744073709551616 => 0 <= i < 128 => u_addr8 a__dsa_ph (W64.of_int i) = G_ph + i.
proof.
move=> h hi; have h0 := W64.to_uint_cmp a__sign_A; have e := at_ph h.
by rewrite addr8 e of_uintK pmod_small /bA_87 /#.
qed.

lemma oidE : oid_sha512 = map W8.of_int [6; 9; 96; 134; 72; 1; 101; 3; 4; 2; 3].
proof. by rewrite /oid_sha512 /be_bytes /mkseq -iotaredE. qed.

(* the 11 stores                                                              *)
op stos (m : global_mem_t) (p : int) (l : W8.t list) : global_mem_t =
  with l = []     => m
  with l = b :: q => stos (storeW8 m p b) (p + 1) q.

lemma stos_get l m p x : (stos m p l).[x] = if p <= x < p + size l then nth witness l (x - p) else m.[x].
proof.
elim: l m p => [| b q ih] m p /=; first by rewrite ifF /#.
have h0 := size_ge0 q; rewrite ih /storeW8 get_setE; smt().
qed.

lemma stos_bytes l m p : bytes (stos m p l) p (size l) = l.
proof.
apply (eq_from_nth witness); rewrite /bytes size_mkseq; first by smt(size_ge0).
by move=> i hi; rewrite nth_mkseq 1:/# /= /bat /loadW8 stos_get /#.
qed.

hoare final_h1 (_s _o _sp : W64.t) (_L : W8.t list) (_m : global_mem_t) :
  USha512.f_sha512_final :
    v_st = _s /\ v_out = _o /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\
    size _L < 18446744073709551616 /\ fgeo (to_uint _s) (to_uint _o) (to_uint _sp) 352 /\ sha_st _m (to_uint _s) _L
    ==>
    bytes Glob.mem (to_uint _o) 64 = SHA512 _L /\ fr3 _m Glob.mem (to_uint _s) 216 (to_uint _o) 64 (to_uint _sp - 352) 352 /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
case @[ambient]: (size _L < 18446744073709551616 /\ fgeo (to_uint _s) (to_uint _o) (to_uint _sp) 352 /\ sha_st _m (to_uint _s) _L).
+ by move=> [h1 [h2 h3]]; conseq (final_h0 _s _o _sp _L _m h1 h2 h3).
by move=> h; exfalso => /#.
qed.

hoare oidph_h (_m _sp : W64.t) (n : int) (m0 : global_mem_t) (z F : int) :
  UMldsa87Api.f__mldsa87_sha512_oidph :
    v_m = _m /\ v_mlen = W64.of_int n /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    inp (to_uint _m) n z F /\ hgeo z F /\ disjN pK 648 (to_uint _m) n /\ disjN (z - F) F bA_87 163888 /\
    bA_87 + 163888 <= 18446744073709551616 /\ 0 <= F <= z /\ z < 18446744073709551616 /\ z - F + 384 <= to_uint _sp <= z
    ==>
    bytes Glob.mem G_ph 75 = ph_sha512 (bytes m0 (to_uint _m) n) /\ keepH m0 Glob.mem z F /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
case @[ambient]: (inp (to_uint _m) n z F /\ hgeo z F /\ disjN pK 648 (to_uint _m) n /\ disjN (z - F) F bA_87 163888 /\
    bA_87 + 163888 <= 18446744073709551616 /\ 0 <= F <= z /\ z < 18446744073709551616 /\ z - F + 384 <= to_uint _sp <= z); last first.
+ by move=> h; exfalso => /#.
rewrite /inp /hgeo => [#] i1 i2 i3 i4 i5 i6 k1 k2 k3 d1 d2 g1 g2 g3 g4 g5 g6.
have es := at_phst g1; have ep := at_ph g1; have [p1 p2] := sp_sub _sp 32 _; first by smt().
have h0 : 0 <= bA_87 by smt(W64.to_uint_cmp).
proc.
pose fp := u_sub _sp (W64.of_int 32); pose mO := stos m0 G_ph oid_sha512; pose M := bytes m0 (to_uint _m) n.
have hM : size M = n by rewrite /M size_bytes.
have so : size oid_sha512 = 11 by rewrite oidE.
have kO : forall x, mO.[x] = if G_ph <= x < G_ph + 11 then nth witness oid_sha512 (x - G_ph) else m0.[x] by move=> x; rewrite /mO stos_get so.
seq 24 : (v_m = _m /\ v_mlen = W64.of_int n /\ v_fp = fp /\ UStack.v_sp = fp /\ Glob.mem = mO /\ UGhost.safe).
+ auto => &hr [#] 5!-> /=; rewrite /mO oidE /= !(at_phi _ g1) //= !t8c //=.
seq 1 : (v_m = _m /\ v_mlen = W64.of_int n /\ v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\ sha_st Glob.mem G_st [] /\
    fr2 mO Glob.mem pK 648 G_st 216).
+ call (init_h a__dsa_ph_st mO); auto => &hr [#] 5!-> hs; rewrite hs es k1 /=.
  split; first by smt().
  by move=> _ mem safe [#].
seq 1 : (v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\ sha_st Glob.mem G_st M /\ fr2 mO Glob.mem pK 648 G_st 216).
+ exists* Glob.mem; elim* => m1; call (update_h a__dsa_ph_st _m fp n [] m1); auto => &hr [#] 3!-> hp hq hs h1 h2.
  rewrite hp hq hs es h1 /=; split; first by rewrite /M; smt().
  move=> _ mem safe sp' [#] h3 h4 -> -> /=; split; last by move=> x hx1 hx2; rewrite h4 // h2.
  have -> : M = bytes Glob.mem{hr} (to_uint _m) n; last by apply h3.
  by apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 h2 1,2:/# kO ifF /#.
exists* Glob.mem; elim* => m2; wp; call (final_h1 a__dsa_ph_st (u_lea8 a__dsa_ph (W64.of_int 11)) fp M m2); auto => &hr [#] -> -> -> hs h1 h2.
have eo : to_uint (u_lea8 a__dsa_ph (W64.of_int 11)) = G_ph + 11 by rewrite lea8_at ?ep //= /bA_87 /#.
rewrite hs es eo p1 p2 h1 /=; split; first by rewrite /fgeo hM; smt().
move=> _ mem safe sp' [#] h3 h4 _ -> /=; split; last first.
+ rewrite /keepH => x; rewrite /outs /= => -[# x1 x2 x3]; rewrite h4 1..3:/# h2 1,2:/# kO ifF /#.
rewrite /ph_sha512 -/M (bytes_cat _ _ 11 64) //= h3; congr.
rewrite -{1}(stos_bytes oid_sha512 m0 G_ph) so; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h4 1..3:/# h2 1,2:/#.
qed.

phoare oidph_ll (n : int) :
  [ UMldsa87Api.f__mldsa87_sha512_oidph : v_mlen = W64.of_int n /\ 0 <= n < 9223372036854775808 ==> true ] = 1%r.
proof. by proc; wp; call final_ll; wp; call (update_ll n); call init_ll; auto. qed.

phoare oidph_ph (_m _sp : W64.t) (n : int) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_sha512_oidph :
    v_m = _m /\ v_mlen = W64.of_int n /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    inp (to_uint _m) n z F /\ hgeo z F /\ disjN pK 648 (to_uint _m) n /\ disjN (z - F) F bA_87 163888 /\
    bA_87 + 163888 <= 18446744073709551616 /\ 0 <= F <= z /\ z < 18446744073709551616 /\ z - F + 384 <= to_uint _sp <= z
    ==>
    bytes Glob.mem G_ph 75 = ph_sha512 (bytes m0 (to_uint _m) n) /\ keepH m0 Glob.mem z F /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (oidph_ll n) (oidph_h _m _sp n m0 z F) => // &hr hp.
have h1 : inp (to_uint _m) n z F by move: hp => [#].
have h2 := inp0 _ _ _ _ h1; move: hp => [#] *; do ! split => //; smt().
qed.
