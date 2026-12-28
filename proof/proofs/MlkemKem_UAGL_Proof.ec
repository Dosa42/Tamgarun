(*
UAGL ─ MlkemKem_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The ML-KEM functions against ML-KEM of FIPS 203 (Spec/MLKEM.ec), for a
   parameter set VL.VM.

   check_pk_ph            mlkem_check_pk = 0 if check_ek, -1 otherwise
   check_sk_ph            mlkem_check_sk = 0 if check_dk, -1 otherwise
   keypair_internal_spec  mlkem_keypair_internal ~ MLKEM.keygen_internal
   enc_internal_spec      mlkem_enc_internal     ~ MLKEM.encaps_derand
   dec_internal_spec      mlkem_dec_internal     ~ MLKEM.decaps                  *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32 Array33 Array256 Array384.
from CryptoSpecs require import Keccak1600_Spec.
require import NttTree.
from Spec require import GFq Rq NttRing Compress Serialization Symmetric Sampling SamplingCBD.
(*---*) import Zq Serialization.
require import UAGL_Sem Mlkem_UAGL MlkemGen_UAGL Sponge_UAGL MlkemKem_UAGL.
require import MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof.
require import MlkemMul_UAGL_Proof MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof MlkemCompress_UAGL_Proof.
require import MlkemVecSpec_UAGL_Proof MlkemCbd_UAGL_Proof Sponge_UAGL_Proof MlkemSample_UAGL_Proof.
require import MlkemKpke_UAGL_Proof.
require import MlkemKpkeEnc_UAGL_Proof MlkemVerify_UAGL_Proof.

abstract theory KemLink.

clone include KpkeEncLink.
import VL VL.VM VL.VM.PolyVec VL.VM.PolyMat.

(* dk = s^ || ek || H(ek) || z at p                                          *)
op skof (m : global_mem_t) (p : int) : secretkey =
  (bytesv m p, pkof m (p + 384 * kvec), bytes32 m (p + (768 * kvec + 32)), bytes32 m (p + (768 * kvec + 64))).

(* ------------------------------------------------------------------------- *)
(* Byte lists                                                                 *)

lemma bytesv_list m p : BytesPKVec.to_list (bytesv m p) = mbytes m p (384 * kvec).
proof. by rewrite /to_list; apply eq_in_mkseq => i hi /=; rewrite BytesPKVec.initiE. qed.

lemma bytes32_list m p : Array32.to_list (bytes32 m p) = mbytes m p 32.
proof. by rewrite /to_list; apply eq_in_mkseq => i hi /=; rewrite /bytes32 Array32.initiE. qed.

lemma bytes32_of m p l : mbytes m p 32 = l => bytes32 m p = Array32.of_list W8.zero l.
proof. by move=> <-; rewrite -bytes32_list Array32.to_listK. qed.

lemma bytesv_eq m p m' p' : (mbytes m p (384 * kvec) = mbytes m' p' (384 * kvec)) <=>
  (bytesv m p = bytesv m' p').
proof.
rewrite -!bytesv_list; split => [h | -> //].
by rewrite -(BytesPKVec.to_listK W8.zero (bytesv m p)) h BytesPKVec.to_listK.
qed.

lemma bytes32_eq m p m' p' : (mbytes m p 32 = mbytes m' p' 32) <=> (bytes32 m p = bytes32 m' p').
proof.
rewrite -!bytes32_list; split => [h | -> //].
by rewrite -(Array32.to_listK W8.zero (bytes32 m p)) h Array32.to_listK.
qed.

lemma pk_list m p :
  to_list (pkof m p).`1 ++ to_list (pkof m p).`2 = mbytes m p (384 * kvec + 32).
proof. by rewrite /pkof /= bytesv_list bytes32_list mbytes_add //; smt(kvec_rng). qed.

lemma ct_list m p :
  to_list (ctof m p).`1 ++ to_list (ctof m p).`2 = mbytes m p (32 * du * kvec + 32 * dv).
proof. by rewrite /ctof /= bytesu_list bytesd_list mbytes_add //; smt(cl_rng). qed.

lemma ctof_eq m p m' p' :
  (mbytes m p (32 * du * kvec + 32 * dv) = mbytes m' p' (32 * du * kvec + 32 * dv)) <=>
    (ctof m p = ctof m' p').
proof.
have hc := cl_rng; rewrite !mbytes_add 1..4:/# eqseq_cat ?size_mkseq // /ctof /= -!bytesu_list -!bytesd_list.
split => [[h1 h2] | [-> ->] //].
rewrite -(BytesCtVec.to_listK W8.zero (bytesu m p)) h1 BytesCtVec.to_listK.
by rewrite -(BytesPoly.to_listK W8.zero (bytesd m _)) h2 BytesPoly.to_listK.
qed.

lemma pk_ext m m' p :
  (forall x, p <= x < p + (384 * kvec + 32) => m'.[x] = m.[x]) => pkof m' p = pkof m p.
proof.
move=> h; have hk := kvec_rng; rewrite /pkof (bytesv_ext m m' p); first by move=> x hx; apply h => /#.
by rewrite (bytes32_ext m m' (p + 384 * kvec)) // => x hx; apply h => /#.
qed.

lemma ct_ext m m' p :
  (forall x, p <= x < p + (32 * du * kvec + 32 * dv) => m'.[x] = m.[x]) => ctof m' p = ctof m p.
proof.
move=> h; apply ctof_eq; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 h /#.
qed.

lemma mbytes_eqx m m' p p' n :
  (forall i, 0 <= i < n => m'.[p' + i] = m.[p + i]) => mbytes m' p' n = mbytes m p n.
proof. by move=> h; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 h. qed.

lemma m1_eq : W64.of_int 18446744073709551615 = W64.of_int (-1).
proof. by apply W64.to_uint_eq; rewrite !W64.of_uintK. qed.

lemma nez_one : u_nez W64.one.
proof.
rewrite /u_nez; apply/negP => h; have := congr1 W64.to_uint _ _ h.
by rewrite W64.to_uint1 W64.to_uint0.
qed.

(* the values decoded from 12 bits are below 4096                            *)
hoare decode_w (r a : int) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_frombytes :
    to_uint v_r = r /\ to_uint v_a = a /\ v_k = W64.of_int kvec /\ Glob.mem = m /\ UGhost.safe /\
    r + 1024 * kvec <= W64.modulus /\ a + 384 * kvec <= W64.modulus /\
    disjN r (1024 * kvec) a (384 * kvec)
    ==> pv Glob.mem r = ofipolyvec (decode12_vec (bytesv m a)) /\
        (forall j, 0 <= j < kvec => rng2q (vec_at Glob.mem r j)) /\
        frameN m Glob.mem r (1024 * kvec) /\ UGhost.safe.
proof.
exists* v_r, v_a, v_k; elim* => r0 a0 k; conseq (polyvec_frombytes_sh r0 a0 k m).
+ by move=> &hr />; smt(kv_int).
move=> &hr /> _ hs hr ha hd mem safe _ h _ _ _ j h0 h1 i hi; rewrite h //.
have hn: 0 <= 256 * j + i < 256 * kvec by smt().
rewrite /decode12_vec IPVec.get_of_list // dec12_nth 1:/#.
+ by rewrite BytesPKVec.size_to_list /#.
by have := dc12_bnd (nth W8.zero (BytesPKVec.to_list (bytesv Glob.mem{hr} (to_uint v_a{hr})))) (256 * j + i);
  smt().
qed.

hoare encode_w (r a : int) (V : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_tobytes :
    to_uint v_r = r /\ to_uint v_a = a /\ v_k = W64.of_int kvec /\ Glob.mem = m /\ UGhost.safe /\
    r + 384 * kvec <= W64.modulus /\ a + 1024 * kvec <= W64.modulus /\
    disjN r (384 * kvec) a (1024 * kvec) /\ pv m a = V /\ (forall j, 0 <= j < kvec => rng2q (vec_at m a j))
    ==> bytesv Glob.mem r = encode12_vec (toipolyvec V) /\
        frameN m Glob.mem r (384 * kvec) /\ UGhost.safe.
proof.
exists* v_r, v_a, v_k; elim* => r0 a0 k; conseq (polyvec_tobytes_spec r0 a0 k m).
+ by move=> &hr />; smt(kv_int).
by move=> &hr />.
qed.

op rc (b : bool) : W64.t = if b then W64.zero else W64.of_int (-1).

(* ------------------------------------------------------------------------- *)
(* mlkem_check_pk: frame [S - 5680, S)                                        *)

hoare check_pk_h (_pk _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_check_pk :
    v_pk = _pk /\ v_k = W64.of_int kvec /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5680 <= to_uint _sp /\ to_uint _pk + (384 * kvec + 32) <= W64.modulus /\
    disjN (to_uint _sp - 5680) 5680 (to_uint _pk) (384 * kvec + 32)
    ==>
    res = rc (check_ek (pkof _m (to_uint _pk))) /\
    frameN _m Glob.mem (to_uint _sp - 5680) 5680 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 5680).
pose tv := bytesv _m (to_uint _pk); pose th := ofipolyvec (decode12_vec tv).
seq 9 : (v_pk = _pk /\ v_k = W64.of_int kvec /\ UGhost.safe /\ v_fp = F /\ 5680 <= S /\
         to_uint _pk + (384 * kvec + 32) <= W64.modulus /\
         disjN (S - 5680) 5680 (to_uint _pk) (384 * kvec + 32) /\
         pv Glob.mem (S - 5680 + 32) = th /\
         (forall j, 0 <= j < kvec => rng2q (vec_at Glob.mem (S - 5680 + 32) j)) /\
         frameN _m Glob.mem (S - 5680) 5680).
+ seq 6 : (v_pk = _pk /\ v_k = W64.of_int kvec /\ UGhost.safe /\ v_fp = F /\ 5680 <= S /\
         to_uint _pk + (384 * kvec + 32) <= W64.modulus /\
         disjN (S - 5680) 5680 (to_uint _pk) (384 * kvec + 32) /\
         frameN _m Glob.mem (S - 5680) 5680).
  + auto => &hr [#] -> -> -> -> -> hS hp hd; rewrite /= hS hd hp /=.
    rewrite (frame_o _sp 5680 32) 1,2:/# (frame_o _sp 5680 4128) 1,2:/#; split; first by smt().
    by do 2! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
  wp; exists* Glob.mem; elim* => m2; call (decode_w (S - 5680 + 32) (to_uint _pk) m2).
  auto => &hr [#] <- -> -> -> -> hS hp hd hfr; have hk := kvec_rng; have /= h0 := W64.to_uint_cmp _sp.
  have esb: bytesv m2 (to_uint _pk) = tv by apply (bv_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); move: hd;
    rewrite /disjN /#.
  rewrite /= (loc32 _sp 5680 32) 1,2:/# kv_int hS hp hd /=; split; first by move: hd; rewrite /disjN; smt().
  move=> _ mem safe [#] h hr2 hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite /th -esb h /=.
  by split; [exact hr2 | apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#].
seq 3 : (v_pk = _pk /\ v_k = W64.of_int kvec /\ UGhost.safe /\ v_fp = F /\ 5680 <= S /\
         to_uint _pk + (384 * kvec + 32) <= W64.modulus /\
         disjN (S - 5680) 5680 (to_uint _pk) (384 * kvec + 32) /\
         bytesv Glob.mem (S - 5680 + 4128) = encode12_vec (toipolyvec th) /\
         frameN _m Glob.mem (S - 5680) 5680).
+ wp; exists* Glob.mem; elim* => m2; call (encode_w (S - 5680 + 4128) (S - 5680 + 32) th m2).
  auto => &hr [#] <- -> -> -> -> hS hp hd hv hr2 hfr; have hk := kvec_rng; have /= h0 := W64.to_uint_cmp _sp.
  rewrite /= (loc8 _sp 5680 4128) 1,2:/# (loc32 _sp 5680 32) 1,2:/# kv_int hS hp hd hv /=; split;
    first by rewrite /disjN; smt().
  move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
wp; exists* Glob.mem; elim* => m2; call (verify_h (S - 5680 + 4128) (to_uint _pk) (384 * kvec) m2).
auto => &hr [#] <- -> -> -> -> hS hp hd hb hfr; have hk := kvec_rng; have /= h0 := W64.to_uint_cmp _sp.
have e3: to_uint (W64.of_int (384 * kvec)) = 384 * kvec by rewrite to_uint_small //= /#.
rewrite /= mul_cc e3 (loc8 _sp 5680 4128) 1,2:/# kv_int /=; split; first by smt().
have esb: bytesv m2 (to_uint _pk) = tv by apply (bv_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); move: hd;
  rewrite /disjN /#.
have ec: (mbytes m2 (S - 1552) (384 * kvec) = mbytes m2 (to_uint _pk) (384 * kvec)) =
  check_ek (pkof _m (to_uint _pk)).
+ by rewrite eq_iff bytesv_eq hb esb /check_ek /pkof.
move=> _ r safe [#] -> ->; rewrite frame_back ec /rc.
rewrite m1_eq; case: (check_ek (pkof _m (to_uint _pk))) => _ /=; first by rewrite /u_nez.
by rewrite nez_one.
qed.

lemma check_pk_ll : islossless UMlkemKem.f_mlkem_check_pk.
proof. by proc; wp; call verify_ll; wp; call polyvec_tobytes_ll; wp; call polyvec_frombytes_ll; auto. qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_check_sk: frame [S - 112, S), mlkem_sha3_256 below it                *)

lemma hpk_of m p l :
  l = SHA3_256 (mbytes m p (384 * kvec + 32)) => Array32.of_list W8.zero l = H_pk (pkof m p).
proof. by move=> ->; rewrite /H_pk pk_list. qed.

lemma vo_int : to_uint (W64.of_int (384 * kvec)) = 384 * kvec.
proof. by rewrite to_uint_small //=; smt(kvec_rng). qed.

lemma pl_int : to_uint (W64.of_int (384 * kvec + 32)) = 384 * kvec + 32.
proof. by rewrite to_uint_small //=; smt(kvec_rng). qed.

hoare check_sk_h (_sk _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_check_sk :
    v_sk = _sk /\ v_k = W64.of_int kvec /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    608 <= to_uint _sp /\ to_uint _sk + (768 * kvec + 96) <= W64.modulus /\
    disjN (to_uint _sp - 608) 608 (to_uint _sk) (768 * kvec + 96)
    ==>
    res = rc (check_dk (skof _m (to_uint _sk))) /\
    frameN _m Glob.mem (to_uint _sp - 608) 608 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 112).
seq 18 : (UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ v_k = W64.of_int kvec /\ 608 <= S /\
          to_uint _sk + (768 * kvec + 96) <= W64.modulus /\
          disjN (S - 608) 608 (to_uint _sk) (768 * kvec + 96) /\
          to_uint v_pe = to_uint _sk + 384 * kvec /\ v_pklen = W64.of_int (384 * kvec + 32) /\
          to_uint v_ph = to_uint _sk + (768 * kvec + 32) /\ o_ph = 768 * kvec + 32 /\
          frameN _m Glob.mem (S - 608) 608).
+ auto => &hr [#] -> -> -> -> -> hS hp hd /=; have hk := kvec_rng; have /= h0 := W64.to_uint_cmp _sp.
  have e: 384 * kvec + (384 * kvec + 32) = 768 * kvec + 32 by ring.
  have eh: to_uint (W64.of_int (768 * kvec + 32)) = 768 * kvec + 32 by rewrite to_uint_small //= /#.
  rewrite !mul_cc !add_cc e pl_int vo_int eh kv_int (frame_o _sp 112 64) 1,2:/# hS hp hd /=.
  rewrite !lea8_at 1..4:/# /=; split; first by smt().
  by do 2! (split; first by done); apply fr_zero; [smt() | smt() | smt() | apply fr_refl].
seq 1 : (UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ v_k = W64.of_int kvec /\ 608 <= S /\
         to_uint _sk + (768 * kvec + 96) <= W64.modulus /\
         disjN (S - 608) 608 (to_uint _sk) (768 * kvec + 96) /\
         to_uint v_ph = to_uint _sk + (768 * kvec + 32) /\ o_ph = 768 * kvec + 32 /\
         bytes32 Glob.mem (S - 112 + 64) = H_pk (pkof _m (to_uint _sk + 384 * kvec)) /\
         frameN _m Glob.mem (S - 608) 608).
+ exists* Glob.mem, v_pe; elim* => m2 pe.
  call (sha3_256_h (u_lea8 (u_frame F 64) W64.zero) pe F (384 * kvec + 32) m2).
  auto => &hr [#] <- <- -> -> -> -> hS hp hd epe -> eph -> hfr; have hk := kvec_rng;
    have /= h0 := W64.to_uint_cmp _sp.
  rewrite /= (loc8 _sp 112 64) 1,2:/# (subc _sp 112) 1:/# epe hS hp hd eph /=; split; first by move: hd;
    rewrite /disjN; smt().
  move=> _ mem safe st [#] h hf2 -> -> /=.
  have hf: frameN _m mem (S - 608) 608 by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf2) => /#.
  split; last by exact hf.
  rewrite (bytes32_of _ _ _ h); apply hpk_of; congr.
  by apply mbytes_eqx => i hi; apply hfr; move: hd; rewrite /disjN /#.
wp; exists* Glob.mem; elim* => m2; call (verify_h (S - 112 + 64) (to_uint _sk + (768 * kvec + 32)) 32 m2).
auto => &hr [#] <- -> _ -> -> hS hp hd eph -> hb hfr; have hk := kvec_rng; have /= h0 := W64.to_uint_cmp _sp.
rewrite /= (loc8 _sp 112 64) 1,2:/# eph kv_int /=; split; first by smt().
have ec: (mbytes m2 (S - 48) 32 = mbytes m2 (to_uint _sk + (768 * kvec + 32)) 32) =
  check_dk (skof _m (to_uint _sk)).
+ rewrite eq_iff bytes32_eq hb /check_dk /skof /=.
  by rewrite (bytes32_ext _m m2) // => x hx; apply hfr; move: hd; rewrite /disjN /#.
move=> _ r safe [#] -> ->; rewrite frame_back ec /rc.
by case: (check_dk (skof _m (to_uint _sk))) => _ /=; [rewrite /u_nez | rewrite nez_one].
qed.

phoare sha3_256_len (_l : int) :
  [ USponge.f_mlkem_sha3_256 : v_len = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true ] = 1%r.
proof. by proc; wp; call (sha3_core_ll 136 _l); auto => />; rewrite /rate_ok. qed.

phoare check_sk_ll : [ UMlkemKem.f_mlkem_check_sk : v_k = W64.of_int kvec ==> true ] = 1%r.
proof.
proc; wp; call verify_ll; wp; call (sha3_256_len (384 * kvec + 32)); auto => &hr -> /=.
by have hk := kvec_rng; rewrite mul_cc add_cc /= /#.
qed.


(* ------------------------------------------------------------------------- *)
(* Copies and transport of byte strings                                       *)

lemma pkof_eq m p m' p' :
  (mbytes m p (384 * kvec + 32) = mbytes m' p' (384 * kvec + 32)) <=> (pkof m p = pkof m' p').
proof.
have hk := kvec_rng; rewrite !mbytes_add 1..4:/# eqseq_cat ?size_mkseq // /pkof /=.
by rewrite bytesv_eq bytes32_eq.
qed.

lemma cpy_list m d s n : 0 <= n => disjN d n s n => mbytes (u_memcpy m d s n) d n = mbytes m s n.
proof.
move=> hn hd; apply mbytes_eqx => i hi; rewrite memcpy_get // ifT 1:/#.
by congr; ring.
qed.

lemma cpy_fr m d s n : 0 <= n => disjN d n s n => frameN m (u_memcpy m d s n) d n.
proof. by move=> hn hd; apply fr_memcpy => //; apply fr_refl. qed.

lemma set_fr m d v n : 0 <= n => frameN m (u_memset m d v n) d n.
proof. by move=> hn; apply fr_memset => //; apply fr_refl. qed.

lemma pk_out m m' p a n b l :
  fr2 m m' a n b l => (p + (384 * kvec + 32) <= a \/ a + n <= p) =>
    (p + (384 * kvec + 32) <= b \/ b + l <= p) =>
  pkof m' p = pkof m p.
proof. by move=> hf h1 h2; apply pk_ext => x hx; apply hf => /#. qed.

lemma ct_out m m' p a n b l :
  fr2 m m' a n b l => (p + (32 * du * kvec + 32 * dv) <= a \/ a + n <= p) =>
  (p + (32 * du * kvec + 32 * dv) <= b \/ b + l <= p) => ctof m' p = ctof m p.
proof. by move=> hf h1 h2; apply ct_ext => x hx; apply hf => /#. qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_keypair_internal: frame [S - 112, S)                                  *)

op [opaque] kkgeo (pk sk c S : int) =
     29760 <= S < W64.modulus /\ pk + (384 * kvec + 32) <= W64.modulus /\
     sk + (768 * kvec + 96) <= W64.modulus
  /\ c + 64 <= W64.modulus
  /\ disjN (S - 29760) 29760 pk (384 * kvec + 32) /\ disjN (S - 29760) 29760 sk (768 * kvec + 96)
  /\ disjN (S - 29760) 29760 c 64 /\ disjN pk (384 * kvec + 32) sk (768 * kvec + 96)
  /\ disjN pk (384 * kvec + 32) c 64 /\ disjN sk (768 * kvec + 96) c 64.

lemma kkgeoP pk sk c S : kkgeo pk sk c S =>
     29760 <= S < 18446744073709551616 /\ pk + (384 * kvec + 32) <= 18446744073709551616
  /\ sk + (768 * kvec + 96) <= 18446744073709551616 /\ c + 64 <= 18446744073709551616
  /\ (S <= pk \/ pk + (384 * kvec + 32) <= S - 29760) /\ (S <= sk \/ sk + (768 * kvec + 96) <= S - 29760)
  /\ (S <= c \/ c + 64 <= S - 29760)
  /\ (pk + (384 * kvec + 32) <= sk \/ sk + (768 * kvec + 96) <= pk)
  /\ (pk + (384 * kvec + 32) <= c \/ c + 64 <= pk) /\ (sk + (768 * kvec + 96) <= c \/ c + 64 <= sk).
proof. by rewrite /kkgeo /disjN /= /#. qed.

equiv keypair_internal_spec (_pk _sk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_keypair_internal ~ MLKEM.keygen_internal :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_coins{1} = _c /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\
    arg{2} = (bytes32 _m (to_uint _c), bytes32 _m (to_uint _c + 32)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    kkgeo (to_uint _pk) (to_uint _sk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = W64.zero /\
    res{2} = (pkof Glob.mem{1} (to_uint _pk), skof Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (768 * kvec + 96) (to_uint _sp - 29760)
      29760 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 112).
seq 13 3 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_pk{1} = _pk /\ v_sk{1} = _sk /\
v_coins{1} = _c /\
            v_k{1} = W64.of_int kvec /\ v_vo{1} = W64.of_int (384 * kvec) /\
            v_pklen{1} = W64.of_int (384 * kvec + 32) /\
            kkgeo (to_uint _pk) (to_uint _sk) (to_uint _c) S /\
            z{2} = bytes32 _m (to_uint _c + 32) /\ pk{2} = pkof Glob.mem{1} (to_uint _pk) /\
            sk{2} = bytesv Glob.mem{1} (to_uint _sk) /\
            frw3 _m Glob.mem{1} (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (768 * kvec + 96) (S - 29760)
              29760).
+ call (indcpa_keypair_spec _pk _sk _c F _m).
  auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> hg;
    have := kkgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  have hk := kvec_rng.
  rewrite /= !mul_cc !add_cc kv_int (subc _sp 112) 1:/# /=; split.
  + rewrite /kgeo /disjN /=; smt().
  move=> _ r2 mem safe st [#] -> hf -> -> /=.
  split; first by done.
  split; first by exact hg.
  by move: hf; rewrite /frw3 => hf x hx1 hx2 hx3; apply hf => /#.
seq 10 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_pk{1} = _pk /\ v_sk{1} = _sk /\
v_coins{1} = _c /\
            v_k{1} = W64.of_int kvec /\ v_pq{1} = W64.of_int (768 * kvec + 32) /\
            v_pklen{1} = W64.of_int (384 * kvec + 32) /\ to_uint v_po{1} = to_uint _sk + (768 * kvec + 32) /\
            kkgeo (to_uint _pk) (to_uint _sk) (to_uint _c) S /\
            z{2} = bytes32 _m (to_uint _c + 32) /\ pk{2} = pkof Glob.mem{1} (to_uint _pk) /\
            pk{2} = pkof Glob.mem{1} (to_uint _sk + 384 * kvec) /\ sk{2} = bytesv Glob.mem{1} (to_uint _sk) /\
            frw3 _m Glob.mem{1} (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (768 * kvec + 96) (S - 29760)
              29760).
+ auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> hg -> -> -> hf;
    have := kkgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  have hk := kvec_rng; have e: 384 * kvec + (384 * kvec + 32) = 768 * kvec + 32 by ring.
  have eh: to_uint (W64.of_int (768 * kvec + 32)) = 768 * kvec + 32 by rewrite to_uint_small //= /#.
  rewrite /= !add_cc e vo_int pl_int eh kv_int !lea8_at 1..4:/# /=.
  pose m1 := Glob.mem{1};
    have hf1 := cpy_fr m1 (to_uint _sk + 384 * kvec) (to_uint _pk) (384 * kvec + 32) _ _;
    1,2: by rewrite /disjN /#.
  have hf2 := fr2N _ _ _ _ hf1.
  rewrite (pk_out _ _ (to_uint _pk) _ _ _ _ hf2) 1,2:/# (bv_out _ _ (to_uint _sk) _ _ _ _ hf2) 1,2:/#.
  have ->: pkof (u_memcpy m1 (to_uint _sk + 384 * kvec) (to_uint _pk) (384 * kvec + 32)) (to_uint _sk + 384 *
    kvec) = pkof m1 (to_uint _pk).
  + by apply pkof_eq; rewrite cpy_list // /disjN /#.
  rewrite hg /=; split; first by smt().
  by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hf hf2) => /#.
seq 1 1 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_pk{1} = _pk /\ v_sk{1} = _sk /\
v_coins{1} = _c /\
           v_k{1} = W64.of_int kvec /\ v_pq{1} = W64.of_int (768 * kvec + 32) /\
           kkgeo (to_uint _pk) (to_uint _sk) (to_uint _c) S /\
           z{2} = bytes32 _m (to_uint _c + 32) /\ pk{2} = pkof Glob.mem{1} (to_uint _pk) /\
           pk{2} = pkof Glob.mem{1} (to_uint _sk + 384 * kvec) /\ sk{2} = bytesv Glob.mem{1} (to_uint _sk) /\
           hpk{2} = bytes32 Glob.mem{1} (to_uint _sk + (768 * kvec + 32)) /\
           frw3 _m Glob.mem{1} (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (768 * kvec + 96) (S - 29760)
             29760).
+ wp; exists* Glob.mem{1}, v_po{1}; elim* => m2 po.
  call{1} (sha3_256_ph po _pk F (384 * kvec + 32) m2).
  auto => &1 &2 [#] <- <- -> -> -> -> -> -> -> -> -> ep hg -> -> hp2 -> hf;
    have := kkgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  have hk := kvec_rng; rewrite /= ep (subc _sp 112) 1:/# /=; split; first by rewrite /disjN; smt().
  move=> _ mem safe st [#] h hf2 -> -> /=.
  rewrite (pk_out _ _ (to_uint _pk) _ _ _ _ hf2) 1,2:/# (bv_out _ _ (to_uint _sk) _ _ _ _ hf2) 1,2:/#.
  rewrite (pk_out _ _ (to_uint _sk + 384 * kvec) _ _ _ _ hf2) 1,2:/# hg hp2 /=.
  rewrite -hp2 (bytes32_of _ _ _ h) (hpk_of m2 (to_uint _pk)) //=.
  by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hf hf2) => /#.
auto => &1 &2 [#] -> _ -> _ -> -> -> -> hg -> -> hp2 -> -> hf;
  have := kkgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
have hk := kvec_rng; have e: 768 * kvec + 32 + 32 = 768 * kvec + 64 by ring.
have eh: to_uint (W64.of_int (768 * kvec + 64)) = 768 * kvec + 64 by rewrite to_uint_small //= /#.
rewrite /= !add_cc e eh kv_int !lea8_at 1..4:/# frame_back /=.
pose m1 := Glob.mem{1};
  have hd: disjN (to_uint _sk + (768 * kvec + 64)) 32 (to_uint _c + 32) 32 by rewrite /disjN /#.
have hf1 := cpy_fr m1 (to_uint _sk + (768 * kvec + 64)) (to_uint _c + 32) 32 _ hd; first by done.
have hf2 := fr2N _ _ _ _ hf1.
rewrite /skof (pk_out _ _ (to_uint _pk) _ _ _ _ hf2) 1,2:/# (bv_out _ _ (to_uint _sk) _ _ _ _ hf2) 1,2:/#.
rewrite (pk_out _ _ (to_uint _sk + 384 * kvec) _ _ _ _ hf2) 1,2:/# -hp2 /=.
rewrite (b32_out _ _ (to_uint _sk + (768 * kvec + 32)) _ _ _ _ hf2) 1,2:/# /=.
have ->: bytes32 (u_memcpy m1 (to_uint _sk + (768 * kvec + 64)) (to_uint _c + 32) 32) (to_uint _sk + (768 *
  kvec + 64)) = bytes32 m1 (to_uint _c + 32).
+ by apply bytes32_eq; rewrite cpy_list.
rewrite (bytes32_ext _m m1) /=; first by move=> x hx; apply hf => /#.
split; first by done.
split; last by smt().
by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hf hf2) => /#.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_enc_internal: frame [S - 256, S), buf at S - 152, kr at S - 88         *)

phoare check_pk_ph (_pk _sp : W64.t) (_m : global_mem_t) :
  [ UMlkemKem.f_mlkem_check_pk :
    v_pk = _pk /\ v_k = W64.of_int kvec /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    5680 <= to_uint _sp /\ to_uint _pk + (384 * kvec + 32) <= W64.modulus /\
    disjN (to_uint _sp - 5680) 5680 (to_uint _pk) (384 * kvec + 32)
    ==>
    res = rc (check_ek (pkof _m (to_uint _pk))) /\
    frameN _m Glob.mem (to_uint _sp - 5680) 5680 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq check_pk_ll (check_pk_h _pk _sp _m). qed.

phoare check_sk_ph (_sk _sp : W64.t) (_m : global_mem_t) :
  [ UMlkemKem.f_mlkem_check_sk :
    v_sk = _sk /\ v_k = W64.of_int kvec /\ Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    608 <= to_uint _sp /\ to_uint _sk + (768 * kvec + 96) <= W64.modulus /\
    disjN (to_uint _sp - 608) 608 (to_uint _sk) (768 * kvec + 96)
    ==>
    res = rc (check_dk (skof _m (to_uint _sk))) /\
    frameN _m Glob.mem (to_uint _sp - 608) 608 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq (: v_k = W64.of_int kvec ==> true) (check_sk_h _sk _sp _m) => //; apply check_sk_ll. qed.

lemma rc_nez b : u_nez (rc b) = !b.
proof.
rewrite /rc; case: b => _ /=; first by rewrite /u_nez.
rewrite eqT /u_nez; apply/negP => h; have := congr1 W64.to_uint _ _ h.
by rewrite W64.of_uintK W64.to_uint0.
qed.

lemma ctlen_eq :
  u_add (u_mul (u_mul (W64.of_int 32) (W64.of_int du)) (W64.of_int kvec)) (u_mul (W64.of_int 32) (W64.of_int
    dv))
  = W64.of_int (32 * du * kvec + 32 * dv).
proof. by rewrite mul_ccc mul_cc add_cc. qed.

lemma ctlen_int : to_uint (W64.of_int (32 * du * kvec + 32 * dv)) = 32 * du * kvec + 32 * dv.
proof. by rewrite to_uint_small //=; smt(cl_rng). qed.

lemma set0_ct m p n : n = 32 * du * kvec + 32 * dv => ctof (u_memset m p W8.zero n) p = ct_zero.
proof.
move=> ->; have hc := cl_rng; rewrite /ctof /ct_zero /=; split.
+ apply BytesCtVec.tP => i hi; rewrite /bytesu BytesCtVec.initiE //= /bat /loadW8 memset_get 1:/# ifT 1:/#.
  by rewrite BytesCtVec.createiE.
apply BytesPoly.tP => i hi; rewrite /bytesd BytesPoly.initiE //= /bat /loadW8 memset_get 1:/# ifT 1:/#.
by rewrite BytesPoly.createiE.
qed.

lemma set0_ss m p : bytes32 (u_memset m p W8.zero 32) p = ss_zero.
proof.
apply Array32.tP => i hi; rewrite /bytes32 Array32.initiE //= /bat /loadW8 memset_get // ifT 1:/#.
by rewrite /ss_zero Array32.createiE.
qed.

lemma trunc0 : u_trunc8 W64.zero = W8.zero.
proof. by rewrite /u_trunc8 W64.to_uint0. qed.

lemma g_of mem m2 o d :
  mbytes mem o 64 = SHA3_512 (mbytes m2 d 64) =>
  G_mhpk (bytes32 m2 d) (bytes32 m2 (d + 32)) = (bytes32 mem o, bytes32 mem (o + 32)).
proof.
move=> h; have [-> ->] := g_split _ _ _ h.
by rewrite /G_mhpk /SHA3_512_64_64 /= !bytes32_list -mbytes_add.
qed.

op [opaque] kegeo (ct ss pk c S : int) =
     36992 <= S < W64.modulus /\ ct + (32 * du * kvec + 32 * dv) <= W64.modulus /\ ss + 32 <= W64.modulus
  /\ pk + (384 * kvec + 32) <= W64.modulus /\ c + 32 <= W64.modulus
  /\ disjN (S - 36992) 36992 ct (32 * du * kvec + 32 * dv) /\ disjN (S - 36992) 36992 ss 32
  /\ disjN (S - 36992) 36992 pk (384 * kvec + 32) /\ disjN (S - 36992) 36992 c 32
  /\ disjN ct (32 * du * kvec + 32 * dv) ss 32.

lemma kegeoP ct ss pk c S : kegeo ct ss pk c S =>
     36992 <= S < 18446744073709551616 /\ ct + (32 * du * kvec + 32 * dv) <= 18446744073709551616
  /\ ss + 32 <= 18446744073709551616 /\ pk + (384 * kvec + 32) <= 18446744073709551616
  /\ c + 32 <= 18446744073709551616
  /\ (S <= ct \/ ct + (32 * du * kvec + 32 * dv) <= S - 36992) /\ (S <= ss \/ ss + 32 <= S - 36992)
  /\ (S <= pk \/ pk + (384 * kvec + 32) <= S - 36992) /\ (S <= c \/ c + 32 <= S - 36992)
  /\ (ct + (32 * du * kvec + 32 * dv) <= ss \/ ss + 32 <= ct).
proof. by rewrite /kegeo /disjN /= /#. qed.

equiv enc_internal_spec (_ct _ss _pk _c _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_enc_internal ~ MLKEM.encaps_derand :
    v_ct{1} = _ct /\ v_ss{1} = _ss /\ v_pk{1} = _pk /\ v_coins{1} = _c /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _c)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    kegeo (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = ctof Glob.mem{1} (to_uint _ct) /\
    res{2}.`3 = bytes32 Glob.mem{1} (to_uint _ss) /\
    frw3 _m Glob.mem{1} (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _ss) 32 (to_uint _sp - 36992) 36992
      /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 256).
seq 11 2 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ct{1} = _ct /\ v_ss{1} = _ss /\
v_pk{1} = _pk /\
            v_coins{1} = _c /\ v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\
            v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
            v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\ v_r{1} = rc b{2} /\
            pk{2} = pkof _m (to_uint _pk) /\ coins{2} = bytes32 _m (to_uint _c) /\ c{2} = ct_zero /\
            _K{2} = ss_zero /\
            kegeo (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) S /\
            frameN _m Glob.mem{1} (S - 36992) 36992).
+ seq 10 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ct{1} = _ct /\ v_ss{1} = _ss /\
  v_pk{1} = _pk /\
              v_coins{1} = _c /\ v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\
              v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
              v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\
              pk{2} = pkof _m (to_uint _pk) /\ coins{2} = bytes32 _m (to_uint _c) /\
              kegeo (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) S /\
              frameN _m Glob.mem{1} (S - 36992) 36992).
  + auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> -> -> -> -> hg;
      have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
    rewrite /= ctlen_eq hg (frame_o _sp 256 104) 1,2:/# (frame_o _sp 256 168) 1,2:/# /=; do ?(split;
      first by done).
    by do 2! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
  wp; exists* Glob.mem{1}; elim* => m2; call{1} (check_pk_ph _pk F m2).
  auto => &1 &2 [#] <- -> -> -> -> -> -> -> -> -> -> -> -> -> -> hg hf;
    have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  rewrite /= (subc _sp 256) 1:/# /=; split; first by rewrite /disjN; smt().
  move=> _ r mem safe st [#] -> hf2 -> -> /=.
  rewrite (pk_out _ _ (to_uint _pk) _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# hg /=.
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf (fr2N _ _ _ _ hf2)) => /#.
case (b{2}); last first.
+ rcondt{1} 1; first by auto => &hr [#] _ _ _ _ _ _ _ _ _ _ _ _ -> _ _ _ _ _ _ hb; rewrite rc_nez hb.
  rcondf{2} 1; first by auto.
  auto => &1 &2 [#] -> _ -> -> -> _ _ -> _ -> -> -> _ _ _ -> -> hg hf hb;
    have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  have hc := cl_rng; rewrite /= hb ctlen_int du_int dv_int kv_int frame_back trunc0 /=.
  pose m1 := u_memset Glob.mem{1} (to_uint _ct) W8.zero (32 * du * kvec + 32 * dv).
  have hf1 := fr2N _ _ _ _ (set_fr Glob.mem{1} (to_uint _ct) W8.zero (32 * du * kvec + 32 * dv) _);
    first by smt().
  have hf2 := fr2N _ _ _ _ (set_fr m1 (to_uint _ss) W8.zero 32 _); first by done.
  rewrite (ct_out _ _ (to_uint _ct) _ _ _ _ hf2) 1,2:/# set0_ct // set0_ss /=.
  have hf3 := frw3_of _m Glob.mem{1} (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _ss) 32 (S - 36992)
    36992 hf.
  have hf4 : frw3 _m m1 (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _ss) 32 (S - 36992) 36992.
  + by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hf3 hf1) => /#.
  split; first by rewrite /rc.
  by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hf4 hf2) => /#.
rcondf{1} 1; first by auto => &hr [#] _ _ _ _ _ _ _ _ _ _ _ _ -> _ _ _ _ _ _ hb; rewrite rc_nez hb.
rcondt{2} 1; first by auto.
inline{2} 1.
seq 7 4 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ct{1} = _ct /\ v_ss{1} = _ss /\
v_pk{1} = _pk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kegeo (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) S /\ b{2} /\
           to_uint v_ph{1} = S - 120 /\ v_pklen{1} = W64.of_int (384 * kvec + 32) /\
           pk0{2} = pkof _m (to_uint _pk) /\ m{2} = bytes32 Glob.mem{1} (S - 152) /\ hpk{2} = H_pk pk0{2} /\
           frameN _m Glob.mem{1} (S - 36992) 36992).
+ auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> -> -> _ _ -> -> _ _ hg hf hb;
    have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  have hk := kvec_rng;
    rewrite /= hb hg mul_cc add_cc pl_int kv_int (loc8 _sp 256 104) 1,2:/# (loc8x _sp 256 104 32) 1..4:/# /=.
  have hd: disjN (S - 152) 32 (to_uint _c) 32 by rewrite /disjN /#.
  have hf1 := cpy_fr Glob.mem{1} (S - 152) (to_uint _c) 32 _ hd; first by done.
  do ?(split; first by done); split.
  + have ->: bytes32 (u_memcpy Glob.mem{1} (S - 152) (to_uint _c) 32) (S - 152) =
      bytes32 Glob.mem{1} (to_uint _c) by apply bytes32_eq; rewrite cpy_list.
    by rewrite (bytes32_ext _m Glob.mem{1}) // => x hx; apply hf => /#.
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf (fr2N _ _ _ _ hf1)) => /#.
seq 1 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ct{1} = _ct /\ v_ss{1} = _ss /\
v_pk{1} = _pk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kegeo (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) S /\ b{2} /\
           pk0{2} = pkof _m (to_uint _pk) /\ m{2} = bytes32 Glob.mem{1} (S - 152) /\
           hpk{2} = bytes32 Glob.mem{1} (S - 120) /\
           frameN _m Glob.mem{1} (S - 36992) 36992).
+ exists* Glob.mem{1}, v_ph{1}; elim* => m2 ph.
  call{1} (sha3_256_ph ph _pk F (384 * kvec + 32) m2).
  auto => &1 &2 [#] <- <- -> -> -> -> -> -> -> -> -> -> hg hb ep -> -> -> -> hf;
    have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  have hk := kvec_rng; rewrite /= ep (subc _sp 256) 1:/# /=; split; first by rewrite /disjN; smt().
  move=> _ mem safe st [#] h hf2 -> -> /=; rewrite hg hb /=.
  rewrite (b32_out _ _ (S - 152) _ _ _ _ hf2) 1,2:/# (bytes32_of _ _ _ h) (hpk_of m2 (to_uint _pk)) //.
  rewrite (pk_out _ _ (to_uint _pk) _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# /=.
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf hf2) => /#.
seq 5 1 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ct{1} = _ct /\ v_ss{1} = _ss /\
v_pk{1} = _pk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kegeo (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) S /\ b{2} /\
           to_uint v_pr{1} = S - 56 /\ o_pr{1} = 32 /\ pk0{2} = pkof _m (to_uint _pk) /\
           m{2} = bytes32 Glob.mem{1} (S - 152) /\
           _K0{2} = bytes32 Glob.mem{1} (S - 88) /\ r{2} = bytes32 Glob.mem{1} (S - 56) /\
           frameN _m Glob.mem{1} (S - 36992) 36992).
+ wp; exists* Glob.mem{1}; elim* => m2.
  call{1} (sha3_512_ph (u_lea8 (u_frame F 168) W64.zero) (u_lea8 (u_frame F 104) W64.zero) F 64 m2).
  auto => &1 &2 [#] <- -> -> -> -> -> -> -> -> -> -> hg hb -> -> -> hf;
    have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  rewrite /= (subc _sp 256) 1:/# (loc8 _sp 256 104) 1,2:/# (loc8 _sp 256 168) 1,2:/# (loc8x _sp 256 168 32)
    1..4:/# /=.
  split; first by rewrite /disjN; smt().
  move=> _ mem safe st [#] h hf2 -> -> /=; rewrite hg hb /=.
  have /= -> /= := g_of _ _ _ _ h.
  rewrite (b32_out _ _ (S - 152) _ _ _ _ hf2) 1,2:/# /=.
  do ?(split; first by done).
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf hf2) => /#.
seq 3 1 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ct{1} = _ct /\ v_ss{1} = _ss /\
v_pk{1} = _pk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kegeo (to_uint _ct) (to_uint _ss) (to_uint _pk) (to_uint _c) S /\ b{2} /\
           c0{2} = ctof Glob.mem{1} (to_uint _ct) /\ _K0{2} = bytes32 Glob.mem{1} (S - 88) /\
           frw3 _m Glob.mem{1} (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _ss) 32 (S - 36992) 36992).
+ exists* Glob.mem{1}, v_pr{1}; elim* => m2 pr.
  call (indcpa_enc_spec _ct (u_lea8 (u_frame F 104) W64.zero) _pk pr F m2).
  auto => &1 &2 [#] <- <- -> -> -> -> -> -> -> -> -> -> hg hb ep -> -> -> -> -> hf;
    have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
  rewrite /= ep (subc _sp 256) 1:/# (loc8 _sp 256 104) 1,2:/# /=.
  rewrite (pk_out _ _ (to_uint _pk) _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# /=; split.
  + by split; [done | rewrite /egeo /disjN /=; smt()].
  move=> _ r2 mem safe st [#] -> hf2 -> -> /=; rewrite hg hb /=.
  rewrite (b32_out _ _ (S - 88) _ _ _ _ hf2) 1,2:/# /=.
  do ?(split; first by done).
  by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ (frw3_of _ _ _ _ _ _ _ _ hf) hf2) => /#.
auto => &1 &2 [#] -> _ -> _ -> _ _ _ _ _ hg hb -> -> hf;
  have := kegeoP _ _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11.
rewrite /= hb frame_back trunc0 (loc8 _sp 256 104) 1,2:/# (loc8 _sp 256 168) 1,2:/# /=.
pose m0 := Glob.mem{1}; pose m1 := u_memcpy m0 (to_uint _ss) (to_uint _sp - 88) 32.
pose m2 := u_memset m1 (to_uint _sp - 152) W8.zero 64.
have hd: disjN (to_uint _ss) 32 (to_uint _sp - 88) 32 by rewrite /disjN /#.
have hf1 := fr2N _ _ _ _ (cpy_fr m0 (to_uint _ss) (to_uint _sp - 88) 32 _ hd); first by done.
have hf2 := fr2N _ _ _ _ (set_fr m1 (to_uint _sp - 152) W8.zero 64 _); first by done.
have hf3 := fr2N _ _ _ _ (set_fr m2 (to_uint _sp - 88) W8.zero 64 _); first by done.
have hc := cl_rng.
rewrite (ct_out _ _ (to_uint _ct) _ _ _ _ hf3) 1,2:/# (ct_out _ _ (to_uint _ct) _ _ _ _ hf2) 1,2:/# (ct_out _
  _ (to_uint _ct) _ _ _ _ hf1) 1,2:/#.
rewrite (b32_out _ _ (to_uint _ss) _ _ _ _ hf3) 1,2:/# (b32_out _ _ (to_uint _ss) _ _ _ _ hf2) 1,2:/# /=.
split; first by rewrite /rc.
split; first by apply bytes32_eq; rewrite /m1 cpy_list.
have hg1 : frw3 _m m1 (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _ss) 32 (to_uint _sp - 36992) 36992.
+ by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hf hf1) => /#.
have hg2 : frw3 _m m2 (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _ss) 32 (to_uint _sp - 36992) 36992.
+ by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hg1 hf2) => /#.
by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hg2 hf3) => /#.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_dec_internal: frame [S - 1856, S), buf at S - 1720, kr at S - 1656,    *)
(* ctc at S - 1592                                                             *)

op [opaque] kdgeo (ss ct sk S : int) =
     38592 <= S < W64.modulus /\ ss + 32 <= W64.modulus /\ ct + (32 * du * kvec + 32 * dv) <= W64.modulus
  /\ sk + (768 * kvec + 96) <= W64.modulus
  /\ disjN (S - 38592) 38592 ss 32 /\ disjN (S - 38592) 38592 ct (32 * du * kvec + 32 * dv)
  /\ disjN (S - 38592) 38592 sk (768 * kvec + 96).

lemma kdgeoP ss ct sk S : kdgeo ss ct sk S =>
     38592 <= S < 18446744073709551616 /\ ss + 32 <= 18446744073709551616
  /\ ct + (32 * du * kvec + 32 * dv) <= 18446744073709551616 /\ sk + (768 * kvec + 96) <= 18446744073709551616
  /\ (S <= ss \/ ss + 32 <= S - 38592) /\ (S <= ct \/ ct + (32 * du * kvec + 32 * dv) <= S - 38592)
  /\ (S <= sk \/ sk + (768 * kvec + 96) <= S - 38592).
proof. by rewrite /kdgeo /disjN /= /#. qed.

lemma j_of mem m1 m2 o a b :
  mbytes mem o 32 = SHAKE256 (mbytes m1 a 32 ++ mbytes m2 b (32 * du * kvec + 32 * dv)) 32 =>
  bytes32 mem o = J (bytes32 m1 a) (ctof m2 b).
proof. by move=> h; rewrite (bytes32_of _ _ _ h) /J -catA ct_list bytes32_list. qed.

equiv dec_internal_spec (_ss _ct _sk _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_dec_internal ~ MLKEM.decaps :
    v_ss{1} = _ss /\ v_ct{1} = _ct /\ v_sk{1} = _sk /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
    arg{2} = (ctof _m (to_uint _ct), skof _m (to_uint _sk)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) (to_uint _sp)
    ==>
    res{1} = rc res{2}.`1 /\ res{2}.`2 = bytes32 Glob.mem{1} (to_uint _ss) /\
    fr2 _m Glob.mem{1} (to_uint _ss) 32 (to_uint _sp - 38592) 38592 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 1856).
seq 16 2 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\
            v_r{1} = rc b{2} /\ cph{2} = ctof _m (to_uint _ct) /\ sk{2} = skof _m (to_uint _sk) /\
            _K{2} = ss_zero /\
            frameN _m Glob.mem{1} (S - 38592) 38592).
+ seq 15 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
  v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\
              cph{2} = ctof _m (to_uint _ct) /\ sk{2} = skof _m (to_uint _sk) /\
              frameN _m Glob.mem{1} (S - 38592) 38592).
  + auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> -> -> -> hg;
      have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= hg (frame_o _sp 1856 136) 1,2:/# (frame_o _sp 1856 200) 1,2:/# (frame_o _sp 1856 264) 1,2:/#
      /=.
    do ?(split; first by done).
    by do 3! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
  wp; exists* Glob.mem{1}; elim* => m2; call{1} (check_sk_ph _sk F m2).
  auto => &1 &2 [#] <- -> -> -> -> -> -> -> -> -> -> hg -> -> hf;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  rewrite /= (subc _sp 1856) 1:/# /=; split; first by rewrite /disjN; smt().
  move=> _ r mem safe st [#] -> hf2 -> -> /=; rewrite hg /=.
  have ->: skof m2 (to_uint _sk) = skof _m (to_uint _sk).
  + have hf3 := fr2N _ _ _ _ hf;
      rewrite /skof (bv_out _ _ (to_uint _sk) _ _ _ _ hf3) 1,2:/# (pk_out _ _ (to_uint _sk + 384 * kvec) _ _
      _ _ hf3) 1,2:/#.
    by rewrite (b32_out _ _ (to_uint _sk + (768 * kvec + 32)) _ _ _ _ hf3) 1,2:/# (b32_out _ _ (to_uint _sk +
      (768 * kvec + 64)) _ _ _ _ hf3) 1,2:/#.
  split; first by done.
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf (fr2N _ _ _ _ hf2)) => /#.
case (b{2}); last first.
+ rcondt{1} 1; first by auto => &hr [#] _ _ _ _ _ _ _ _ _ _ _ -> _ _ _ _ hb; rewrite rc_nez hb.
  rcondf{2} 1; first by auto.
  auto => &1 &2 [#] -> _ -> -> _ _ _ _ _ _ hg _ _ _ -> hf hb;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  rewrite /= hb frame_back trunc0 set0_ss /=; split; first by rewrite /rc.
  by move=> x hx1 hx2; rewrite memset_get // ifF 1:/# hf.
rcondf{1} 1; first by auto => &hr [#] _ _ _ _ _ _ _ _ _ _ _ -> _ _ _ _ hb; rewrite rc_nez hb.
rcondt{2} 1; first by auto.
inline{2} 1.
seq 6 4 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ v_vo{1} = W64.of_int (384 * kvec) /\
             v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\ b{2} /\
             pk{2} = pkof _m (to_uint _sk + 384 * kvec) /\
             z{2} = bytes32 _m (to_uint _sk + (768 * kvec + 64)) /\
             cph0{2} = ctof _m (to_uint _ct) /\
           v_pklen{1} = W64.of_int (384 * kvec + 32) /\
           hpk{2} = bytes32 _m (to_uint _sk + (768 * kvec + 32)) /\
           m{2} = bytes32 Glob.mem{1} (S - 1720) /\ frameN _m Glob.mem{1} (S - 38592) 38592).
+ exists* Glob.mem{1}; elim* => m2.
  call (indcpa_dec_spec (u_lea8 (u_frame F 136) W64.zero) _ct _sk F m2).
  auto => &1 &2 [#] <- -> -> -> -> -> -> -> -> -> -> hg _ -> -> _ hf hb;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  rewrite /= hb hg ctlen_eq !mul_cc add_cc kv_int (subc _sp 1856) 1:/# (loc8 _sp 1856 136) 1,2:/# /skof /=.
  have hf3 := fr2N _ _ _ _ hf.
  rewrite (bv_out _ _ (to_uint _sk) _ _ _ _ hf3) 1,2:/# (ct_out _ _ (to_uint _ct) _ _ _ _ hf3) 1,2:/# /=;
    split.
  + by rewrite /dgeo /disjN /=; smt().
  move=> _ r2 mem safe st [#] -> hf2 -> -> /=.
  do ?(split; first by done).
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf hf2) => /#.
seq 8 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ v_vo{1} = W64.of_int (384 * kvec) /\
             v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\ b{2} /\
             pk{2} = pkof _m (to_uint _sk + 384 * kvec) /\
             z{2} = bytes32 _m (to_uint _sk + (768 * kvec + 64)) /\
             cph0{2} = ctof _m (to_uint _ct) /\
           v_po{1} = W64.of_int (768 * kvec + 32) /\ m{2} = bytes32 Glob.mem{1} (S - 1720) /\
           hpk{2} = bytes32 Glob.mem{1} (S - 1688) /\ frameN _m Glob.mem{1} (S - 38592) 38592).
+ auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> -> hg -> -> hb -> -> -> -> -> -> hf;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  have e: 384 * kvec + (384 * kvec + 32) = 768 * kvec + 32 by ring.
  have eh: to_uint (W64.of_int (768 * kvec + 32)) = 768 * kvec + 32 by rewrite to_uint_small //= /#.
  rewrite /= add_cc e eh hb hg kv_int (loc8x _sp 1856 136 32) 1..4:/# lea8_at 1,2:/# /=.
  pose m1 := Glob.mem{1};
    have hd: disjN (S - 1688) 32 (to_uint _sk + (768 * kvec + 32)) 32 by rewrite /disjN /#.
  have hf1 := fr2N _ _ _ _ (cpy_fr m1 (S - 1688) (to_uint _sk + (768 * kvec + 32)) 32 _ hd); first by done.
  have ->: bytes32 (u_memcpy m1 (S - 1688) (to_uint _sk + (768 * kvec + 32)) 32) (S - 1688) =
    bytes32 m1 (to_uint _sk + (768 * kvec + 32)).
  + by apply bytes32_eq; rewrite cpy_list.
  rewrite (b32_out _ _ (S - 1720) _ _ _ _ hf1) 1,2:/#.
  rewrite (b32_out _ _ (to_uint _sk + (768 * kvec + 32)) _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# /=.
  do ?(split; first by smt()).
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf hf1) => /#.
seq 3 2 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ v_vo{1} = W64.of_int (384 * kvec) /\
             v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\ b{2} /\
             pk{2} = pkof _m (to_uint _sk + 384 * kvec) /\
             z{2} = bytes32 _m (to_uint _sk + (768 * kvec + 64)) /\
             cph0{2} = ctof _m (to_uint _ct) /\
           v_po{1} = W64.of_int (768 * kvec + 32) /\ m{2} = bytes32 Glob.mem{1} (S - 1720) /\
           _K0{2} = bytes32 Glob.mem{1} (S - 1656) /\ r{2} = bytes32 Glob.mem{1} (S - 1624) /\
           _K'{2} = J z{2} cph0{2} /\ frameN _m Glob.mem{1} (S - 38592) 38592).
+ wp; exists* Glob.mem{1}; elim* => m2.
  call{1} (sha3_512_ph (u_lea8 (u_frame F 200) W64.zero) (u_lea8 (u_frame F 136) W64.zero) F 64 m2).
  auto => &1 &2 [#] <- -> -> -> -> -> -> -> -> -> -> hg -> -> hb -> -> -> -> -> -> hf;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  rewrite /= (subc _sp 1856) 1:/# (loc8 _sp 1856 136) 1,2:/# (loc8 _sp 1856 200) 1,2:/# /=.
  split; first by rewrite /disjN; smt().
  move=> _ mem safe st [#] h hf2 -> -> /=; rewrite hg hb /=.
  have /= -> /= := g_of _ _ _ _ h.
  rewrite (b32_out _ _ (S - 1720) _ _ _ _ hf2) 1,2:/# /=.
  do ?(split; first by done).
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf hf2) => /#.
seq 9 1 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ v_vo{1} = W64.of_int (384 * kvec) /\
             v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\ b{2} /\
             pk{2} = pkof _m (to_uint _sk + 384 * kvec) /\
             z{2} = bytes32 _m (to_uint _sk + (768 * kvec + 64)) /\
             cph0{2} = ctof _m (to_uint _ct) /\
           v_po{1} = W64.of_int (768 * kvec + 32) /\ c{2} = ctof Glob.mem{1} (S - 1592) /\
           _K0{2} = bytes32 Glob.mem{1} (S - 1656) /\ _K'{2} = J z{2} cph0{2} /\
           frameN _m Glob.mem{1} (S - 38592) 38592).
+ seq 8 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
  v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ v_vo{1} = W64.of_int (384 * kvec) /\
             v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\ b{2} /\
             pk{2} = pkof _m (to_uint _sk + 384 * kvec) /\
             z{2} = bytes32 _m (to_uint _sk + (768 * kvec + 64)) /\
             cph0{2} = ctof _m (to_uint _ct) /\
             v_po{1} = W64.of_int (768 * kvec + 32) /\ m{2} = bytes32 Glob.mem{1} (S - 1720) /\
             to_uint v_pe{1} = to_uint _sk + 384 * kvec /\ to_uint v_pr{1} = S - 1624 /\
             _K0{2} = bytes32 Glob.mem{1} (S - 1656) /\ r{2} = bytes32 Glob.mem{1} (S - 1624) /\
             _K'{2} = J z{2} cph0{2} /\ frameN _m Glob.mem{1} (S - 38592) 38592).
  + auto => &1 &2 [#] -> -> -> -> -> -> -> -> -> -> hg -> -> hb -> -> -> -> -> -> -> -> hf;
      have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= hb hg hf vo_int kv_int du_int dv_int (loc8x _sp 1856 200 32) 1..4:/# lea8_at 1,2:/# /=; smt().
  exists* Glob.mem{1}, v_pe{1}, v_pr{1}; elim* => m2 pe pr.
  call (indcpa_enc_spec (u_lea8 (u_frame F 264) W64.zero) (u_lea8 (u_frame F 136) W64.zero) pe pr F m2).
  auto => &1 &2 [#] <- <- <- -> -> -> -> -> -> -> -> -> -> hg -> -> hb -> -> -> -> -> ee er -> -> -> hf;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  rewrite /= ee er (subc _sp 1856) 1:/# (loc8 _sp 1856 136) 1,2:/# (loc8 _sp 1856 264) 1,2:/# /=.
  rewrite (pk_out _ _ (to_uint _sk + 384 * kvec) _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# /=; split.
  + by split; [done | rewrite /egeo /disjN /=; smt()].
  move=> _ r2 mem safe st [#] -> hf2 -> -> /=; rewrite hg hb /=.
  rewrite (b32_out _ _ (S - 1656) _ _ _ _ hf2) 1,2:/# /=.
  do ?(split; first by done).
  by apply (frN_2 _ _ _ _ _ _ _ _ _ hf hf2) => /#.
seq 4 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\ v_ct{1} = _ct /\
v_sk{1} = _sk /\
             v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\
             v_dv{1} = W64.of_int dv /\
             kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ v_vo{1} = W64.of_int (384 * kvec) /\
             v_ctlen{1} = W64.of_int (32 * du * kvec + 32 * dv) /\ b{2} /\
             pk{2} = pkof _m (to_uint _sk + 384 * kvec) /\
             z{2} = bytes32 _m (to_uint _sk + (768 * kvec + 64)) /\
             cph0{2} = ctof _m (to_uint _ct) /\
           v_po{1} = W64.of_int (768 * kvec + 32) /\
           v_cnd{1} = (if c{2} <> cph0{2} then W64.one else W64.zero) /\
           _K0{2} = bytes32 Glob.mem{1} (S - 1656) /\ _K'{2} = J z{2} cph0{2} /\
           frameN _m Glob.mem{1} (S - 38592) 38592).
+ wp; exists* Glob.mem{1}; elim* => m2.
  call{1} (verify_ph (to_uint _ct) (S - 1592) (32 * du * kvec + 32 * dv) m2).
  auto => &1 &2 [#] <- -> -> -> -> -> -> -> -> -> -> hg -> -> hb -> -> -> -> -> -> -> hf;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  rewrite /= ctlen_int kv_int du_int dv_int (loc8 _sp 1856 264) 1,2:/# /=; split; first by smt().
  move=> _ r1 safe [#] -> -> /=; rewrite hg hb hf /=.
  by rewrite ctof_eq (ct_out _ _ (to_uint _ct) _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# (eq_sym (ctof _m _)) if_neg.
seq 7 0 : (UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\ v_ss{1} = _ss /\
kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ b{2} /\
           v_cnd{1} = (if c{2} <> cph0{2} then W64.one else W64.zero) /\
           _K0{2} = bytes32 Glob.mem{1} (S - 1656) /\ _K'{2} = bytes32 Glob.mem{1} (to_uint _ss) /\
           fr2 _m Glob.mem{1} (to_uint _ss) 32 (S - 38592) 38592).
+ exists* Glob.mem{1}; elim* => m2.
  call{1} (shake256_2_ph _ss (u_lea8 _sk (W64.of_int (768 * kvec + 64))) _ct F 32 32 (32 * du * kvec + 32 *
    dv) m2).
  auto => &1 &2 [#] <- -> -> -> -> -> -> -> _ -> -> hg _ -> hb _ -> -> -> -> -> -> hf;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  have eh: to_uint (W64.of_int (768 * kvec + 64)) = 768 * kvec + 64 by rewrite to_uint_small //= /#.
  rewrite /= add_cc /= eh ctlen_int kv_int du_int dv_int (subc _sp 1856) 1:/# lea8_at 1,2:/# /=.
  split; first by rewrite /disjN; smt().
  move=> _ mem safe st [#] h hf2 -> -> /=; rewrite hg hb /=.
  have hf3 := fr2N _ _ _ _ hf.
  rewrite (b32_out _ _ (S - 1656) _ _ _ _ hf2) 1,2:/# (j_of _ _ _ _ _ _ h) /=.
  rewrite (ct_out _ _ (to_uint _ct) _ _ _ _ hf3) 1,2:/# (b32_out _ _ (to_uint _sk + (768 * kvec + 64)) _ _ _
    _ hf3) 1,2:/# /=.
  by move=> x hx1 hx2; rewrite hf2 1,2:/# hf /#.
seq 3 0 : (UGhost.safe{1} /\ v_fp{1} = F /\ kdgeo (to_uint _ss) (to_uint _ct) (to_uint _sk) S /\ b{2} /\
           bytes32 Glob.mem{1} (to_uint _ss) = (if c{2} <> cph0{2} then _K'{2} else _K0{2}) /\
           fr2 _m Glob.mem{1} (to_uint _ss) 32 (S - 38592) 38592).
+ exists* Glob.mem{1}, c{2}, cph0{2}; elim* => m2 c2 c1.
  call{1} (cmov_ph (to_uint _ss) (S - 1656) 32 (c2 <> c1) m2).
  auto => &1 &2 [#] <- <- <- -> _ -> -> hg hb -> -> -> hf;
    have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8; have hk := kvec_rng; have hc := cl_rng.
  rewrite /= (loc8 _sp 1856 200) 1,2:/# /=; split; first by rewrite /disjN; smt().
  move=> _ mem safe [#] h hf2 -> /=; rewrite hg hb /=; split.
  + by move: h; case: (c2 = c1) => _ /= h; apply bytes32_eq.
  by move=> x hx1 hx2; rewrite hf2 1:/# hf.
auto => &1 &2 [#] -> -> hg hb he hf; have := kdgeoP _ _ _ _ hg => -[#] h1 h2 h3 h4 h5 h6 h7 h8;
  have hk := kvec_rng; have hc := cl_rng.
rewrite /= hb frame_back trunc0 (loc8 _sp 1856 136) 1,2:/# (loc8 _sp 1856 200) 1,2:/# /=.
pose m0 := Glob.mem{1}; pose m1 := u_memset m0 (to_uint _sp - 1720) W8.zero 64.
have hf1 := fr2N _ _ _ _ (set_fr m0 (to_uint _sp - 1720) W8.zero 64 _); first by done.
have hf2 := fr2N _ _ _ _ (set_fr m1 (to_uint _sp - 1656) W8.zero 64 _); first by done.
rewrite (b32_out _ _ (to_uint _ss) _ _ _ _ hf2) 1,2:/# (b32_out _ _ (to_uint _ss) _ _ _ _ hf1) 1,2:/# he.
have hw : fr2 _m (u_memset m1 (to_uint _sp - 1656) W8.zero 64) (to_uint _ss) 32 (to_uint _sp - 38592) 38592.
+ by move=> x hx1 hx2; rewrite hf2 1,2:/# hf1 1,2:/# hf.
by case: (c{2} = cph0{2}) => _ /=; rewrite /rc.
qed.

end KemLink.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemKem_UAGL_Proof.ec ◇
║  kapsam ─ 55713 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b04f1b915c40c58672beeed093eabd8b37f622fb11803653c52ffa49a89125e51dcccc10fbd63855935723704b88e6fbb146c657254aee1916c73087b75cba00
║
║  8b8b7199821482c1243d6bbc8f0f5364339f10f41ec1cc5a66a146920eb6928d39ba6990d006c414ce23893525d9130197ac64097140e8042875619ccf61cd87
║  89760f993db8dcb9e41e5ff1a6b06305e29831bc4ae929c2ce5ad7fe0eb1870cf7836c3d8722569b9efce030626636368bc370fd2e625c93f77235f17c16b35d
║  526b8849b1568d79aba45ead1d42c73f1584879e3592e27e94febbd0abe2e77709eb63d43c17f3fb592c92e9565eb021c8fdfa8d27de3f2a80f6f0b2f7273a1c
║  f5e5d989f3d6b6d2a3280b83d1b62baf679519e95dd04a78a3378032b12af729f80e3c366b63eec380cdbd49b7c96873b9ae08a9f31b0d85e708d469d744f8ac
║  76de368b9fda035d5df11a96f820d3332315962962a96ae65064bd88f5faea2cba4e35a626f6db2c14f6ccf6e1f28bf60522250d95b61db33ef098b6d7962bdb
║  5b41c83da55fac6d3427c740e6af491545ea7d923c7fd1dec6d4f8f55faa4c6861b84d15f69211130e022e55afee2c6931377dadd1fe53e34e57d64623607cb2
║  409e1f2418b486eba9ac5e684f492b1080a99b911700dcbec43e1e8b62ce51b70016c6512ab113d81a6b340cf698366f475351f52a95156e6c0ee1621a14dc95
║  1cfd4d49fb4a348531303a8e0c93697907b3b685e3e1f809498b2005d96b5ca0a1102fe189ec22e05eb0d066c04d4984bd42485d54e43a819189fe0ccea8d767
║  d1e6ad3b9c7ab0e5a89d41288c8f905be101a687f594e787749f62d00c22b3c0f85ab793048e2369c7d44f2d47ad10d0120966e14c8c8193ec33cfc0b5204c91
║  ab299c697a7edfc80323d0d5222be8a5b3d3574ea0ef76de1c402eaa90b3e945d4fb58840f3d408aec7025948a8979a49227d034486b3434db739c37e8e09c8d
║  b5e0d3b84c494d2cbbebc48f7b6e13a51633b25091230dcb0ec494b8edf055938c4599765c06757e860ceba4b0130062b30695be994e2436ee410b548a322a93
║  18dcf1c12db5509bb9c95bb9befe57d5cc8f4b21544878d16b129246ed90dd49385bcef8d3a0f23de833f8c954596aaa0d90f0dc1f2c07782496340fea3ad105
║  854afaf7a1ec31c5ef3176fcce6f7fcb510072a56b98377a3e940c8843d7bbdbe2ba04f0d87f4c9521fcc720adda4399be01492d3327b047ddacf4f932d849ba
║  d5c110ca770bdefc69b8aef0b50396ef9eeb3f16ae0f6af69a6095300abd9bdf33c0a81507111030aaa76791f37617f62d3c3767f041d513104f822a201cb95d
║  0c8514c3c1ca598518a36caf8c9445dd83171e96b03762deba114ad3ac02dc3d1710ffcd84f63ba0ad299cf6895bd45362c0e9c0532cffe262e90926536e2abe
║  c6c17e34f6bf583cd17d5c865feb57d6b26df3867a9af89a29f000502e61101694581891ae96169a1096075cbd41cd3c4a684212c639e591c57a974e9aeadac5
║  f2637d7eac86c4cf9d39028a4050b10104a13e51202ff93620a516d7bb05212ae32490d3eba3b94ce4b69d133991edf99af15af312078a87b9d84f4d69a16c69
║  d0b2bb4332c43ebdc1cd1a66afd8a569b953f70d9b75a5bdd7c53bb4562bbec53a8af9f79020ee1d213c20fcf1f99417a76c4442c224c480f7995048603bd32f
║  6076cd09dd2228c2c9035d01b6d5e70fa2d8560632c6b06dd1d30efe80be3326e2b4e92fe8924959a0d5d7e55ce9781d60752a70d67f978593fc07bb7519b0d3
║  da8757dcf74138886ef08203ab88c9afc095e3bae721ca1ded2c7d46c98ecd94d8d5481bea132a5e995d49e17ea4db20a528a572d4fa179b703736a4a6fd83b8
║  bd35b19a4934a54fe8704b39f48e19365154e6a3d0f23b3bcdb383c78f754d5a5c69e53f17398c9b0a325553bea762e9baee1586f12b57d9f2af132733c00eaa
║  bac031ff1c67be9e8353cdb021f55ac992ef59ad79cdae6295d896f3ba07d1986ed4cec4ee24101b54800c38e988c1acf87c0e5d61c1cf1a130d3842727e3e70
║  2cf916fa905825038cf0ecece2f99b6aaa69651ac1b1d3197324c7f4ff39c26527064f92e50daa99500c2a7f6fdf2e68e944b024ff1496401743e21af15a4847
║  86e331c870423797474325a2330159e545bc7cf49f3a8fabcfaf459490f82474365548f32ca4fc7b1e4965da2f10bd55cd31f00377f29005a250d8c2fa4af83f
║  1d6fef4d0caff5c429e57d9e506684fa39f9fbd5b7fdc3e38a8f927c4bb55b3002c325b189572e44962ee06681bab5978bb20b21f6642d9e97e749462c4f4a50
║  b310d7b1048b5c21fd54870693903e69dd03717547d4c232c29004cf3e99086e1d5f5454176e6506a7288a3867d931276c4289565d0a18f8f0ea654dacf1f0b8
║  0fe008182bf65db4c1c14688e3332693f9610a650dc98985faba42be4a7d9b77e3e84df0e05fa4679ae9931e443e19217b09221e70bab3bcc587c2aef468e243
║  78c71ce8838e8ca64d4b9070e6d7ee7f648a40edd9b41b3c91a0e8e081389b6d8b7419dc00d4f2497ff1c97dba64ab21761e247d80ab3d37f7bf4b4c472e4952
║  3d6fc1d7b8484e73140356d945bb3971b87249337df51d1286064bbec14de1100b909a6a585e928b7c08460dbe5b04749d65c62ab028f9a957c7a657637fc9a6
║  262386050b30ef3720f2d7c0c8a8ef5f7e4f3e15e219ffde8515a310313dee26bd29e2751100060e341b7f74fb5ce9a6a9419c1796bbf44b7e12bd828f58e351
║  352666a2e100ec36870c01d329933e49acabb7c2c869338394f485444a679c715a91e84dd8d62a01c51154880931bb81219581653cadf5e65f7d821958506744
║  0cd7391b3d448dfb57e982130917e10105d5e77273b4bd5b63ce6df406cdfb349137d25cf3b55c07dc4d3b6d4b8327591939054064d2ad1b18afa81f4b4a290c
║  21a66caad6be8cc0e17f1ffd84622b785bccf3184531764c2c6b9c3c3cc7ae7523ab90c746f3e396c156f34188f9b5d99009a70ffb840bbb8b09109bce0cdadf
║  deafe17cb01d84f75f7e39c97bba1ffc8e19991693c23aac8e209911357b284020780e16f04cefa7316048a31a65045fb55e16bf5bc492f8c2c5f1202941bc04
║  facce4f8878c59773228cfa6fe2763740162eb41b4a96c1c1091ff0de1451c9925915b2abd33e05372c89751cc7aaad170b8e12512422ab879b501a02858a4c6
║  cac3b31461d709365872a06c0e8e997b4a57f520978e626a619169c19b510eaee6246529e4872c180d87a01737641de933ce1cdb633b8b562a864ef462c6365d
║  3d7c15e952db6eeffab3e898b50164f4d7a9886a6e665880a6b25ac015c27d1c0cd78a36ae5de5974149f6a3c098f415eb0dfa9fdc7fa68ef5608ad8342a6b0d
║  72f4c614bd02d1921784010225e2fb6d5a06b547fce02adbd9ca705536887e1ad88a9e61f1d7c5d8db906632c6977dde9c83baabab57b6000ead96a5c95d76ce
║  7ffe80f47a5536df68d903202c7ae694be541f4aaf012f85f64bd2636ca4785960727aadb037a7b678aac088828745dd1de2a3ae44f971cb13bbb94a199503ab
║  459fe3c97e54b084df0f59af25850192dc9f248bdf622a2134efd520a2d34df055ef377ca99552ee5ff7ecc9b477b99a43d16d2fa0d12f3ce30fb16e19f78e9d
║  1582ddb193b3175a423acc2e1c3517c0d6a8bb805de66f66c2a8b608ba2386ae952e300d6ade94bf2b030bc4a5efb4f79485f1fb1d6d5fcae21f478dee09f8ff
║  edef8c96c1760ed5f22e246b1e0c5a572359df58a36f49a3cbe94c6669d7dff79c09dd18f31463c9c845629a10bf935fba086a306917f224e438ffe9dce9dc68
║  72bfbc970239db7156775c3205dccbcac201b0b61405e7c9cca7bfdd75ca6ae0eb14220639edce307897ce6bf975c77986b38ad735d2fccbc4fca24449dae657
║  841ffc24160125c173c63b6e3743c08d6fe204e857a162bd81885061ff3f14e0eec4bef5a33b3b10bfcb66e8780b0dcc7ae85363b04bc2b5000591e6191bbf57
║  18158d56a87a4e2b07d6a0cad66b72045fd7f19ac1e21dbcae1d8f4ded748a6c17dfca5fd66abaa529fd84836645e57ca80177e37e6ce9710c2e3b0bd8adfd67
║  1ce67583b38d872c7b001f77227337ab8b242ab627126a0a05a0849190419dc17b74e14a212aa7b0ccd3c599a1a3ec389da4c7f6d13aab3e80fbb1bb804a5ef7
║  ba36e4a1c4efb4b6fbba9f8f5ccdb46455d345d1576c2aecf4b8f5271ce6d9bb1255a57c234f929f1377908c5481e549c96b13ad38af0496a58b79a2b784cd92
║  8dce233095aa593c7cd5aff29059cabf886adf2e0ba98f70c1a9a529e2ab0d3d1668526e6dae1c0c18ab3a07393e8328c6a798ebeaeaa3196dc4bb10b0d02c83
║  ace160a2570540d7945c8ff5bb489c9166c6beed3a34cdf557a822e70820285921db937e92a318a3085a4bb73368560b24854de72e3275e428f58a7291866f15
║  38551545ae67f6ad3606763a126422cfd01efd9fb6c4af9beaeb4b90f0773df395708023776fcbd7a92d4cc8e6a8f254758ee6dbeffed1e66d162eda27af7eb0
║  096195ae82d0926767bfaa882b8f33c9f0204e1be6564c66172dc79a011ae952d6ef1b63533be891fdc3dd70131f47bd7a89e6ee57a025af3c889c0d7ccf45ee
║  4400d2589bd0eb7459fc12838ac0af67f693a7a8f6f41f5caab9636efe4f7518352986bdd722e9c24308e8660e47ae3f9ac662228333c5b64ff2828aca8cd95e
║  c7d829092952f64d63d9d2c8787a5055129c75e39f5013579a5ad52742aba7d48f571d931fbaf85d77954b1f5ed44acb7ec5b87dd56b6b11d69e4747c73ae530
║  f92aad25a79fc96afdfbc9ab3407903662b1d450a9800aae23112e9ea3815d3a828b3577e2a9fcb1899ffda926924bf7fbecaba263c20dab4985f9459903b98d
║  31628dadd220713ab84f59c4282a70c37ae6c00ce18cd4a2b099562fb1337a482008e00211473fa8e5e278a26701d59ef84471933a2f6e1d3bb1affdbc1dcb4e
║  b4296993cec72300ae021d122f1f55e96d2dc00497acb0f88648b6f24e82f08b55da1b0f434b99e62b14f9597718ace29a577da389e42ad63abeef12fa129584
║  6057300b65b67511037ab36d55a5d3130cf35fdaf58f7fe5c5be6a787b1a2b8de24ccc4c41a788129c182515e5b512607511305df6297ca0ce47737c4c604b69
║  0f707cb42b4396ef15da0c02063736b86c147dda8573d4dac1a43605ae15d9ab80f3a41b3d8532a18ddd2dd02ef0b40aaf221165284d1355f630418e592bbfa8
║  287ec784d0413fc798fcc470928fdb6893b375c48d4d4fa18239234686256ed5fc97b88c1505af15d1097fd18579c8705b31e6d9ef1ff5bd50f2078f8dfdfe40
║  95ca21f270f1ab948d3eb3c6098bf9f43a51a7db9f5c25590fb4b2d1f3798429ca716d81fdfef0ee5e1c6be490774cfdd4b0107d3370c620f1bed0a249f5a329
║  ce64616bf2c9ba464c62a8bc96bcf2567573ba9f0d24fa8aff0a30a5b4731298a4774d3fa56778efd6e485249379f8b11e8fa6c3b7aae1260342b8894422ff3c
║  5e91cb49b98dcb203d257347d293179dce145f6ea3339a18e67656df47531214b78f4974619eadf8860885a1b2ec8137c1c1f5009ffa8849a3e80b10263f8dae
║  42ecc53518ad22dadf76005ff7914aa0339979504ffcabffab2e77ca61ae66c53c3d7657293a02bd478595acb95d10f1f1b323ecbabdb7dfc021be7bb2e1b128
║  585b3c30a782c23451e8c9c6bfeba34c9125c2ff622d2ae93ff728f2154f38de9735139f91c407c03766eb793456cf42638939ce0f8f5cb4ff7d0afcabe49a8a
║  74fa32215ad7ccd8cc2fab59c1dedf03b4fea4787fb56e2a18ee37a3cce932178e489e258e68abe0d71d68d2c0954c541cf9f55915e21350a14013c50758c7da
║  aa35e112edec5c5174bb0c3ea76c9597bb48b255afaef069f6d0fdc17986bc29a39153c1ff25326fef3f9e22a9c366bebef4b180d857b49175ff47dfb681371f
║  eb37b54bf40b33d1545434f882f31cc70a86dd27deff08b8a7578d04e3616a29d609459d3ec91accddbbf7f4f163009df5c5a8c4168b4f4bbdef3b6afe119a2d
║  acf0b58079866f42d846794cd90c1c8b6730fe105d428be321985d6bb39c2eba2bfeaa031012ebb498b0720ef704436edd2e4f72a8f25205bf6b8e7ad8dfedd0
║  3dca4ae116c95fb441a247f232236b5b99161725a7afb757bd270f224e63575db1a33a58b72031b59bde6732a48eda8475bf438174fe44fbde9d86f0a74b099b
║  374013c7984c9535d3c3dae31f67a89eb578cb1236997c0fb655851254fe584b33bd4005a2f4ec8c5ea99c4fae6c5fb3a5cb6ebd65dc203fef50fa799d556f96
║  1cf24d953a381020c6fa4f704afb5385510d63eedf00d390eff3242729a9c68687db2766530aeeaeb40447a514458fc0f5cf175c2e71f84f8f06f7ed0b2fdddc
║  8192a6aec8154e538dcfd6f4f80566ccf108091f21494a61b5f3034b8c96b4bcc804091f3c525c76a1d5dee6f010113957728c9fc9daf9ff025965779bd80000
║  0000000000000000000000050d111a212d383e
╚═══ 1 ═══╝
*)
