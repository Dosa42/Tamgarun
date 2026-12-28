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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b9653b7804596da019e0098d909a32fb880d6f29702f19f9795d14ac020a6449a54ae367839c57b32c434a47a93568dca3780bbf9c852cc731359cdd2db8ce03
║
║  7e8ad01aa25d536b7b38ed5f835e86b4c1be87e54f7e3196c28528aaaf0f9c05c23e8dd79c8fa29fbaa52b307c10c3af536622f0eea9a832a1b4a33f0e8485f2
║  b2124c82aabdf8e53d2f80cb6c0974084ed178942db725fa257622fa7f5195c628c797c8135fd1d96317daafe245103a32e90fdd5fc5648d24a869372b5c216e
║  6e494d72a2e4d1034f3e87f6ac0ef7cdf5d050965a57da355f3f4f66eb785f840cd85f2894408be96ec38e4139979fd142b419b4cd618aad5e8abf60848d3336
║  457d0819098ac7bae0f5a1593a5a74a669afbf3cdc0ebb15c25c5c44cdc2733256d6b2a153b5fd71eaddaf9e5eacaec149dd275652f1d4df22e7d158e834e260
║  7a13e05b637b3aa269a75c0d1634d668763b86583a1f2ec9a9319dc41f965824e755b25aae79cd253153b64ff655b64d2a63a233669175202c0e510b5fc66974
║  d27b9d2b01a33d1dd72b117fea382adb6efd44bc792fa1ddcbefaa7bdb165ba0c666ffac4631c6bcbd6badd1833ff8150539446b38483a0d963b72bace50fbfc
║  dc012f4b6d08a96f462720863723dfa180a1d5df37bb19a385d35f5e2ee7f6c3a4bec0e5f0f2469a3b6b2b05715da83bfaddda9f5289546d7d68d24b016d984f
║  f1fc13e34869d0a09599c4f95a425c9286c8a09e400508b1002c930f63bb2e8007362eed67f2b642771f5619edb7c23de464ed426283fb0c0e7d6010f0ed6fdc
║  a1637b0d32e8fd39d71739a81145e3d60d83901b7e904608fffeb3447c78d16a30433b646c0f8b01bd298549c0678658e0ac33685b3fed328248ea59598242ff
║  4cc0398e011bb8f377bf30f09310682038b3be30b820d30406cea11226a88383f525f32f7b843154f8e435c6f9b837cc52deaa85adad3f67e8faf9b00cd0b3af
║  80e32f754d939980003507048ba74c839ae4fd40b02fc41438925d8d5c7297b0eed137de22a90cbf45411199748af6f0d2eec1d212e6d33b7d610ef9b9bfe436
║  f02fddaa049c1ae04d60d08ff60fc09f51e767aa0a30cee8c470d0fa630b6063490de81a557c6cfa77d5f9704a45231784ada00ace04a8748c62bf1f6e6f2ac5
║  c5b65bdd47416f120051631e61aa65559b3bd282a24f35e8770af55d141645c7025d8cd18f53ac5448b5cc1ecaf43b1a12b4ed195ac9ea094c9ab1ee5a2e66cb
║  c94f1cb8033234539fb2ea1d11b67b8ae3632d3e3a4a49b2ecb1f99097af2f3380768e25bd8f1e3a2d5139422eb0246ecfdbbff1bd59521da588f9936ca89ba3
║  0685ebe9777fad382f12450be73e574a9c6dda93f44814ee282cd9b9949d8b15693bb3dfee7e634e75c174700606b27dd6683e4303932db0933b4262bf71e992
║  e0d3d95e0813f48df8fc7d2df197d6dfd55b620e615b6def985306a24286c4af4db2a91cca04edc989102ca630604407a2ad0e53385d849a0a877963611e97ce
║  bf4a887dbb7692ad37d319877a60b98e3b837c83d0fb7da5bed9a3adc5df30a719398f36b17720a1f8ef28421d4c41c7b79782fe2fb1af3ab1ea6ef8a16d4693
║  5c42681bc8a2f43d457d6fa0686e94a410368cfde43b0366e8bea7a0de61e922c5de5b3468fc5ce4823daf2f7f180b1d88cdd11ba6bc8a30d5ee4e9386c3ae5c
║  5135da0c834690bcfc9eee06ed741b69ef908895ec6556cb594b0cdcdfc1db8ce5869a85425a6d37295e71de3e596952aded58d0e7eeadb27e8a74a175532644
║  41424f09fd7a383cb8c8f5a26053273e8b4c316484446c55adbb7ddb07ca36f943fd950b6fc38700dbc63ddf17ce9d0f4995494635b853db0b2836e21a05e791
║  dfa7bf6b486d70ffcaff089fc1049ac2491630ea1d6f60ce4987c1900a10395171147d9ff72c69029505006dbb1d59f0fa0cef28d69483669a7699334a88fdc5
║  6c1244c07b63600005e0cad24b633115ffd3a763afabbb6f9b18b0b23cfea743fb336646119f17c22cc3322b4d754486efebdb17bb6edfc15d7431c069067b17
║  24a58dbec5b5c45dfe115a052838aeafc933ce21a63aeff2aae92516e17715de1c72a96916a991b0dc8a47f7f2e33ff1614e4f98a5bbd29703cab3ce1987d75a
║  674a7fd68058b13a32c2177635e7d326b0ee7dcdd4abc4c6d7520ef3e47943a71a351536332823d61d53e545e198dd88759338ee2b092e11a62eb31f506eee30
║  6c7c963a8d401d444f5b5918a94f833469623db083e53465cd6b6c8c791ed6dc407dadf5cc5184589cac70457c42bba033ffa469ba7a997a258e90cc74fbb6f4
║  d67d61cb45f0f0a0c15615d6060d4ffd0e82105ca42d0e826b3699364fb075b7b6793c3c077b29174c1c800823fa9a72dfcd9c7d32aafb506f37721d2df49e99
║  f3e586ecf23a921d1ae40667eac9a3deff0b0b25cb901483488e62a0608601d58ca2d3217821406dbfd0994e1a03fbbaff32587afc3b661bc16b5f41885d6257
║  b811c284df127b518ff254fd6e299d74658845b61a94f362a9a375b4190442ba0efca9ccd444e73c4d127544a357abb1c81ea1c01254d5803f1bf1ea9b033384
║  799d4c12d8595df3bc2718277cc7dd70baa6bfe1a94cc515636765aed9867876a05d8779743e67bc704f99f630cfa21af8cffccac67d029f511c607ab22508ae
║  d282c11db181dd7ae8102b376da588909e0bc98cb1330f0c155fa22a5c9c09bd479eda6839c03239e5a0b1b8b75825c268b0cb74ff4d268d1f3ddf28f9a14aa2
║  909c027e4952a0e474061c58abb3c2c1b90badbb40e8363fa112be9dda626c83e22bb5222d3cbcb7bf26a5d7f5968ff5534b65d471f04f3c9ed9fc11a8b84c4e
║  08001738fd1d886799f49231edc08cb46e2deab13c9e38ad0135e77234b86b0be7f89bbad1e039c6dde28faf998936ab47af021474e39c7814311add92188a4d
║  dd7e66e7bf7cb1a0b9018b369d8059482b4332989592fe5330a25cd85793d0491303703733a3e034ddf5c295d8c4ad4bc3c2b8c3cb633fc9f7a058f29e9e1670
║  f6ef6e258d66d8099fadc943b5af208ee59a02943693aac30acc4d5c9f05e9fda94cfae365d07570ba6034b1c7f6a8fdb4dbd75a091b36d9051d254bf2dfbf70
║  5923970aebe85f6f7819a06194086f0757dbe14df93c45f5f87100403718fbd458fbb6bce19a99fdc2aa12e6946bddac0ec7f8515c8c61690948d981adaf9877
║  dfe2fc344389643d999f3ec0b7fae13afefbcbd4489f7c3ba8dca8bf247deee8a6498b50b1377d264c7175225392f655ff4862dafe3e5582b7032653f769351c
║  2f26a4da5b8ae787d677cb691e48001cb3e468c01282e06a336802d7bda05578581e73238f7844c5f7ab870e1797a0aab67c1df59b5bb1484a5d46b3e2432bfa
║  3d346b1b359891a943ca902afdb9e95a5ae0bed87bbad0751efdbb09bc3c9a759a9024a64f92b455f7c8dd015887cfc167ac7551dbf04d999ba48a5070d91a50
║  24fd46605c78fe736df564aa22db623f0e52d6cc3fc9a22ad920d8c1ab7404c94b1d56eb33128f5891edf0f476b5e3e10c6f8f211d3f599066a708d8cb2de428
║  7d28dca57dfa6d1f9dbfa7b82984372a1f57852b46c66037f1cf6913cffe21df1d5dfe75902e737c4fe8ef979dc2516e544375dff0326b4919eae4f19dd31c77
║  cb6af29490ecfa44551afda2b7f0cefe2ac30c004f4fcfbd5ca9fb0844ee27475e27d95215d0e5d9efa16e884c94ad5873bc40317bdbf585589427618d565815
║  4b3e7fc75fc715ddf5c9e6d6bd01cf5630b0493f1ef2119a2e0870b07aeb6b066d3f7d3d40b201e1e88f7790b134a883a9799420fb96bf7b94ebf00651455741
║  487739e233bd178949e59477b1105839aa1582080410b161ec4a9c1c9583bc7419c1e4357d416265bb837617d5d36e7c92f9103f47f25cd63ef879f0c7861293
║  83649d876e0c5a90743ee8ce45294d91fa5ba0e6ba460ea13875e88d3723e24c05e68356c191a7f9ff31362766830ec8509df312e2e9d7872ac6cd2f0ada8c8f
║  00862898f215b0ad498a5c4fd8ed6a0f4a3f920377bc3297f5cfa4c1a8279763eccaeed1e26039335e651e43702760027dd565ad7c861f1568a2516cc4a0fca1
║  f74828b4b0e6fc34897341dfc52af781a3ba32920746efb7b227eb01daf221941a583b46e4b09831e643ff177b8c606b741f87c37eb912d51157c0a6824c5e3e
║  71e9bbbc5401b92fc0910e62b2ef2f0d5f843135678b25ef0b0ba7d5d01238ad168e0cfe89e0ca03d3c3108cee2910a169ca1fc8a0616a21d5a1095a1f7b3d99
║  2f4e68ec52abfcb460a3127c900e94ab996812d88a9768e69bb85e0e3ce1990bf4690e96b094b2ce595d2814308ef5f781dca3190f07d6f84503393410e7c642
║  d6b379a52b0f54a477619d667f88ee19a6d09375e8b2517e27fbb971d359a8fd488de3987217d7654197ca347e51a3e8276069b763bc8677f788fb707a52ebb5
║  62571296fe3a92dd58cad5134429461fccde296dad989e1afee3c86b71bf374643f63d742fe940035b781f6ad7755c48b48c0fcd450d55ea5849abdb689b820b
║  966f05fccc1e8f557ea371afce359e623b07f84fc3161a7176c5f3efeeb04a7b3f119904b883c4ec0cdd989017252ae1e4c2032b3d8d338e007b6be2e28dd6e7
║  782537771f35522af4e8fcc92bd4be5c6d3acb6ed40443db5d38aab173c181547a6a852df73ec770a53f42590592da113a488005654035be98b5aa43bd26a887
║  687e62e14553efb995e6bc9dc3eb2c84ef477cfcc17a650c4ca8fb57a6a23963812f53fc517ad7dab778cccc608e732c291aeda58af25e0907245dca629caf8f
║  fec326de1082d87f01bf1cd965971ceeab27e4fe717cc56a918995d8dda34cd78af15b30c04646200ac114e84be2baf32d9044036a357663a0674133d70f60ce
║  188f9dd24e7b0328f36f9ca9a8b05d31017c89b76a26a29fa9a97ca8229f606abda194154dd76d73bbb891e6bf7d286f8a3b7ab7e2ff179cd4493b7573f3133e
║  a488830f6897623c709e270b2234e7d16e8dfd9f336c7af91b39395675bad2b64a6ea9899f0d20362ed486d831287396b200d34a34c9d8888b4e58b7b827d03a
║  b4ce492bd5851dc7c0da0b0a2cab57e8b979034c7f6c8b90a0eec323b549275476dfc1fab5b5f2a7e0174227848047f7cf0356848feda398fbd2a6805888e2d2
║  e131088473b1250d3df22d4ccbd9400c51668a1b128d9ab9651dc1d3cdccaf6878bd0b719bbba22ba3d5793b250fc6036dd284b144644bb12832722d93cf7c76
║  e6b74360e300f4e7b3047ec78a8c4287ff885f12dded8fda7a53cd573139d1ef65ef83ab3e3c668143d08fb57357259115c64335337ab7c02085820f0a6c3170
║  6520d237c0b36611bb3b5320d444adcc51668b3f99306c06a0a342d42e6a515363edcc391f85737b805f8db08757aea5fdd1a5e6224ca8eb0fbb0fdf8e47cb67
║  e74f91acbbc47c45cde534833735da2ff1bec1bffa82f9b7bbf5fe9d8b82ead8902f0dbb03b2ed21c78157ad353cf00dd4016fd7a8b1e59ccd6b3015bf39a9c5
║  811c57cd9d8a02a4174cbf25130ee939a6e4d118158700b673366d840844f21ecc48d6d65e52c6b9a40ddf5273639c2b1a0eb59dab981c2045f44a434dbeb3a9
║  5dfb33a04fdf137738e94599422f0ca975ff960db5f2659c79a71cdde03bddb6ed1259a230d93899600f624a27349ff98d52aac0d135647b1ab7d23561eef097
║  bcce60653c215ac9afd53cdc03a06ebe21e1284429eb4a22501862dbf5fc7399af182ba1420f4e175789cbdfedbb3ef23ffd32396c2391c44d62921f8abd885c
║  2ee793c76a79c97e8d15124f011571df8af6e69a9db502c153bb1cddecee949d22c7415c15596142489a61334cc0021850b4c552b81d8a135fed4957f86c49fc
║  489f994c943bf5c3a74df0f2c7083162904b7188a295e05134618797acbcd93b0b588c03a91688210967c40899ddbef4aec91d58e7a5e46065ec8cbd4db156c6
║  dd412fdf6501138e7a9e97e449258d1433279aab075e53b5852ddf291fb93565673679d35d0e705d30706ed08e5a97a01a592ce1cecb990c32f67aa0726f26c6
║  a0bb829bbceb8eccb07643085b884cb0af81d897577e4abec0a384e47d9d7e60994463fe6fe8cd80c647a7a55738b11b01894d21bd9166f225b74e594ebe68eb
║  7dadee9b73ab149c022bb554fe1045c65d26a7d41dbdeb53730e7b2fcbc97c3111a57a1c1d994b87936fe8f10b392e612ab00621db38567ac9a0fc8f7402f2e0
║  21b825b31484d0b7bcfc9556a027b4ce53a842e48188697b09044c3c798930cdf80c5f12290f64c219294a29e22a3013960fd3f36797b919eacc988d79b75360
║  88c94aa8c27c7414effc2463c9bf1584340d164c10977c6342620edfb695e07bc8072c527d8bd540ddbe055980e295c6f778e555685ff74f1c9df03b7987341f
║  189fd301030f465b90cf363b4b6d8b9eb8babdf51e204e536a7da6bbf80f48495264a0c6c9d1ff98a7ea687bb7c7d6dd0305292b383c3f7088c5cbd5dc000000
║  0000000000000000000000030a141d272a303d
╚═══ 1 ═══╝
*)
