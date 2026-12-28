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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e84c01fd97c281b0482491366f40c3eb0aa43c316b7de75edfa38c9786b1dde964ce7bc28eb0895063ff64ebdd5998ff81cc47ae1a898a373c01a4fc942c880d
║
║  3e3d4e819a37a8d71260b717a4f4454663c8a36a870796d37cf969f30f7fd0e7713c23eaf39f555c675128cb0ddcde5de763e68ab9510e0fe457b089a3f236fc
║  d9a07ec91d037593d957b7c93e30f494e9b76cb9560abeb05259468c8e7f5fb749023a9435f84ddcb4d15ddaf735698527f87cd792ab992d2b581be806434de6
║  e5287a9ec713a2c1ac6059d9adf0ce4f9aadb856d15ff526c043727df439c3098c06e6efbc3119d30d4837b17a789a1c1b6e4ae1cd9bcccc1c0b7f4998637186
║  7bfac68b4ba24d82184fbb2524d3a0baeeae87745ad3fef767bf5d5e48965d29a855086311590e5c02d04363f8d223677a2d98218aec86ac78c45e66ad980fbd
║  035a72c2c3ae1086f8caf4d8654e8ca66cba67dabc8e767dd38420445cf2a1a0a2f7e6ddb2339cdbd98131b107e64c88b46d622faa6edf380b2e148485763da3
║  244a602b9b9813633dfb8ee67d8567a5bd247424b46f4878338c1645c266e7c164cb44975d848efc35bcbf01a81a574bc8ba6beca0243720bee4503a7e440204
║  de3c7d0a009bac731926c495add99543f2ebd9507984f49ebfcb2406f1ee7a925de3755d0884d46fb8612bf3c93ea7db3bed76a3caa18f85a641f28051e3dcbe
║  d5b52e7f01d33563c9e8401669101e3157baeac4637378e22a7f955e2686c2912a2f0f226e796c1fd85016421f128fc82dee53d26421267a43bf0c211bb64bbc
║  e8c466ffbf893d380f11de41b2bbfe5bb5edc288f905db355b3e5784e097e26c298ab3688e026147bb098928a632f1cde6943442c263b5b80010eae0d0c497c6
║  00672a0a1cc1fb7e742fdd0f5b48bd5cbb7cd74e47649c0fab29953a00fe8cb8d564f772ff91320ae1b9faa63301b2ece8f844a8296d856d1a3e441e4aa79f07
║  5c7f33fac4b86097d9425628487947a0f9e4a4fabc0de472bb64ee3b373901cf7de0404e28b3161adb62acc161487dfe776ae8ff8abcf4b88a6c93f2fb818a8b
║  b55087df17f6d72e381cb9e286e48a5e372297ec9c82a001a46769cef5e259212e1eca654c90378e08886311fd94e57b18e223c4ef4f098a1dd2c30b83027d3c
║  8892f569347cd4eb5fe8283182bd1ae6914481a436257b185531dc93ac04a93e1995314c992b762eef779924fc2af97942bba5a221770437536fcd9c4a0d1880
║  bd9be05956cbc1bfcfe90f6269842edcdc19e2ac75d8eecd3ea2a3a8e6150a10ea952126ef059b2af186fa09ca0771c3d0abf3466b129fa4fcaca778aed5eac2
║  e565e9a96eee2db43d8b4e17e38de36f3a68a6033e83effe4ce41be0b21070f51c608ec5c5e468d6fc74931f8b54a82d391f182504a81ad56a62f7bf2678cd7a
║  5db49d74d6df789d691c554ace59d107c3a38491078d4bc14ff1aaa92bb8055ef0505b7a12247cd3cc1cecd1a43d5ac8c12e24675e4ab251918e40e80cf19137
║  80eaf5250aefb352fb02b16624158074853b62ddb3db7cacae8c46826500e09156de15d448bfd655e72db2735d6640f59fdac4e9695fa87d2442a8eda782c862
║  1e17a2e73d17ab28d040e65a9388dbb0d76344d5e84a337d65f2ca431b51a51c96662eb118728ff9901c7518acd059338527b67776b80b36743cc7c5de6c7c81
║  c64f242f3c7410bbce63f828fd3995584318e2e1d2c1dacd172502f525bf24b11be404f66fd57fc0f6a194de1f2dff57e489538dfed10ec492ead95a675d5bd8
║  c25e3e82a3548ddf41d8550aa94f57242284a0c99a11bcc560416c9b8c4f0bc87c24ec9576675bab7d2629eea81f650628c9e5d8e359a4f99e934519d816ad3c
║  60ecc22617b34ad8f476eb1ae7d260c71bba964f37b4d0cc7dbd060315f266febd9345000f863ebdc6cf4c6d1ad776a766cce2df28714073d7156baeed0f0f1d
║  fc120a51dd7f12b5b2d4eb1fa32730ce564de49580fa5225196260b3b956c65b651f8f198d4cecd16b30c9ec834debd57c0376e714e55006e443b065112f1629
║  6f5e7d560ba50142e8c198a1474420177c17448f2c50bea8a36e75269b36cf917d7878b86d0c1b4cb055589dcb9c5a1cc59df29629c34b9c4cf2aba99d1d71ce
║  6df1bd8861e4273ec86cd8268f4e8e0758447d03ae64db705386bc8db48e97eedd02939ba5682e58cee80ed991428dbc9f23a60ec8d3fdf931f1976a5f8d4ded
║  9a164d04944496a83f0a823b1199441850ed7dbc290ed465bd00428302831c919ba4554a8b75e31129dd1e8254bd9e7b80258a7af255aa5b29d0e7dc8cf28ff4
║  9207198b2a0c26d1c4b99fc43a392c6bdab59549489b421a031ec7019baf9c323be4ce9dd9ffb26232e0aee701a8f7fd52a3c267b883c57910dbbd78feac69a0
║  be0273ae400b82d7c0219bbbf1246403718dcf8de27e3118ddca8ad09039246563a6637a5eaadadb09bf51286e67a7ac893eac51a872c743037dfc5de173aba1
║  3596b11720e3185014064aacbba4108cf3f45e49af8d94a6f18e96a3b661e59e17ff59fddfdeafd4469fe83ad600182298025fce103c2edcd14fc91e5d4ca805
║  8fb8501bc57f1412215bd001d68662ce5fe46eb7c26219aab6832843bb58189d76b1fc4d5919b7fa5642827b338822e55eb18e9a37012cdbc7aef6c9ee3ababb
║  958e5eb34b8ebcadbcb89788002b01041769c2dbd9d4e9fd32396f5c7ce90a8dc3e5fa6a9f4ff2d55c8255840b265d42a495c5aa4c90330b6e133aace44fbb9c
║  fa70bea8a20177370cd721bfdd0e86a7c7bf1560b31e1ffaaa12cfcdb1d9cfbe05e54ff978b070b4f19a1569783adfc7ae6adcfcb9b16d085c2bc600d726754b
║  13a485282fa85bd70b732064105108f65a9b7c334b5d12ed1d3b8876a06f5212308cb307f6ae0897375d78f1d1c618b953380fd11a2c23415e7bf73635c0ffed
║  bf15cff518217ab7c92902cfaa0499b26f20f89aac413be07afb008ddc9e052a13a64a51ae3128b38dcfa77b17bfebbfe51806237789c06c835c6be37e9ca8e3
║  120537ada73267c26cc331e3f5ad3e4f09314bf325f9a1b780a7e133b622c23f12cd68ce7851191e15f3491a5f0de55daf761fd29fc179ab4a5b02cbe433f2a9
║  48926fba0783ab3d1de43d3dd79a4b07ee01734fe38b705ecb82c45fe67e82f36cc637b27d1f17b677283c0b7caa37e7cc3ac60642e8a7a1bfb89dfa3f4e2862
║  cfe9018384a2ee98e2e859cecda8f93206025921815351102b06cbfd50b876e6ed3a054138845141ffca3401a8bfe86816ce1f6da86826024410baff89d17b10
║  a077bd260ac3fb1cb9c88695f43d282de200df3bd74fa618b1fb8c54055d79789c28768711d7d04a2f9af3da545699aec4caeb5a13aeaa9923fdf37de4c92c43
║  989388bc91d3aa2e115a01299f130d261b2056079cd099e521650bed922ff274761228886c36557e9310a3f87f42b8cd9a0ac2b9c8764f0d844df9dd56dc6ab3
║  6853c6e81840a2d31c3eb7c76a2e4199d5b0dbbf5f04636abc994b7276c03d7b1313a97ba5f605b4cfe4a47667350eb13a69c5bec009469b94a1f213613d9f55
║  9705098c64a1258670b36b9bccbf57c6f2072ecd0a9e240ddd7b74c609794016766a340869bf1cda0ed02def78784177eccbecc47daebdabd66002bc95cb10f0
║  2da04e15708722230e2175757af94c15d76319fca3852af8d7bb9051ff8350f02456a4259f36225f061b502a0c3491cb17f06c836fb8a2100cb6a043fad15a39
║  d1698a00191627ed683f6dfe80fd236cc59ec8f4e2f03aa57689186568ad64568b25fbe5c8a7cd431782ce1da2b648150c5b1d6ba1c3bac6574bc9c88e27051e
║  e108943de650befaa8c170d01c09ce0cc665b193a7daefa89333b053fe2588f66592273123a50177c67e85d2ed6b252783e861c48bfc0ea994b0a9db9b067f0a
║  6f932aa6360a3e51f18e80f851a6aa3ed64627638efacd2f60efcfd5523d26e5941c2290fe826711157312d62267641917b8760a215a03ffe5fd648118af9c77
║  6e4c52b8a21edcf5fcbb48418d27dacb306fbc3ecb6b055f47347f5a69af26b7e3498401fedbd30fca691337d9c6b110bd33724d0dc87016bb44d203b84c8cb9
║  534e2b1f540807ba9d83b0a467ab019a1916cd37d66595f373b548d60dc5a2db1529ff531d4971674d1822b46562949a3badd2e0791cb65ddff2d325f83d2963
║  d8a76b4ab3d6bfc7c370c25905027c0aef22512bf8eb6dc479116de68f1e4f7e5c63cf3ce21452b65104cdbb3c1d3525fc6497035939f566d0bb56547372e4bb
║  5d24d44a806043f7ae3d70a12214a0f601b344578d71fd2265d4fcd5c35468ba56c0ca793a31c33e18a1f9eadb5991d527dd431a1f6660cf9f5d84bc8e1cc1b0
║  65c1173e3970e11ad76f5017bf1d14d8e8d7c3a5b389060321ed33765b63c5dbeb2337db7fd28b871b24c9f01ee77630c816fe9d59c91b2d28b33a0a90c6ed95
║  f639db639033eeffa86dfd892fe2df4d2619ad28dfd7fbe32bc0aa44000892cdcf5cbc596b0d79a5d30a5ad8163ba36bf6f571ea65276e6de5898dd1b6bf85a3
║  04e0ffa18dbcd0ed73fa5890a9666e150658eaa823d8da87e1fb1d82aed36e4dbdfd0558405e07690eb8512ad21de29e99891f9221bebeb7bbe3189b4870c233
║  9262ce40bd8d95518dce21ff49e5e70dfa9cf573dba10e766a36800ed9b7d23a4045e0d81dfdd872d1a3a4366973b3da192ac05c1f42220f8300520a99005f28
║  fa03bd54882e736b3aa872c79adcfc10e393fbd8e69c66cc3f1ed91b4fa433727c970a7a5dfb6682f8e75e2c0cf6743dbbec95aa1a8bfcae52e118ac754239b9
║  4a8aff1bd5cc73a7983636d0996beba68ab27a29057a85052996058d0db072bd99793949a19bdfe7c026a7fe1e9cfe1f1356c58457de351a26553c41481f52e2
║  20484224e708ed3bde74a59cb272b53a45b319d730e6736cdbeefdc610ce86511fbd002549c4b1a3bdd9cb4ab956b469a974f5dc7fc8e05265a71cb8fb7cdb67
║  f88cd58c43cf43d1f7ea7d994db9ea745da46640534fa616335eaa31bc7d4c75f0e5103a061315d5da607eb7e60bd050c4cd99300f5edbf2b8182f03855a548a
║  46b7a599df98416d43735e95f4c3a3b1b4811f551e2cc692a7e9b7458e53d82ab1582bd826ec6d0150d62811daa2290d15b611dd809b2715133c618447185a12
║  b43124cd69b11f3905020259d19691202fe14094051fdce52da4a61245b6aac82b0a098311148c7693e94f044a13d8232ff9cc170547a8dbcddc512e2bdb2895
║  9b1d5845413b72b582eac37f460bda61d83708574e9f7883a76e27e739a934c1dabe0b0935c573704ca0dd2c357f684a59ff80171ebccc15b921c35096e25aa3
║  43217bd02b8f5cf6cb0f07b894819335581ff80af58f5cc982f3f7cbbe6fe88cdfd48edb481fbaeba9f0ba4ae94ced3191118a74089eba59d18116a688c060ff
║  70c53d15f68051e263811c68a48fa615d5f4b0840655918bf39f4aa6558b0d6d146ab695acb1bcc41c16342ebf314d542e2e96a7abbb53a7e4454f40c726f56d
║  4671f3c8f504c0015684f124c649455259661f80f031a1fb1be09d7055eb768cab09bd583b2de4f1b687f94c6d95c7ff770f8ed0a11bee93b70a290925ee5f65
║  d7cf8ed7510f05708e2ed1cee0eefa71d4fc5f32ff60d003e92f57ab35ac3ec98da3ee113b9eae892907577c25ad94f929fde4c5fa785f8385a2871944a832e6
║  ca9b59a65fbd5c2aab52bbe02b2a4b162bd7f36f36aa754490822ca9cad2f30d1beaf44b8ce8839739e284fb59e1e979a81c9af9a6b85c53e84452b0d4e013d8
║  c5362515dbb6443f76edda4b2668c3278f756148f2a06a20dafef81ac8149f47028b9896ff79bae27c0741aa359d5d2678bd9f7880f7c7fd79d7c157be552832
║  6ed263e8db91b512e961286f91257eebbdc10b6f46e12d0f0b9fd3a958e98829a36bad3633e5f3ee929a2bdc7ccac2ae9519ddb290d994065626c397b56e8a20
║  5c6d423c7e20a6443dc0007072414aa262401917172899c3bf434901820e32be2f7e8b8c4e5362977638f3dbcf0d771f52e0a5cbf41f69e10ccf9b59ca16440e
║  e972bf0dd68add2d049c4caf7e0d6e71f5f6890748b01ac4d21e56dd9f4ae125920070cd0ea19648c7cf59df3914c3abb36fa68cb5b3a2aaf334c85833822a63
║  9cfcb88c56e58d0fe3b520d1db094896eb48384a1654c7e9fe93c4660aac47f78e545de847c5a4a923c348d5c105e01bd740d3e19bfdd65e33787195c223afef
║  fc2c17b9ccc1810cfc6caa344dccf4d5d96751d3da80cc17e16f24baf577ea6b732eee0b5ae64356f3dda4e614ba03471d1d65d4035d88dbc5017d6dfa8877e3
║  b9066260bfb7fe3b3e766036a1704873805014c73519ea126443cd98f62be8599f017c916f0d53bc790867ccb9004ec8503769daae1b3b88fb61a9844eda0f28
║  719aa9aec1e1f786acc7cc042d3457e4e6030c656aacb0d1e8eaecf130a8abbbf2fa171822536093cde00534b4262e54a7c20000000000000000000000000000
║  0000000000000000000000070b111c222a2d32
╚═══ 1 ═══╝
*)
