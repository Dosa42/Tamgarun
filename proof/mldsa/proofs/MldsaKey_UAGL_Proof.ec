(*
UAGL ─ MldsaKey_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Keys of ML-DSA-87 and ML-DSA-65: the eight functions compute pkEncode,
   pkDecode, skEncode and skDecode (FIPS 204, Algorithms 22 to 25), and
   decoding inverts encoding.

   pack_pk_*, unpack_pk_*, pack_sk_*, unpack_sk_*         result, frame, bounds, termination
   *_eq                                                   the same against the procedures of the specification
   pkDE_*, skDE_*                                         pkDecode (pkEncode k) = k, skDecode (skEncode k) = k *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaKeyDec_UAGL_Proof.
require JWordList.

(* ------------------------------------------------------------------------- *)
(* A block of a list                                                          *)

lemma slice ['a] (f : 'a -> W8.t list) (xs : 'a list) (A B : W8.t list) (o c i : int) :
  size A = o => 0 < c => (forall x, size (f x) = c) => 0 <= i < size xs =>
  take c (drop (o + c * i) (A ++ flatten (map f xs) ++ B)) = f (nth witness xs i).
proof.
move=> hA hc hf hi; rewrite -(JWordList.take_drop_flatten f xs c i) //.
have hF: size (flatten (map f xs)) = c * size xs.
+ by rewrite (size_flatten_ctt c) ?size_map // => b /mapP [x [_ ->]]; rewrite hf.
have h1: c * i + c <= c * size xs.
+ have ->: c * i + c = c * (i + 1) by ring.
  by apply ler_wpmul2l => /#.
have h0: 0 <= c * i by apply mulr_ge0 => /#.
have h2: 0 <= o by rewrite -hA size_ge0.
rewrite -catA (_ : o + c * i = c * i + o) 1:/# -drop_drop // -hA drop_size_cat // drop_cat hF.
case: (c * i < c * size xs) => h3; last by smt().
by rewrite take_cat size_drop // hF ler_maxr 1:/#; smt(take_oversize size_drop cats0 take0).
qed.

lemma part (A B C : W8.t list) (o l : int) : size A = o => size B = l => take l (drop o (A ++ B ++ C)) = B.
proof. by move=> hA hB; rewrite -catA -hA drop_size_cat // -hB take_size_cat. qed.

(* ------------------------------------------------------------------------- *)
(* Keys and seeds in memory, ML-DSA-87                                        *)

op b32_87 (m : global_mem_t) (a : int) : MLDSA87.Bytes32.t = MLDSA87.Bytes32.of_list (bytes m a 32).
op b64_87 (m : global_mem_t) (a : int) : MLDSA87.Bytes64.t = MLDSA87.Bytes64.of_list (bytes m a 64).
op bpk_87 (m : global_mem_t) (a : int) : MLDSA87.BytesPK.t = MLDSA87.BytesPK.of_list (bytes m a 2592).
op bsk_87 (m : global_mem_t) (a : int) : MLDSA87.BytesSK.t = MLDSA87.BytesSK.of_list (bytes m a 4896).

lemma b32E_87 m a : MLDSA87.Bytes32.to_list (b32_87 m a) = bytes m a 32.
proof. by rewrite /b32_87 MLDSA87.Bytes32.of_listK // /bytes size_mkseq. qed.

lemma b64E_87 m a : MLDSA87.Bytes64.to_list (b64_87 m a) = bytes m a 64.
proof. by rewrite /b64_87 MLDSA87.Bytes64.of_listK // /bytes size_mkseq. qed.

lemma bpkE_87 m a : MLDSA87.BytesPK.to_list (bpk_87 m a) = bytes m a 2592.
proof. by rewrite /bpk_87 MLDSA87.BytesPK.of_listK // /bytes size_mkseq. qed.

lemma bskE_87 m a : MLDSA87.BytesSK.to_list (bsk_87 m a) = bytes m a 4896.
proof. by rewrite /bsk_87 MLDSA87.BytesSK.of_listK // /bytes size_mkseq. qed.

(* the vectors of the encoded keys                                            *)
lemma flatK_87 (f : poly -> W8.t list) (v : MLDSA87.PolyKVec.polykvec) :
  flatten (map f (MLDSA87.KArray.to_list v)) = flatten (mkseq (fun j => f (MLDSA87.KArray."_.[_]" v j)) 8).
proof. by rewrite /MLDSA87.KArray.to_list map_mkseq. qed.

lemma flatL_87 (f : poly -> W8.t list) (v : MLDSA87.PolyLVec.polylvec) :
  flatten (map f (MLDSA87.LArray.to_list v)) = flatten (mkseq (fun j => f (MLDSA87.LArray."_.[_]" v j)) 7).
proof. by rewrite /MLDSA87.LArray.to_list map_mkseq. qed.

(* ------------------------------------------------------------------------- *)
(* Termination, ML-DSA-87                                                     *)

lemma pack_pk_87_ll : islossless UMldsa87Enc.f_pack_pk.
proof.
proc.
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
by move=> z; wp; call polyt1_pack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma unpack_pk_87_ll : islossless UMldsa87Enc.f_unpack_pk.
proof.
proc.
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
by move=> z; wp; call polyt1_unpack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma pack_sk_87_ll : islossless UMldsa87Enc.f_pack_sk.
proof.
proc.
seq 3 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (64 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 64) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (7 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 7) // /#.
  by move=> z; wp; call polyeta_pack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
  by move=> z; wp; call polyeta_pack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
by move=> z; wp; call polyt0_pack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma unpack_sk_87_ll : islossless UMldsa87Enc.f_unpack_sk.
proof.
proc.
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (64 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 64) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (7 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 7) // /#.
  by move=> z; wp; call polyeta_unpack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
  by move=> z; wp; call polyeta_unpack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
by move=> z; wp; call polyt0_unpack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* pack_pk, ML-DSA-87                                                         *)

phoare pack_pk_87 (_pk _rho _t1 : W64.t) (_m : global_mem_t) (_t : MLDSA87.PolyKVec.polykvec) :
  [ UMldsa87Enc.f_pack_pk :
    v_pk = _pk /\ v_rho = _rho /\ v_t1 = _t1 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _pk + 2592 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 8 /\
    disjN (to_uint _pk) 2592 (to_uint _rho) 32 /\ disjN (to_uint _pk) 2592 (to_uint _t1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t1) j) (MLDSA87.KArray."_.[_]" _t j) 0 1023)
    ==>
    bytes Glob.mem (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list (pkE_87 (b32_87 _m (to_uint _rho)) _t) /\
    frameN _m Glob.mem (to_uint _pk) 2592 /\ UGhost.safe ] = 1%r.
proof.
conseq pack_pk_87_ll (pack_pk_87_h _pk _rho _t1 _m _t) => // &hr _ mem safe.
have hz: size (bytes mem (to_uint _pk) 2592) = 2592 by rewrite /bytes size_mkseq.
split => // -[_ [h1 [h2 h3]]]; do! split => //.
by rewrite /pkE_87 b32E_87 flatK_87 /= -h1 MLDSA87.BytesPK.of_listK.
qed.

equiv pack_pk_87_eq (_pk _rho _t1 : W64.t) (_m : global_mem_t) (_t : MLDSA87.PolyKVec.polykvec) :
  UMldsa87Enc.f_pack_pk ~ MLDSA87.PkEncDec.pkEncode :
    v_pk{1} = _pk /\ v_rho{1} = _rho /\ v_t1{1} = _t1 /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    to_uint _pk + 2592 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 8 /\
    disjN (to_uint _pk) 2592 (to_uint _rho) 32 /\ disjN (to_uint _pk) 2592 (to_uint _t1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t1) j) (MLDSA87.KArray."_.[_]" _t j) 0 1023) /\
    arg{2} = (b32_87 _m (to_uint _rho), _t)
    ==>
    bytes Glob.mem{1} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list res{2} /\
    frameN _m Glob.mem{1} (to_uint _pk) 2592 /\ UGhost.safe{1}.
proof.
proc *; call{2} (pkEncode_87 (b32_87 _m (to_uint _rho)) _t); call{1} (pack_pk_87 _pk _rho _t1 _m _t).
by auto => /> &2 *.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_pk, ML-DSA-87                                                       *)

phoare unpack_pk_87 (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  [ UMldsa87Enc.f_unpack_pk :
    v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 8 /\ to_uint _pk + 2592 <= 18446744073709551616 /\
    pdisj [(to_uint _rho, 32); (to_uint _t1, 8192); (to_uint _pk, 2592)]
    ==>
    bytes Glob.mem (to_uint _rho) 32 = MLDSA87.Bytes32.to_list (pkD_87 (bpk_87 _m (to_uint _pk))).`1 /\
    (forall j, 0 <= j < 8 =>
       reps (vec_at Glob.mem (to_uint _t1) j) (MLDSA87.KArray."_.[_]" (pkD_87 (bpk_87 _m (to_uint _pk))).`2 j) 0 1023) /\
    frL _m Glob.mem [(to_uint _t1, 8192); (to_uint _rho, 32)] /\ UGhost.safe ] = 1%r.
proof.
case @[ambient] (to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 8 /\ to_uint _pk + 2592 <= 18446744073709551616 /\
  pdisj [(to_uint _rho, 32); (to_uint _t1, 8192); (to_uint _pk, 2592)]) =>
      [[h1 [h2 [h3 h4]]] | hn]; last by exfalso => &hr /#.
conseq unpack_pk_87_ll (unpack_pk_87_a _rho _t1 _pk _m h1 h2 h3 h4) => // &hr _ mem safe.
split => // -[_ [e1 [e2 [e3 e4]]]]; do! split => //; rewrite /pkD_87 bpkE_87 /=.
+ by rewrite e1 -(bytes_part _ _ 2592) // drop0 MLDSA87.Bytes32.of_listK // size_take // size_mkseq.
move=> j hj; have := e2 j hj.
rewrite /unp /ut1_87 -(bytes_part _ _ 2592) 1..3:/# MLDSA87.KArray.initiE 1:/# /=.
by rewrite (_ : 320 * j + 32 = 32 + 320 * j) 1:/#.
qed.

equiv unpack_pk_87_eq (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  UMldsa87Enc.f_unpack_pk ~ MLDSA87.PkEncDec.pkDecode :
    v_rho{1} = _rho /\ v_t1{1} = _t1 /\ v_pk{1} = _pk /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 8 /\ to_uint _pk + 2592 <= 18446744073709551616 /\
    pdisj [(to_uint _rho, 32); (to_uint _t1, 8192); (to_uint _pk, 2592)] /\
    arg{2} = bpk_87 _m (to_uint _pk)
    ==>
    bytes Glob.mem{1} (to_uint _rho) 32 = MLDSA87.Bytes32.to_list res{2}.`1 /\
    (forall j, 0 <= j < 8 => reps (vec_at Glob.mem{1} (to_uint _t1) j) (MLDSA87.KArray."_.[_]" res{2}.`2 j) 0 1023) /\
    frL _m Glob.mem{1} [(to_uint _t1, 8192); (to_uint _rho, 32)] /\ UGhost.safe{1}.
proof.
proc *; call{2} (pkDecode_87 (bpk_87 _m (to_uint _pk))); call{1} (unpack_pk_87 _rho _t1 _pk _m).
by auto => /> &2 *.
qed.

(* ------------------------------------------------------------------------- *)
(* pack_sk, ML-DSA-87                                                         *)

op psk_87 (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA87.PolyLVec.polylvec) (_p2 _p0 : MLDSA87.PolyKVec.polykvec) : bool =
  to_uint _sk + 4896 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\
  to_uint _K + 32 <= 18446744073709551616 /\ to_uint _tr + 64 <= 18446744073709551616 /\
  okv _t0 8 /\ okv _s1 7 /\ okv _s2 8 /\
  disjN (to_uint _sk) 4896 (to_uint _rho) 32 /\ disjN (to_uint _sk) 4896 (to_uint _K) 32 /\
  disjN (to_uint _sk) 4896 (to_uint _tr) 64 /\ disjN (to_uint _sk) 4896 (to_uint _t0) 8192 /\
  disjN (to_uint _sk) 4896 (to_uint _s1) 7168 /\ disjN (to_uint _sk) 4896 (to_uint _s2) 8192 /\
  (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t0) j) (MLDSA87.KArray."_.[_]" _p0 j) (-4095) 4096) /\
  (forall j, 0 <= j < 7 => reps (vec_at _m (to_uint _s1) j) (MLDSA87.LArray."_.[_]" _p1 j) (-2) 2) /\
  (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _s2) j) (MLDSA87.KArray."_.[_]" _p2 j) (-2) 2).

phoare pack_sk_87 (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA87.PolyLVec.polylvec) (_p2 _p0 : MLDSA87.PolyKVec.polykvec) :
  [ UMldsa87Enc.f_pack_sk :
    v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    Glob.mem = _m /\ UGhost.safe /\ psk_87 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0
    ==>
    bytes Glob.mem (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list
      (skE_87 (b32_87 _m (to_uint _rho)) (b32_87 _m (to_uint _K)) (b64_87 _m (to_uint _tr)) _p1 _p2 _p0) /\
    frameN _m Glob.mem (to_uint _sk) 4896 /\ UGhost.safe ] = 1%r.
proof.
case @[ambient] (psk_87 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0) => [hp | hn]; last by exfalso => &hr /#.
have [h1 [h2 [h3 [h4 [h5 [h6 [h7 [d1 [d2 [d3 [d4 [d5 [d6 [r0 [r1 r2]]]]]]]]]]]]]]] := hp.
conseq pack_sk_87_ll (pack_sk_87_a _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0 h1 h2 h3 h4 h5 h6 h7 d1 d2 d3 d4 d5
    d6 r0 r1 r2) => //
  &hr _ mem safe.
have hz: size (bytes mem (to_uint _sk) 4896) = 4896 by rewrite /bytes size_mkseq.
split => // -[_ [e1 [e2 e3]]]; do! split => //.
by rewrite /skE_87 !b32E_87 b64E_87 flatL_87 !flatK_87 /= -e1 MLDSA87.BytesSK.of_listK.
qed.

equiv pack_sk_87_eq (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA87.PolyLVec.polylvec) (_p2 _p0 : MLDSA87.PolyKVec.polykvec) :
  UMldsa87Enc.f_pack_sk ~ MLDSA87.SkEncDec.skEncode :
    v_sk{1} = _sk /\ v_rho{1} = _rho /\ v_K_seed{1} = _K /\ v_tr{1} = _tr /\ v_t0{1} = _t0 /\ v_s1{1} = _s1 /\
        v_s2{1} = _s2 /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ psk_87 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0 /\
    arg{2} = (b32_87 _m (to_uint _rho), b32_87 _m (to_uint _K), b64_87 _m (to_uint _tr), _p1, _p2, _p0)
    ==>
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list res{2} /\
    frameN _m Glob.mem{1} (to_uint _sk) 4896 /\ UGhost.safe{1}.
proof.
proc *; call{2} (skEncode_87 (b32_87 _m (to_uint _rho)) (b32_87 _m (to_uint _K)) (b64_87 _m (to_uint _tr)) _p1 _p2 _p0).
by call{1} (pack_sk_87 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0); auto => /> &2 *.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_sk, ML-DSA-87                                                       *)

op usk_87 (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) : bool =
  to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _K + 32 <= 18446744073709551616 /\
  to_uint _tr + 64 <= 18446744073709551616 /\ okv _t0 8 /\ okv _s1 7 /\ okv _s2 8 /\
  to_uint _sk + 4896 <= 18446744073709551616 /\
  pdisj [(to_uint _rho, 32); (to_uint _K, 32); (to_uint _tr, 64); (to_uint _t0, 8192);
         (to_uint _s1, 7168); (to_uint _s2, 8192); (to_uint _sk, 4896)].

(* the contents after unpacking the key k                                     *)
op skM_87 (m : global_mem_t) (_rho _K _tr _t0 _s1 _s2 : W64.t)
    (k : MLDSA87.Bytes32.t * MLDSA87.Bytes32.t * MLDSA87.Bytes64.t *
         MLDSA87.PolyLVec.polylvec * MLDSA87.PolyKVec.polykvec * MLDSA87.PolyKVec.polykvec) : bool =
  bytes m (to_uint _rho) 32 = MLDSA87.Bytes32.to_list k.`1 /\
  bytes m (to_uint _K) 32 = MLDSA87.Bytes32.to_list k.`2 /\
  bytes m (to_uint _tr) 64 = MLDSA87.Bytes64.to_list k.`3 /\
  (forall j, 0 <= j < 7 => reps (vec_at m (to_uint _s1) j) (MLDSA87.LArray."_.[_]" k.`4 j) (-5) 2) /\
  (forall j, 0 <= j < 8 => reps (vec_at m (to_uint _s2) j) (MLDSA87.KArray."_.[_]" k.`5 j) (-5) 2) /\
  (forall j, 0 <= j < 8 => reps (vec_at m (to_uint _t0) j) (MLDSA87.KArray."_.[_]" k.`6 j) (-4095) 4096).

phoare unpack_sk_87 (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  [ UMldsa87Enc.f_unpack_sk :
    v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    Glob.mem = _m /\ UGhost.safe /\ usk_87 _rho _K _tr _t0 _s1 _s2 _sk
    ==>
    skM_87 Glob.mem _rho _K _tr _t0 _s1 _s2 (skD_87 (bsk_87 _m (to_uint _sk))) /\
    frL _m Glob.mem [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168);
                     (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe ] = 1%r.
proof.
case @[ambient] (usk_87 _rho _K _tr _t0 _s1 _s2 _sk) => [hp | hn]; last by exfalso => &hr /#.
have [h1 [h2 [h3 [h4 [h5 [h6 [h7 h8]]]]]]] := hp.
conseq unpack_sk_87_ll (unpack_sk_87_a _rho _K _tr _t0 _s1 _s2 _sk _m h1 h2 h3 h4 h5 h6 h7 h8) => // &hr _ mem safe.
split => // -[_ [e1 [e2 [e3 [e4 [e5 [e6 [e7 e8]]]]]]]]; do! split => //; rewrite /skD_87 bskE_87 /=.
+ by rewrite e1 -(bytes_part _ _ 4896) // drop0 MLDSA87.Bytes32.of_listK // size_take // size_mkseq.
+ by rewrite e2 (bytes_part _ _ 4896) // MLDSA87.Bytes32.of_listK // size_mkseq.
+ by rewrite e3 (bytes_part _ _ 4896) // MLDSA87.Bytes64.of_listK // size_mkseq.
+ by move=> j hj; have := e4 j hj; rewrite /unp /ueta_87 -(bytes_part _ _ 4896) 1..3:/# MLDSA87.LArray.initiE 1:/#.
+ by move=> j hj; have := e5 j hj; rewrite /unp /ueta_87 -(bytes_part _ _ 4896) 1..3:/# MLDSA87.KArray.initiE 1:/#.
by move=> j hj; have := e6 j hj; rewrite /unp /ut0_87 -(bytes_part _ _ 4896) 1..3:/# MLDSA87.KArray.initiE 1:/#.
qed.

equiv unpack_sk_87_eq (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  UMldsa87Enc.f_unpack_sk ~ MLDSA87.SkEncDec.skDecode :
    v_rho{1} = _rho /\ v_K_seed{1} = _K /\ v_tr{1} = _tr /\ v_t0{1} = _t0 /\ v_s1{1} = _s1 /\ v_s2{1} = _s2 /\
        v_sk{1} = _sk /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ usk_87 _rho _K _tr _t0 _s1 _s2 _sk /\ arg{2} = bsk_87 _m (to_uint _sk)
    ==>
    skM_87 Glob.mem{1} _rho _K _tr _t0 _s1 _s2 res{2} /\
    frL _m Glob.mem{1} [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168);
                        (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe{1}.
proof.
proc *; call{2} (skDecode_87 (bsk_87 _m (to_uint _sk))); call{1} (unpack_sk_87 _rho _K _tr _t0 _s1 _s2 _sk _m).
by auto => &1 &2 />.
qed.

(* ------------------------------------------------------------------------- *)
(* Decoding inverts encoding, ML-DSA-87                                       *)

lemma size_t1_87 p : size (MLDSA87.SimpleBitPack p 1023) = 320.
proof. by rewrite MLDSA87.size_SimpleBitPack // (ilE 1023 9). qed.

lemma size_t0_87 p : size (MLDSA87.BitPack p 4095 4096) = 416.
proof. by rewrite MLDSA87.size_BitPack // (ilE 8191 12). qed.

lemma size_eta_87 p : size (MLDSA87.BitPack p Params87.Eta Params87.Eta) = 96.
proof. by rewrite MLDSA87.size_BitPack // (ilE 4 2). qed.

lemma pkDE_87 rho (t1 : MLDSA87.PolyKVec.polykvec) :
  (forall j i, 0 <= j < 8 => 0 <= i < 256 => asint (MLDSA87.KArray."_.[_]" t1 j).[i] <= 1023) =>
  pkD_87 (pkE_87 rho t1) = (rho, t1).
proof.
move=> h; pose F := fun p => MLDSA87.SimpleBitPack p 1023; pose ks := MLDSA87.KArray.to_list t1.
have hr: size (MLDSA87.Bytes32.to_list rho) = 32 by rewrite MLDSA87.Bytes32.size_to_list.
have hk: size ks = 8 by rewrite /ks /MLDSA87.KArray.to_list size_mkseq.
have hf: size (flatten (map F ks)) = 320 * 8.
+ rewrite (size_flatten_ctt 320); first by move=> b /mapP [x [_ ->]]; rewrite /F size_t1_87.
  by rewrite size_map hk.
rewrite /pkD_87 /pkE_87 -/F -/ks MLDSA87.BytesPK.of_listK ?size_cat ?hr ?hf //=; split.
+ by rewrite take_size_cat // MLDSA87.Bytes32.to_listK.
apply MLDSA87.KArray.ext_eq => j hj; rewrite MLDSA87.KArray.initiE //=.
rewrite (_ : 320 * j + 32 = 32 + 320 * j) 1:/# -(cats0 (_ ++ _)) (slice F ks) ?hk //; first by move=> x;
    rewrite /F size_t1_87.
rewrite /F /ks /MLDSA87.KArray.to_list nth_mkseq //= MLDSA87.SimpleBitPackK // => i hi.
by apply (h j i).
qed.

lemma skDE_87 rho k tr (s1 : MLDSA87.PolyLVec.polylvec) (s2 t0 : MLDSA87.PolyKVec.polykvec) :
  (forall j i, 0 <= j < 7 => 0 <= i < 256 => -2 <= crepr (MLDSA87.LArray."_.[_]" s1 j).[i] <= 2) =>
  (forall j i, 0 <= j < 8 => 0 <= i < 256 => -2 <= crepr (MLDSA87.KArray."_.[_]" s2 j).[i] <= 2) =>
  (forall j i, 0 <= j < 8 => 0 <= i < 256 => -4095 <= crepr (MLDSA87.KArray."_.[_]" t0 j).[i] <= 4096) =>
  skD_87 (skE_87 rho k tr s1 s2 t0) = (rho, k, tr, s1, s2, t0).
proof.
move=> h1 h2 h0; pose G := fun p => MLDSA87.BitPack p Params87.Eta Params87.Eta; pose H := fun p =>
    MLDSA87.BitPack p 4095 4096.
have [xs ex] : exists xs, xs = MLDSA87.LArray.to_list s1 by exists (MLDSA87.LArray.to_list s1).
have [ys ey] : exists ys, ys = MLDSA87.KArray.to_list s2 by exists (MLDSA87.KArray.to_list s2).
have [zs ez] : exists zs, zs = MLDSA87.KArray.to_list t0 by exists (MLDSA87.KArray.to_list t0).
have [R eR] : exists R, R = MLDSA87.Bytes32.to_list rho by exists (MLDSA87.Bytes32.to_list rho).
have [Q eQ] : exists Q, Q = MLDSA87.Bytes32.to_list k by exists (MLDSA87.Bytes32.to_list k).
have [T eT] : exists T, T = MLDSA87.Bytes64.to_list tr by exists (MLDSA87.Bytes64.to_list tr).
have hx: size xs = 7 by rewrite ex /MLDSA87.LArray.to_list size_mkseq.
have hy: size ys = 8 by rewrite ey /MLDSA87.KArray.to_list size_mkseq.
have hz: size zs = 8 by rewrite ez /MLDSA87.KArray.to_list size_mkseq.
have hR: size R = 32 by rewrite eR MLDSA87.Bytes32.size_to_list.
have hQ: size Q = 32 by rewrite eQ MLDSA87.Bytes32.size_to_list.
have hT: size T = 64 by rewrite eT MLDSA87.Bytes64.size_to_list.
have hG: forall x, size (G x) = 96 by move=> x; rewrite /G size_eta_87.
have hH: forall x, size (H x) = 416 by move=> x; rewrite /H size_t0_87.
have [X eX] : exists X, X = flatten (map G xs) by exists (flatten (map G xs)).
have [Y eY] : exists Y, Y = flatten (map G ys) by exists (flatten (map G ys)).
have [Z eZ] : exists Z, Z = flatten (map H zs) by exists (flatten (map H zs)).
have hX: size X = 96 * 7.
+ rewrite eX (size_flatten_ctt 96); first by move=> b /mapP [x [_ ->]]; rewrite hG.
  by rewrite size_map hx.
have hY: size Y = 96 * 8.
+ rewrite eY (size_flatten_ctt 96); first by move=> b /mapP [x [_ ->]]; rewrite hG.
  by rewrite size_map hy.
have hZ: size Z = 416 * 8.
+ rewrite eZ (size_flatten_ctt 416); first by move=> b /mapP [x [_ ->]]; rewrite hH.
  by rewrite size_map hz.
rewrite /skD_87 /skE_87 -/G -/H -ex -ey -ez -eR -eQ -eT -eX -eY -eZ.
rewrite MLDSA87.BytesSK.of_listK ?size_cat ?hR ?hQ ?hT ?hX ?hY ?hZ //=.
do ! split.
+ by rewrite -!catA take_size_cat // eR MLDSA87.Bytes32.to_listK.
+ have ->: R ++ Q ++ T ++ X ++ Y ++ Z = R ++ Q ++ (T ++ X ++ Y ++ Z) by rewrite !catA.
  by rewrite part // eQ MLDSA87.Bytes32.to_listK.
+ have ->: R ++ Q ++ T ++ X ++ Y ++ Z = (R ++ Q) ++ T ++ (X ++ Y ++ Z) by rewrite !catA.
  by rewrite part ?size_cat ?hR ?hQ // eT MLDSA87.Bytes64.to_listK.
+ apply MLDSA87.LArray.ext_eq => j hj; rewrite MLDSA87.LArray.initiE //=.
  have ->: R ++ Q ++ T ++ X ++ Y ++ Z = (R ++ Q ++ T) ++ X ++ (Y ++ Z) by rewrite !catA.
  rewrite eX (slice G xs) ?size_cat ?hR ?hQ ?hT ?hx //.
  rewrite ex /MLDSA87.LArray.to_list nth_mkseq //= /G MLDSA87.BitPackK // => i hi.
  by apply (h1 j i).
+ apply MLDSA87.KArray.ext_eq => j hj; rewrite MLDSA87.KArray.initiE //=.
  rewrite eY (slice G ys) ?size_cat ?hR ?hQ ?hT ?hX ?hy //.
  rewrite ey /MLDSA87.KArray.to_list nth_mkseq //= /G MLDSA87.BitPackK // => i hi.
  by apply (h2 j i).
apply MLDSA87.KArray.ext_eq => j hj; rewrite MLDSA87.KArray.initiE //=.
rewrite -(cats0 (_ ++ Z)) eZ (slice H zs) ?size_cat ?hR ?hQ ?hT ?hX ?hY ?hz //.
rewrite ez /MLDSA87.KArray.to_list nth_mkseq //= /H MLDSA87.BitPackK // => i hi.
by apply (h0 j i).
qed.

(* ------------------------------------------------------------------------- *)
(* Keys and seeds in memory, ML-DSA-65                                        *)

op b32_65 (m : global_mem_t) (a : int) : MLDSA65.Bytes32.t = MLDSA65.Bytes32.of_list (bytes m a 32).
op b64_65 (m : global_mem_t) (a : int) : MLDSA65.Bytes64.t = MLDSA65.Bytes64.of_list (bytes m a 64).
op bpk_65 (m : global_mem_t) (a : int) : MLDSA65.BytesPK.t = MLDSA65.BytesPK.of_list (bytes m a 1952).
op bsk_65 (m : global_mem_t) (a : int) : MLDSA65.BytesSK.t = MLDSA65.BytesSK.of_list (bytes m a 4032).

lemma b32E_65 m a : MLDSA65.Bytes32.to_list (b32_65 m a) = bytes m a 32.
proof. by rewrite /b32_65 MLDSA65.Bytes32.of_listK // /bytes size_mkseq. qed.

lemma b64E_65 m a : MLDSA65.Bytes64.to_list (b64_65 m a) = bytes m a 64.
proof. by rewrite /b64_65 MLDSA65.Bytes64.of_listK // /bytes size_mkseq. qed.

lemma bpkE_65 m a : MLDSA65.BytesPK.to_list (bpk_65 m a) = bytes m a 1952.
proof. by rewrite /bpk_65 MLDSA65.BytesPK.of_listK // /bytes size_mkseq. qed.

lemma bskE_65 m a : MLDSA65.BytesSK.to_list (bsk_65 m a) = bytes m a 4032.
proof. by rewrite /bsk_65 MLDSA65.BytesSK.of_listK // /bytes size_mkseq. qed.

(* the vectors of the encoded keys                                            *)
lemma flatK_65 (f : poly -> W8.t list) (v : MLDSA65.PolyKVec.polykvec) :
  flatten (map f (MLDSA65.KArray.to_list v)) = flatten (mkseq (fun j => f (MLDSA65.KArray."_.[_]" v j)) 6).
proof. by rewrite /MLDSA65.KArray.to_list map_mkseq. qed.

lemma flatL_65 (f : poly -> W8.t list) (v : MLDSA65.PolyLVec.polylvec) :
  flatten (map f (MLDSA65.LArray.to_list v)) = flatten (mkseq (fun j => f (MLDSA65.LArray."_.[_]" v j)) 5).
proof. by rewrite /MLDSA65.LArray.to_list map_mkseq. qed.

(* ------------------------------------------------------------------------- *)
(* Termination, ML-DSA-65                                                     *)

lemma pack_pk_65_ll : islossless UMldsa65Enc.f_mldsa65_pack_pk.
proof.
proc.
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
by move=> z; wp; call polyt1_pack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma unpack_pk_65_ll : islossless UMldsa65Enc.f_mldsa65_unpack_pk.
proof.
proc.
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
by move=> z; wp; call polyt1_unpack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma pack_sk_65_ll : islossless UMldsa65Enc.f_mldsa65_pack_sk.
proof.
proc.
seq 3 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (64 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 64) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (5 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 5) // /#.
  by move=> z; wp; call polyeta_pack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
  by move=> z; wp; call polyeta_pack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
by move=> z; wp; call polyt0_pack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma unpack_sk_65_ll : islossless UMldsa65Enc.f_mldsa65_unpack_sk.
proof.
proc.
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (64 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 64) // /#.
  by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (5 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 5) // /#.
  by move=> z; wp; call polyeta_unpack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
seq 2 : true => //.
+ while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
  by move=> z; wp; call polyeta_unpack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
by move=> z; wp; call polyt0_unpack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* pack_pk, ML-DSA-65                                                         *)

phoare pack_pk_65 (_pk _rho _t1 : W64.t) (_m : global_mem_t) (_t : MLDSA65.PolyKVec.polykvec) :
  [ UMldsa65Enc.f_mldsa65_pack_pk :
    v_pk = _pk /\ v_rho = _rho /\ v_t1 = _t1 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _pk + 1952 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 6 /\
    disjN (to_uint _pk) 1952 (to_uint _rho) 32 /\ disjN (to_uint _pk) 1952 (to_uint _t1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t1) j) (MLDSA65.KArray."_.[_]" _t j) 0 1023)
    ==>
    bytes Glob.mem (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list (pkE_65 (b32_65 _m (to_uint _rho)) _t) /\
    frameN _m Glob.mem (to_uint _pk) 1952 /\ UGhost.safe ] = 1%r.
proof.
conseq pack_pk_65_ll (pack_pk_65_h _pk _rho _t1 _m _t) => // &hr _ mem safe.
have hz: size (bytes mem (to_uint _pk) 1952) = 1952 by rewrite /bytes size_mkseq.
split => // -[_ [h1 [h2 h3]]]; do! split => //.
by rewrite /pkE_65 b32E_65 flatK_65 /= -h1 MLDSA65.BytesPK.of_listK.
qed.

equiv pack_pk_65_eq (_pk _rho _t1 : W64.t) (_m : global_mem_t) (_t : MLDSA65.PolyKVec.polykvec) :
  UMldsa65Enc.f_mldsa65_pack_pk ~ MLDSA65.PkEncDec.pkEncode :
    v_pk{1} = _pk /\ v_rho{1} = _rho /\ v_t1{1} = _t1 /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    to_uint _pk + 1952 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 6 /\
    disjN (to_uint _pk) 1952 (to_uint _rho) 32 /\ disjN (to_uint _pk) 1952 (to_uint _t1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t1) j) (MLDSA65.KArray."_.[_]" _t j) 0 1023) /\
    arg{2} = (b32_65 _m (to_uint _rho), _t)
    ==>
    bytes Glob.mem{1} (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list res{2} /\
    frameN _m Glob.mem{1} (to_uint _pk) 1952 /\ UGhost.safe{1}.
proof.
proc *; call{2} (pkEncode_65 (b32_65 _m (to_uint _rho)) _t); call{1} (pack_pk_65 _pk _rho _t1 _m _t).
by auto => /> &2 *.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_pk, ML-DSA-65                                                       *)

phoare unpack_pk_65 (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  [ UMldsa65Enc.f_mldsa65_unpack_pk :
    v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 6 /\ to_uint _pk + 1952 <= 18446744073709551616 /\
    pdisj [(to_uint _rho, 32); (to_uint _t1, 6144); (to_uint _pk, 1952)]
    ==>
    bytes Glob.mem (to_uint _rho) 32 = MLDSA65.Bytes32.to_list (pkD_65 (bpk_65 _m (to_uint _pk))).`1 /\
    (forall j, 0 <= j < 6 =>
       reps (vec_at Glob.mem (to_uint _t1) j) (MLDSA65.KArray."_.[_]" (pkD_65 (bpk_65 _m (to_uint _pk))).`2 j) 0 1023) /\
    frL _m Glob.mem [(to_uint _t1, 6144); (to_uint _rho, 32)] /\ UGhost.safe ] = 1%r.
proof.
case @[ambient] (to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 6 /\ to_uint _pk + 1952 <= 18446744073709551616 /\
  pdisj [(to_uint _rho, 32); (to_uint _t1, 6144); (to_uint _pk, 1952)]) =>
      [[h1 [h2 [h3 h4]]] | hn]; last by exfalso => &hr /#.
conseq unpack_pk_65_ll (unpack_pk_65_a _rho _t1 _pk _m h1 h2 h3 h4) => // &hr _ mem safe.
split => // -[_ [e1 [e2 [e3 e4]]]]; do! split => //; rewrite /pkD_65 bpkE_65 /=.
+ by rewrite e1 -(bytes_part _ _ 1952) // drop0 MLDSA65.Bytes32.of_listK // size_take // size_mkseq.
move=> j hj; have := e2 j hj.
rewrite /unp /ut1_65 -(bytes_part _ _ 1952) 1..3:/# MLDSA65.KArray.initiE 1:/# /=.
by rewrite (_ : 320 * j + 32 = 32 + 320 * j) 1:/#.
qed.

equiv unpack_pk_65_eq (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  UMldsa65Enc.f_mldsa65_unpack_pk ~ MLDSA65.PkEncDec.pkDecode :
    v_rho{1} = _rho /\ v_t1{1} = _t1 /\ v_pk{1} = _pk /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 6 /\ to_uint _pk + 1952 <= 18446744073709551616 /\
    pdisj [(to_uint _rho, 32); (to_uint _t1, 6144); (to_uint _pk, 1952)] /\
    arg{2} = bpk_65 _m (to_uint _pk)
    ==>
    bytes Glob.mem{1} (to_uint _rho) 32 = MLDSA65.Bytes32.to_list res{2}.`1 /\
    (forall j, 0 <= j < 6 => reps (vec_at Glob.mem{1} (to_uint _t1) j) (MLDSA65.KArray."_.[_]" res{2}.`2 j) 0 1023) /\
    frL _m Glob.mem{1} [(to_uint _t1, 6144); (to_uint _rho, 32)] /\ UGhost.safe{1}.
proof.
proc *; call{2} (pkDecode_65 (bpk_65 _m (to_uint _pk))); call{1} (unpack_pk_65 _rho _t1 _pk _m).
by auto => /> &2 *.
qed.

(* ------------------------------------------------------------------------- *)
(* pack_sk, ML-DSA-65                                                         *)

op psk_65 (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA65.PolyLVec.polylvec) (_p2 _p0 : MLDSA65.PolyKVec.polykvec) : bool =
  to_uint _sk + 4032 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\
  to_uint _K + 32 <= 18446744073709551616 /\ to_uint _tr + 64 <= 18446744073709551616 /\
  okv _t0 6 /\ okv _s1 5 /\ okv _s2 6 /\
  disjN (to_uint _sk) 4032 (to_uint _rho) 32 /\ disjN (to_uint _sk) 4032 (to_uint _K) 32 /\
  disjN (to_uint _sk) 4032 (to_uint _tr) 64 /\ disjN (to_uint _sk) 4032 (to_uint _t0) 6144 /\
  disjN (to_uint _sk) 4032 (to_uint _s1) 5120 /\ disjN (to_uint _sk) 4032 (to_uint _s2) 6144 /\
  (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t0) j) (MLDSA65.KArray."_.[_]" _p0 j) (-4095) 4096) /\
  (forall j, 0 <= j < 5 => reps (vec_at _m (to_uint _s1) j) (MLDSA65.LArray."_.[_]" _p1 j) (-4) 4) /\
  (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _s2) j) (MLDSA65.KArray."_.[_]" _p2 j) (-4) 4).

phoare pack_sk_65 (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA65.PolyLVec.polylvec) (_p2 _p0 : MLDSA65.PolyKVec.polykvec) :
  [ UMldsa65Enc.f_mldsa65_pack_sk :
    v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    Glob.mem = _m /\ UGhost.safe /\ psk_65 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0
    ==>
    bytes Glob.mem (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list
      (skE_65 (b32_65 _m (to_uint _rho)) (b32_65 _m (to_uint _K)) (b64_65 _m (to_uint _tr)) _p1 _p2 _p0) /\
    frameN _m Glob.mem (to_uint _sk) 4032 /\ UGhost.safe ] = 1%r.
proof.
case @[ambient] (psk_65 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0) => [hp | hn]; last by exfalso => &hr /#.
have [h1 [h2 [h3 [h4 [h5 [h6 [h7 [d1 [d2 [d3 [d4 [d5 [d6 [r0 [r1 r2]]]]]]]]]]]]]]] := hp.
conseq pack_sk_65_ll (pack_sk_65_a _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0 h1 h2 h3 h4 h5 h6 h7 d1 d2 d3 d4 d5
    d6 r0 r1 r2) => //
  &hr _ mem safe.
have hz: size (bytes mem (to_uint _sk) 4032) = 4032 by rewrite /bytes size_mkseq.
split => // -[_ [e1 [e2 e3]]]; do! split => //.
by rewrite /skE_65 !b32E_65 b64E_65 flatL_65 !flatK_65 /= -e1 MLDSA65.BytesSK.of_listK.
qed.

equiv pack_sk_65_eq (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA65.PolyLVec.polylvec) (_p2 _p0 : MLDSA65.PolyKVec.polykvec) :
  UMldsa65Enc.f_mldsa65_pack_sk ~ MLDSA65.SkEncDec.skEncode :
    v_sk{1} = _sk /\ v_rho{1} = _rho /\ v_K_seed{1} = _K /\ v_tr{1} = _tr /\ v_t0{1} = _t0 /\ v_s1{1} = _s1 /\
        v_s2{1} = _s2 /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ psk_65 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0 /\
    arg{2} = (b32_65 _m (to_uint _rho), b32_65 _m (to_uint _K), b64_65 _m (to_uint _tr), _p1, _p2, _p0)
    ==>
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list res{2} /\
    frameN _m Glob.mem{1} (to_uint _sk) 4032 /\ UGhost.safe{1}.
proof.
proc *; call{2} (skEncode_65 (b32_65 _m (to_uint _rho)) (b32_65 _m (to_uint _K)) (b64_65 _m (to_uint _tr)) _p1 _p2 _p0).
by call{1} (pack_sk_65 _sk _rho _K _tr _t0 _s1 _s2 _m _p1 _p2 _p0); auto => /> &2 *.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_sk, ML-DSA-65                                                       *)

op usk_65 (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) : bool =
  to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _K + 32 <= 18446744073709551616 /\
  to_uint _tr + 64 <= 18446744073709551616 /\ okv _t0 6 /\ okv _s1 5 /\ okv _s2 6 /\
  to_uint _sk + 4032 <= 18446744073709551616 /\
  pdisj [(to_uint _rho, 32); (to_uint _K, 32); (to_uint _tr, 64); (to_uint _t0, 6144);
         (to_uint _s1, 5120); (to_uint _s2, 6144); (to_uint _sk, 4032)].

(* the contents after unpacking the key k                                     *)
op skM_65 (m : global_mem_t) (_rho _K _tr _t0 _s1 _s2 : W64.t)
    (k : MLDSA65.Bytes32.t * MLDSA65.Bytes32.t * MLDSA65.Bytes64.t *
         MLDSA65.PolyLVec.polylvec * MLDSA65.PolyKVec.polykvec * MLDSA65.PolyKVec.polykvec) : bool =
  bytes m (to_uint _rho) 32 = MLDSA65.Bytes32.to_list k.`1 /\
  bytes m (to_uint _K) 32 = MLDSA65.Bytes32.to_list k.`2 /\
  bytes m (to_uint _tr) 64 = MLDSA65.Bytes64.to_list k.`3 /\
  (forall j, 0 <= j < 5 => reps (vec_at m (to_uint _s1) j) (MLDSA65.LArray."_.[_]" k.`4 j) (-11) 4) /\
  (forall j, 0 <= j < 6 => reps (vec_at m (to_uint _s2) j) (MLDSA65.KArray."_.[_]" k.`5 j) (-11) 4) /\
  (forall j, 0 <= j < 6 => reps (vec_at m (to_uint _t0) j) (MLDSA65.KArray."_.[_]" k.`6 j) (-4095) 4096).

phoare unpack_sk_65 (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  [ UMldsa65Enc.f_mldsa65_unpack_sk :
    v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    Glob.mem = _m /\ UGhost.safe /\ usk_65 _rho _K _tr _t0 _s1 _s2 _sk
    ==>
    skM_65 Glob.mem _rho _K _tr _t0 _s1 _s2 (skD_65 (bsk_65 _m (to_uint _sk))) /\
    frL _m Glob.mem [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120);
                     (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe ] = 1%r.
proof.
case @[ambient] (usk_65 _rho _K _tr _t0 _s1 _s2 _sk) => [hp | hn]; last by exfalso => &hr /#.
have [h1 [h2 [h3 [h4 [h5 [h6 [h7 h8]]]]]]] := hp.
conseq unpack_sk_65_ll (unpack_sk_65_a _rho _K _tr _t0 _s1 _s2 _sk _m h1 h2 h3 h4 h5 h6 h7 h8) => // &hr _ mem safe.
split => // -[_ [e1 [e2 [e3 [e4 [e5 [e6 [e7 e8]]]]]]]]; do! split => //; rewrite /skD_65 bskE_65 /=.
+ by rewrite e1 -(bytes_part _ _ 4032) // drop0 MLDSA65.Bytes32.of_listK // size_take // size_mkseq.
+ by rewrite e2 (bytes_part _ _ 4032) // MLDSA65.Bytes32.of_listK // size_mkseq.
+ by rewrite e3 (bytes_part _ _ 4032) // MLDSA65.Bytes64.of_listK // size_mkseq.
+ by move=> j hj; have := e4 j hj; rewrite /unp /ueta_65 -(bytes_part _ _ 4032) 1..3:/# MLDSA65.LArray.initiE 1:/#.
+ by move=> j hj; have := e5 j hj; rewrite /unp /ueta_65 -(bytes_part _ _ 4032) 1..3:/# MLDSA65.KArray.initiE 1:/#.
by move=> j hj; have := e6 j hj; rewrite /unp /ut0_65 -(bytes_part _ _ 4032) 1..3:/# MLDSA65.KArray.initiE 1:/#.
qed.

equiv unpack_sk_65_eq (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  UMldsa65Enc.f_mldsa65_unpack_sk ~ MLDSA65.SkEncDec.skDecode :
    v_rho{1} = _rho /\ v_K_seed{1} = _K /\ v_tr{1} = _tr /\ v_t0{1} = _t0 /\ v_s1{1} = _s1 /\ v_s2{1} = _s2 /\
        v_sk{1} = _sk /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ usk_65 _rho _K _tr _t0 _s1 _s2 _sk /\ arg{2} = bsk_65 _m (to_uint _sk)
    ==>
    skM_65 Glob.mem{1} _rho _K _tr _t0 _s1 _s2 res{2} /\
    frL _m Glob.mem{1} [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120);
                        (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe{1}.
proof.
proc *; call{2} (skDecode_65 (bsk_65 _m (to_uint _sk))); call{1} (unpack_sk_65 _rho _K _tr _t0 _s1 _s2 _sk _m).
by auto => &1 &2 />.
qed.

(* ------------------------------------------------------------------------- *)
(* Decoding inverts encoding, ML-DSA-65                                       *)

lemma size_t1_65 p : size (MLDSA65.SimpleBitPack p 1023) = 320.
proof. by rewrite MLDSA65.size_SimpleBitPack // (ilE 1023 9). qed.

lemma size_t0_65 p : size (MLDSA65.BitPack p 4095 4096) = 416.
proof. by rewrite MLDSA65.size_BitPack // (ilE 8191 12). qed.

lemma size_eta_65 p : size (MLDSA65.BitPack p Params65.Eta Params65.Eta) = 128.
proof. by rewrite MLDSA65.size_BitPack // (ilE 8 3). qed.

lemma pkDE_65 rho (t1 : MLDSA65.PolyKVec.polykvec) :
  (forall j i, 0 <= j < 6 => 0 <= i < 256 => asint (MLDSA65.KArray."_.[_]" t1 j).[i] <= 1023) =>
  pkD_65 (pkE_65 rho t1) = (rho, t1).
proof.
move=> h; pose F := fun p => MLDSA65.SimpleBitPack p 1023; pose ks := MLDSA65.KArray.to_list t1.
have hr: size (MLDSA65.Bytes32.to_list rho) = 32 by rewrite MLDSA65.Bytes32.size_to_list.
have hk: size ks = 6 by rewrite /ks /MLDSA65.KArray.to_list size_mkseq.
have hf: size (flatten (map F ks)) = 320 * 6.
+ rewrite (size_flatten_ctt 320); first by move=> b /mapP [x [_ ->]]; rewrite /F size_t1_65.
  by rewrite size_map hk.
rewrite /pkD_65 /pkE_65 -/F -/ks MLDSA65.BytesPK.of_listK ?size_cat ?hr ?hf //=; split.
+ by rewrite take_size_cat // MLDSA65.Bytes32.to_listK.
apply MLDSA65.KArray.ext_eq => j hj; rewrite MLDSA65.KArray.initiE //=.
rewrite (_ : 320 * j + 32 = 32 + 320 * j) 1:/# -(cats0 (_ ++ _)) (slice F ks) ?hk //; first by move=> x;
    rewrite /F size_t1_65.
rewrite /F /ks /MLDSA65.KArray.to_list nth_mkseq //= MLDSA65.SimpleBitPackK // => i hi.
by apply (h j i).
qed.

lemma skDE_65 rho k tr (s1 : MLDSA65.PolyLVec.polylvec) (s2 t0 : MLDSA65.PolyKVec.polykvec) :
  (forall j i, 0 <= j < 5 => 0 <= i < 256 => -4 <= crepr (MLDSA65.LArray."_.[_]" s1 j).[i] <= 4) =>
  (forall j i, 0 <= j < 6 => 0 <= i < 256 => -4 <= crepr (MLDSA65.KArray."_.[_]" s2 j).[i] <= 4) =>
  (forall j i, 0 <= j < 6 => 0 <= i < 256 => -4095 <= crepr (MLDSA65.KArray."_.[_]" t0 j).[i] <= 4096) =>
  skD_65 (skE_65 rho k tr s1 s2 t0) = (rho, k, tr, s1, s2, t0).
proof.
move=> h1 h2 h0; pose G := fun p => MLDSA65.BitPack p Params65.Eta Params65.Eta; pose H := fun p =>
    MLDSA65.BitPack p 4095 4096.
have [xs ex] : exists xs, xs = MLDSA65.LArray.to_list s1 by exists (MLDSA65.LArray.to_list s1).
have [ys ey] : exists ys, ys = MLDSA65.KArray.to_list s2 by exists (MLDSA65.KArray.to_list s2).
have [zs ez] : exists zs, zs = MLDSA65.KArray.to_list t0 by exists (MLDSA65.KArray.to_list t0).
have [R eR] : exists R, R = MLDSA65.Bytes32.to_list rho by exists (MLDSA65.Bytes32.to_list rho).
have [Q eQ] : exists Q, Q = MLDSA65.Bytes32.to_list k by exists (MLDSA65.Bytes32.to_list k).
have [T eT] : exists T, T = MLDSA65.Bytes64.to_list tr by exists (MLDSA65.Bytes64.to_list tr).
have hx: size xs = 5 by rewrite ex /MLDSA65.LArray.to_list size_mkseq.
have hy: size ys = 6 by rewrite ey /MLDSA65.KArray.to_list size_mkseq.
have hz: size zs = 6 by rewrite ez /MLDSA65.KArray.to_list size_mkseq.
have hR: size R = 32 by rewrite eR MLDSA65.Bytes32.size_to_list.
have hQ: size Q = 32 by rewrite eQ MLDSA65.Bytes32.size_to_list.
have hT: size T = 64 by rewrite eT MLDSA65.Bytes64.size_to_list.
have hG: forall x, size (G x) = 128 by move=> x; rewrite /G size_eta_65.
have hH: forall x, size (H x) = 416 by move=> x; rewrite /H size_t0_65.
have [X eX] : exists X, X = flatten (map G xs) by exists (flatten (map G xs)).
have [Y eY] : exists Y, Y = flatten (map G ys) by exists (flatten (map G ys)).
have [Z eZ] : exists Z, Z = flatten (map H zs) by exists (flatten (map H zs)).
have hX: size X = 128 * 5.
+ rewrite eX (size_flatten_ctt 128); first by move=> b /mapP [x [_ ->]]; rewrite hG.
  by rewrite size_map hx.
have hY: size Y = 128 * 6.
+ rewrite eY (size_flatten_ctt 128); first by move=> b /mapP [x [_ ->]]; rewrite hG.
  by rewrite size_map hy.
have hZ: size Z = 416 * 6.
+ rewrite eZ (size_flatten_ctt 416); first by move=> b /mapP [x [_ ->]]; rewrite hH.
  by rewrite size_map hz.
rewrite /skD_65 /skE_65 -/G -/H -ex -ey -ez -eR -eQ -eT -eX -eY -eZ.
rewrite MLDSA65.BytesSK.of_listK ?size_cat ?hR ?hQ ?hT ?hX ?hY ?hZ //=.
do ! split.
+ by rewrite -!catA take_size_cat // eR MLDSA65.Bytes32.to_listK.
+ have ->: R ++ Q ++ T ++ X ++ Y ++ Z = R ++ Q ++ (T ++ X ++ Y ++ Z) by rewrite !catA.
  by rewrite part // eQ MLDSA65.Bytes32.to_listK.
+ have ->: R ++ Q ++ T ++ X ++ Y ++ Z = (R ++ Q) ++ T ++ (X ++ Y ++ Z) by rewrite !catA.
  by rewrite part ?size_cat ?hR ?hQ // eT MLDSA65.Bytes64.to_listK.
+ apply MLDSA65.LArray.ext_eq => j hj; rewrite MLDSA65.LArray.initiE //=.
  have ->: R ++ Q ++ T ++ X ++ Y ++ Z = (R ++ Q ++ T) ++ X ++ (Y ++ Z) by rewrite !catA.
  rewrite eX (slice G xs) ?size_cat ?hR ?hQ ?hT ?hx //.
  rewrite ex /MLDSA65.LArray.to_list nth_mkseq //= /G MLDSA65.BitPackK // => i hi.
  by apply (h1 j i).
+ apply MLDSA65.KArray.ext_eq => j hj; rewrite MLDSA65.KArray.initiE //=.
  rewrite eY (slice G ys) ?size_cat ?hR ?hQ ?hT ?hX ?hy //.
  rewrite ey /MLDSA65.KArray.to_list nth_mkseq //= /G MLDSA65.BitPackK // => i hi.
  by apply (h2 j i).
apply MLDSA65.KArray.ext_eq => j hj; rewrite MLDSA65.KArray.initiE //=.
rewrite -(cats0 (_ ++ Z)) eZ (slice H zs) ?size_cat ?hR ?hQ ?hT ?hX ?hY ?hz //.
rewrite ez /MLDSA65.KArray.to_list nth_mkseq //= /H MLDSA65.BitPackK // => i hi.
by apply (h0 j i).
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKey_UAGL_Proof.ec ◇
║  kapsam ─ 46902 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  cb8541c994b3fc02484240e43bbc6dbe28d359ab8ddc9e2beb19f9645466e31471913aa8bafb866ccb5fca223a05332d891634a0dad706ee3667e3945eeff50a
║
║  c5ebce3c37454aacc81d032c9fc4d8f3de39eeb417bd80cac87fc5ce481344e5c550dac90069327a54ff7c17ecbface9bb8fb04643f06c006ddc21e4d2728a51
║  9369e6e689971f9fea177ea72c6cc3dc85f80b13f26152a7da368a213987a2c43a04dd52507cb72d05d7a9745e0521f46b812bfbb7013fe5f1b88c49efe435c6
║  d6923d7b3a3c2e513f08e35d07705361ffd8ac2327332c8492f144774638a1b57d3a9034cc6a4c8a81a20628286b8b0df88e042ed173961fccfce2697a541083
║  5806e7008427eb1dcc20c1dc8209fd10035554f5dce2721551c76fa701692fc1ca02017f1a25d8786b50074b1ab393eadb53ffbb1c55115fb575ef4c33b2df4b
║  decdfbfb459508c0d3cb594d895e09a3bf56e905cb269dd53d8cc91eb6faaba628c316367e1170505df4413ce8e4236976f5238d2ec7f913886ddf0cdeb31984
║  08f60709634b1a82b02f6d014a2315f3329e33221252343431023d4458cc78a59f865ca2a4528d9e070ba3b244777cf7a32a7ea692e63df6e01566808529da13
║  d6470e32f64be7fef33c04df4b9c8dc02e5f9a7aa323dcdeae1150090bc2e8a2e6c86cc65645df3c9044b779eec29204649df2964b79c67a900618221321acab
║  38cef227cc94c6f35cb1241ef946cf81475dd69cb1a8d07a0d5a592bf06dada66b1d1b574c33bfdae1e4642f0b9a510b4925124f1f1cd664eaaabb500cd7db7e
║  c9e42704379111b7fd247491fa2a1c23a9e8d97879a89860bcd29de44c5e5b04177514e15d9bed31b5b29b1c25bbe420f3f1b7beb34a857c5545f1335de29665
║  dfb75932eb759dd691407cc93c14ec2c31bb65dc2678f17e3be474bd43c2cea09d016d94f4587be31ac539524fbd98bcb08279b6eb5ebcf801af9b4eef96546d
║  306488bde4e203118feebeb6ec0148de1b73783aac53e556eb3711e4769158e12bfcd763d608f5dda38224fd5da0761ae8c8e846a1ddb5abe0a78f5730dfad68
║  0394be5ae454a47c53b3d556f0082387fcc955c57e1b5716b7619ad0f3ea587a3f296a9570ce6f2321f03af6d79a5968942b191370fe3e1470965f4585c6cefa
║  9ce2fb3dbf8a2b1e6410090eaee56a45c9a7402ab7dfa0da7ee42fe5224fd1d11ede036f7e43760a74e3aa89bf62c662e015a9ab708c266465ad33b510e0ce67
║  457aee91472c34a0077683759ad37ec85316434d2eed4d708d6c918f92d2f4b0bca262ea862a67037d22538d452e7d95e36d0841ae38c5d9e784753ae83d92e7
║  3008648662693898b985b517d9cb1d15b1f456207d65b56eeecceafa13985851a23c678c0c672ee436690dbcae356e7ba64c0a57970fb84d8d4119acbef47ba4
║  7544e1a9840719440e02444e39cb5c228dc0c5866104df316245b2813539a7493de2d217bd692759be7d6a26618393ae92805b0a56c0927b294d668129d0a25d
║  36bb828a669ecc498bb74c5c3a527cdd055a2b43542d2be672fc299ffb63e6803f6360b73a1743dbba81cfe4c48c61d3d67c4871ffd9ef92d9f95668439d9d60
║  880c5a6ee8d993041e84af97d6a415617e2ce219e53f14704f4372de61b8ccaf4e424f1970defb413e1deea185f9b98968e9d7a6459118d0b2ae58163b37386d
║  5550c76fe17846acf45af21fc4817e24a6aacf21f1da23a88cf8474c339dc7dce560d5554a13670f3ba37e0aacc55d3da48e1bf0fb27ef6d45d6e065603e2f41
║  3ced453f72e6e4d86f9b879eff65a3110aef03d4d588ae7c0c910cc01acb4ccfb0d9deb32174693c746f675a0c610adea017b0ea039a1ea58786e8295bb44a72
║  6fff4c443d99f2959b165e6352ff365883da06e8fab99bd566938a1df1adcc97d8475076f62c3c4dd9cf6c5701ba0faf1daea74fe3db54d65f91a7b850bb4c2f
║  af52bbf5280cdb95998f0cfc799edfb75855d795d0c4513fbd63ded633c47adbd7999c57063841edfab07750e16fb72c2b64cecb7644198c5eab31a945e79d13
║  42598317045f81f6a69ecf8168ccec55f96a626c08afa0856c2210a84a8e09d2b813077259b295081dd9acb4d65a6633c2a5957840905fd44008420cd7691c10
║  44accfd0c6e1d40b505c6cfa3a8af2bd235e13f87493051deb23208de4137644c59f4f5777e003a45f116ba7f7dfa5b8260ea14a35a889b9e14c6b7fd1cb3b4b
║  578e195f95e05c8d48abe63c4d67a50ff47ac717ed8c89b2d34f8170e2ceada4bc0e39d3a66360907dfbaa63ab432fee5b4da592d21ab6c4da0c7045a3cdcb7b
║  9c6ef004b73cd2a91f840ab9eea93e42d526f123bcd2601cbcf395289eebf9aeb346f604026c6c4cdf0c17ca3903508b91e08d026282b5b82890f76bb251753c
║  7f4e77877908ae9a8937a2fe57b1a7817f3c2366728060ab450c243daa662811237eb92c31bfdeafbf139405f6e89e5dc2f435d4427860a6650134f712204510
║  e7ca12145af6d35703f9a71454145aa662a71c60ba6aa4193e186690437eed53d6da58e9f4b6bb7bafef79090fbf5c41053ebc42affab57ddd8ba55ac82c5e54
║  6db6a610fb8575f5519889b78f93385a6c5023ce68ed9174ed76abfa62c40af58a6c17a81710cd3ac45e3acae8aeee5e55367383321fac3133088e67fad3ff3c
║  48199f1301b6235ed20917f4f5003127c3a293e119bdecd7cdb8101e9dd19413a7d11ce16d9793d2197f0703cee9a003d301a3df38c853853dd7e39c864e523e
║  b1db4c8f9a337fc8d963d1596f66a0a7943ea1afe91521b01f94e1925f1c3441025fcc32e2c4769f0a67fe435567b0009d685f197ce4b06e4f2ee2b669ad1b4b
║  ca4a0f6b4c3e78430f2f0684b5db6680322bb7bbc94bf014299cbe42bcc60b626e209cf6c84a2f227590abf4af99b347554825731960eff91f5fb5e0285f0072
║  10a2e9e522119aab4f2db5ca343839546444c3ba0969b085f94a4ac070e37f0e481adbe71ff86c84331a95db7ed4c7c475aff417a7c68589d8bab5223b1be322
║  83f90f9b99ca5c05599852b6b6805bbbfac43187085703df6fd9ae99360f3424464babdf5d9609890961ad72830f8ef2a87e193f6ed731826bbc9a143cada69e
║  6e059a924f54f3ed1a00c8ca36110698db0dd6c849f49f44b5750e4974c881f177ab9dd4c8c6797592a286f9965a4108d1d3b61bab3328ec3db57be39c14cd76
║  9f16c882365ecdbaa14e75fe5feefdc94a3e641c265f64ab66728543f44f2db945d2a8cd01be349f1a372abfaa13962892af6a6212212a4c53c626d0b510d0c8
║  8b2f45c11605e2d72b01a52804d08bfed074a61f7fda967348ac27884c0577693f40e89fe0bde542e3024fb18c7aff9ec285acd1aaadec29cea4913df53c2333
║  7382c19a604dac2e9387b60f50f2bea8029ff097a65b19fc6aeb688e0f25a39ca31126e89d4c2bea1588679f1ded2082c98984d71d97ff307dcf2a3427fa6582
║  c82d87b6144c8e9cf107cdf2e0d96ee3f19d09d9fc82268ab5472b3bdd65e5f398d29b389a74d05f3ee67a0d86a1eaff4f543416b3a0cb783891c8d24201d6bb
║  abddbe1feaab8937cfb5d750ab2521a9dcec2cf72df0c2530fb12aa5267f8779fa602ae82e8bc99a888118fbd69333b3a5e2662640b03001aa225b4e8c472737
║  9410ad7b5bf49889e837898770b1524575d047cd0748c5a67a113066dded5b4f4a2d5075808304068f4bb9d8cdbf2673d3ed3f9bcd75b3c7a98a3b61bd3811f2
║  96343913ccb0f3aba212bfb55be8b9963c3593fbdd3bb6a23daf5782d4d5f16e8931979fe63134c061a964c995d53af047b15536f3433fc66d8e79ef7bdc6686
║  7df8b1f2ead48ec913271be71222103d7dc3e7b4a678c5ccf87b38abf5ad85077a4930fbad5f5e663cd75aeec6f95e06915ae8a8ca481b87f2aa9aaff0fba665
║  29de5303da594d75b7cd87cfc07c0436484251de884b0739f32831dc0564f8744752473270caccac1e4ed3b8d03b1dbde006b91565fff6296910015f0a98c581
║  54702b0210c5cb32edc0c53e71650c2dc1b96d0ca81dd00f71b716ee20df95b8f15ffab859ca132798032f36af1c5867c083196e2ab1d12a2ab8f106bf11e1ab
║  5d93b328f6a193d0a589d505c17370ef714a3f36ff1a3d31324b91f11b777b636c7ebf2aeca013aea1afd6c5eca6b67e0e2f8ce75d5951cefc29ecb41ce77c7d
║  8c230b4fd4d31f790afcf1e469f81b0b71c20ee9f7fd656ffa173af1ca0ef4cf488691fbac67e176493913ea6ec8b06f81f3ff9ffc884a1b5acf9295564651d8
║  90f77f6ed4a08d3f7633f86afcf9a3cc5ecf6b061bc95f916bee739af39a0275f358c879a6dd30c06758f25892c15baab9d8927b83b746f21a3c1a4975fb7859
║  3d26cb564f8ddd906883bc55e58b0e7583ae410a88b9a5dfd7c8a0c301a79a882939ea03747f2c7fe28531c24ed8a17ab5b1601f7a279493de434182ae982740
║  aa80bab871e2c6cec243a87488e45d199d5efab66ed9ede28c65478ff0f6887cea3e77a1b76027af4d8cb6f968cb96b540b2d5f1792df4f8241cf5466165edd0
║  4224c9d6fa8360d9768462c44644c1d7606233049c93095954359b0bac001dba2b84db8a691f4b3c70798e3076cc4e73f1a0fc5862f5ed75f56dee9a928e8d15
║  d686a1a996b3d911ecbebd2fbdbc1e5321056e0c2347bd6eddd224f43b162125f7b08f19a66785a31846fa7793ebf7c8b534ab260cffba838db1427095ca17cb
║  458b683ccb42a174a0c91127fec8b1d40fa3d1814d24b0627126c7bf7931c5186f109f6e04c805bc0ff6d6c2a497c666d5bf139581cc41a12dddeb1be73f37ee
║  c9aca37abc82791622e357bbdb876eba718612636ab09b2ce88f88732adf09b41aa0084d1d0561760bf96f932a1a7c45453bc7777a57ae4200aa09a41eaa850e
║  c87f0205dfc54540fb7d80b1bb88f82fb562d4ab0a86b5f2762cb40e17a41245332518cb99d1099f536020c2b31353caafddd75649a4a8953c0de71767e17e99
║  8bd396c8e0e242a35b912a99b942b23d72f5d675da2c1d50c441999995054a17b36b67f74faf0dd4eda355e0b4d25686a802ad14c5b8b84eee7f8fa0e662f302
║  220592d3b4785d20df0a4fcb9fdea4e5ce57eb449aaa6ab1436824e689477642cf8db3658fbcbcf5235c750de4456d8b6b76a24a94659ef5c37c82e64579f492
║  b9876a4844a24051b46129ba5fbbfeb112c7ae1baf295b4e6b08adce72f485f60f622ac38b318de8acecd60f8c9f07a90763ab2ba713a37d82ffec19f2eada34
║  a7e9b8be72e0df12a1b2579c7610230fa81ae905ab1498adc5d2a3b783e7994ca28978dbe62f53fd4f7e43f9a7bb9694f5616a9296f45c1c7135666b03140a5c
║  511a474997d33f525b202aaf02ffb16ea8ccce97c463ed7ab715ed91fa21f4d20fdb4b96b7021bffe9e94bea64e7b14877f6708c84c6772a49a60b51b4b25628
║  bad66259a06577abe1074e3f26890ebcc836210d1fe5dd51c75785da5f00b003fa9ee8df929b4dfb1aeddd13f461352161ad34f45c239185f2eb32a778514183
║  39a1ff681af750f2846e1824dc6ca3a4945efd55e25f21a02869ca0c7602496c014771b7d7c252a6bb05e3c2c5b51fb20226fc5b3aa6ec245bd9938115d30188
║  16cd60febde319dd911e34fe4aa627399dcb32f6d73c608697ff7395d1c26c88728aba84e815dcdb3e20c4712a8de9385e80537988fa25ff195ef6dbb42d293d
║  6e8e012841263be12bcf31101b01217f3f8a7f967d7befe8c3a2bad1625fb70523aa85051795390276b9edb8b0479a6dff4f88a90f35e8852aaf683973978403
║  0a729b3f55371aa017fa283ff4d069b9030b47c8bf96185833357759b0f06be593717c5e8fc89f00f28f4493307c36200fca26d93a69f160ebbc59ab95b4b633
║  f54fd2cfe92baac70b97541c23a428d38dcbe283ce637c93b5706cbda62c4773a9e3f1aad340d83471dfc4efb83a9eeb573b552dbed550ea248ffc89bc6b9f0d
║  5d09b57b7302ae5749f2395b86cf4b001a7a5be29f46da4f599637d52ab04d77efba38b7d0439ec8ba1af1d0e1b165c5e507cb74177b901c0ed8729fb955dd52
║  f446a518e2879eb46e3b8875d5e27b8d7bb828362f4f403ce0d558f7e4eef20bc8b6ce86cacf5c32587ec1b53891ad9d533b53a0de4cfcf150b2d3ca87320265
║  8f017a3e3b9aa4d25893608e9b7e43b6c836b5de3c5ac564c871982abf460eeb7777b7bb835ab96234032e19e575e099bed878be99fcdd1cb5de47228a953aaf
║  35162845a0666c24a633182d36e6ef78ec7841498e444481f8418334b3b0dfea0ef10afb7faae968502efa55ccdb399f4903d595bc32537884497df60f84d4db
║  93f22e55547f920366fbdc17f4b396f343700bc86d62bc01522eabe93dca6e7146e8b4335bb35b55c245dd7de9e09663ba455fe19497932d7705aa0eb7858a6b
║  010225305c5e8da9c9f0102a587275c0c2c4cdd0edfc465664c2061927333740586aaac20d32426aa8b2b7b9c6fc07174083ecf3184f636d787b9ed5effd2637
║  3f6b7b80868a95b1caed000a161a242e343e4a
╚═══ 1 ═══╝
*)
