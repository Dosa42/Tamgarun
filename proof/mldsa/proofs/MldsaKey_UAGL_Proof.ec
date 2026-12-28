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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8d77e0d35b069718abaa480634a3640ec908c0dc1dbe622be9f3843290c18620d2d5b5265abd6b049ef9542c0f27c365ae5ebda00f95cedf13212dc5930f8e03
║
║  bcc7be6a12b373037b98180b594131efd9b9f1f7355640f63b6d3b7efdbc4a9bc72f5b0de185bfa10b66ad5a02d8a4b55ac73c083d430a635caf210f2204c5e2
║  e32957a7d92d9420a9da4b5793296a2eb190f71bee1433ad2b9604054239d7482bc95e91c6f704d731b933f170441e892220395634df8823d0f3fa01b767902f
║  d271ed26c3ee34bfd34d9f9f4dde8888bbc7cf70a5218bf08ceb724e60c1e39b2423535bebad9d86c5c76c8393ba638b2bc46dc079b2ba6c678fe306fe264580
║  e3d67b810a5793e54650c54a11f8a666291ca8f8404e56ce21ee1dcf49a54313854d3a15a96b3bdbc2d43ab2575bf81a570e9599eef40fbc2f875a499e755a3f
║  18c1d15f8e8b76a492c3da4de8eba5a0504a3e4e6e41f162bd804359e51b15d257b39bb687e20e98e7752785aed6f52f38eee966d239be5589e78f8d846e7e79
║  72e97bce2af1affd5e24b09a03aadfda42e26fff345053dfb761ef1906438281a3ee518c2222808d79ea8e577741c018de1a3664b2dd42ca0208e2ec0994aa25
║  7af0211d1ce1565ac0c36bc97305d726c4b2c25292334f2251d6edf9b41f8ca6237adae7e900715239a9e010997ce7d7c9c3c6936c7d1aefb964448f9b2499b7
║  b8043629eeba4bca88821cda2372fd1e6c5500351aed7c53caceb059cef44a25630316e9ee3d0c99a5ab208c7ebbfad080879790a153ffc600695e7a6ed404e3
║  9d2d6336b7c10268ffe8c174dfb788aaacb7696c935e8781457e7e11f4ed334fe1199004dd438443ed1ee1588487c19ae86af81cbf56c90628a2c3f409232f0d
║  eaa06c33f0dc780d476c8abec267c4c3ad835e21e56e4e026a1ec64eacf99f2196ee4b8d9f70e9e87ee2560dfceacf7d4c0592564fdb3c0294aad36321c4e8cb
║  e4fd651080b3be0c4fe0e9d0001d0269932b223fd2768a129529da6708726382109d7e5772ad1f39befbb0a2630b8c46925f5432b9948260f69c114bbde991b7
║  edc3971e5c9d50eb6960c5f2652fa5148811fe279e8bd8014e13d234c71d2d6cd0d2e48a412c06be03ca9e0e33f020eb617c430178ecb256fcbb4910956c70ab
║  36417cd4befda2e686833d8decc1d4408ca29fb7bd80182268210143a0827eb8477ad375ffb6d4d6525abede7a76b1ac5dfd804a4e7ac7737654ff132f3e081d
║  eb58c07a89256d5fe35a289542072afc5f27a9d8c8c0578f75acc8abcc1d9b5542616f2e72552cc8fdb1e714a5457d67c3b15e7977ae39d377db15b7bce17dab
║  fe9cfa0a33a320ce952d1739ddc2d20cb3f4c80360cac2952b0d4b622f3eadb208201baa2f3bbe1a1024847070f680d09b3735acf184b25f153f30fddb092147
║  e434d9d5e2ba34d6e3d54308738e37719df351522afb422b1386ad76838e9f99cb11c11528df8637a3921806466bc87fa74c9065d6349cb7baacb1917f05ed75
║  e411ade41c6940c3c7c2623d2b05a25ba0d36b19f07efcb4fa1ad68de5f62f3df82a5c7343dc703648ec193005051fea379921887ee30bf30bf5288f83fcb4da
║  49555506b72903007f14a1132d18c39b43009ef8e9e324c70d3c13ddb4a104ce48ea0dac46551d29f9b04ac32a5a27b8ee57867c15d6bfe1c456f083e751b3cd
║  1a45ba905c853c7626a028bb3bed6a910c45b2c76f33d9ef56024f167b88c76dd81793adb9866d739a5247b328e14bc92b2cfa3943e7521ca3fd54f694965891
║  b06f98cf006c3ba853de26bc947224fc979745e1e845b58cdb888f8bb4cff8738579ad309e7df21c1e5719d28374443a7a609584debf739b90d25eb5e47a2c89
║  7cc1f9f4e03e96312394ce68ba307bf832e6e8b65e7c6eb150b759402e98a81e6a465fdc6279024890f78f65c950b3e996ffc7200d7469af17a0e991953b8237
║  6df90083f1fc6295e9275a8ffd850350b0b2635037aaeccaa2af821f5761d9b1c43ae770710362603aa0c81e7b611dbcf6bee374cc90ae52270880c2f92cb9c7
║  519cccfca21d3380d030eb1fd736f9320b1cb02bee79c0ae6192ba6c7be1cfc8a04584b85de5e8b471157749be72dc59928357ba23360cfd463d18f9cb45466a
║  395ca200a6dc942ed0a48ab295fca1eef7ff159f0353360f1ffa4e2933d857240921af249aecdb9420210cd5b5e0ee3ca157eba0958a9a037ee9cef0e654a227
║  e7df4cdeacddba49b4b3f29d4237a2ad54cd0800710fbb2ed71c2828b42d3884c6bba7ac71b5db95517910907972b19834be4b28187df014836f14da376d4947
║  789b32436eb72f7720988b3b8528d4495e36e9ee1851ff490358e13495a3b61a4dd6c961fe53d7be98a8099d57ec52243be5649628a0b783465d0fc4b8ba5254
║  73189f4c0b518deac3a732b3d067ae03548f8f22a1e786bafff8894f4df92a5e67a77621f06a7498eea6f7c5435037fc4a4a0c060d182f15783a7770eae9f60a
║  38a32fab1058fd9f01b0453da4ad1002824f816fe0c68fffa53fc1402e1c70c9b9fb81f61a6065704d46d5e957de7f03cabd27618740164cb85dfb87c7086a7f
║  531f53297c38b0503074f379919f26bf9f9153265c24dc036edc140a4ea349fcc021c03b412508e09b79782031b8427f3066504581fa89666bf33c8018847d34
║  b3babf8db8fbdefa2d209980b8300dd4418b335a6cd01d367e8dc34358bee36b642e0ff9f856b6dbfcb9866f00bb9d412acaadee798fb4c7ec3278ab96edbc8e
║  7b6a3c1373399591390583b9bae1809066ed0c1f4be2d02fcd3e5c829f72693a6f42d11c106fd453b1a4e6590045cd702c79494e73269439fabc9cccfc390fa5
║  7a69729e424f0cf2562e179504663a567e6b1defdac5c6bd3fd14966a552212432c3248d1c2fe7ef6a0c18a5086016f60764281a3efe2f935bec24279d188261
║  2c1cae898bbe6dc1ee7ae09a9ab955c5bc5362fa46b10c03376f15442c1511f454dc9cc70c518ef1c48e2b8520e4a2aaed1998eb2ec35e3249e5d568276b2681
║  12c366969ae7918c0aab82d2280751783eb0440e0439c06b01ee6ce59c4a1195186b482b1cda77b8b0cfef9ce4aa37017aea678ee7b10e60a6318b6d35876961
║  3edec90a6b5a8aacb2bcb27290c3dff1eaa07bfc8aefc8ba79e6c2f5a7422dad566228a3823f6fda3f14959e7edcf9cc8ac2798898249a83984b678f720c4e75
║  40ab98ca80bbdab8fecbdca8bd6fb1f5b590b79e137a93e37bc2d525b47ac35a97cdbd2fcf99a65b4b3107e430f0fe390ba2a57033c52ed81383166a1554a84d
║  50eff8dbb79302d8544c5a66e8be4b8863d5f5b452824d742f2bfdcafbfdc35af2e4688696dc80581f8b9a05fdfdfb57156dc3c3cf471609fbbc12142f51c354
║  2558fc3f501ca0a5bea5fe73b798a663f76aea58b4bcbe7266d3ee16063d463dec157349fa51b3c14f4dd4a624c21998e70d3eae318390c20471921cd7aac188
║  2b20e39277b262d50dbc3b4306cde3c8fd80f6f05040a20fb47205085783895b546c8614f6f93c3de5f6fcb9df68b1feb942c6f662e5e63a3cc27186df2fe661
║  3b46e86410a3c617b88f3b285e89437eaea6ccc45cbf1233d66f0a14cd8c9cfdcc5a4a4a6d91947c16b2b471fef25823cb58f4a8cea630db65b163a141842995
║  8a90ae16ebe1870f24af09fef38930515991123996f7166f7a8d5bb47654ee85ed5a35403216706a1da8ad9e31cb45aa8ef176934b03757ef5a5bed6836fd7a7
║  cb647fde9c268f203485808b2da33d48e2933ffdc7ee882341d9df9c6a0d4ecf5cca011d80c8c7eda088298e9cf1432261ec916f76bdfb9562b0be2cf96988e1
║  95e342c01215ab8e8bbc5bae7f1c5664ddc44e36a495ccdd4333972f39b5120445e985fec1b4bac45aa19e8af4cccd580349a810d5d66330119b2da57b21afb3
║  8ef5cb5a76e620d9a6a1a6ac687e64db760114af3276d41de8f87569c59d3f51ad867d84223debb453f04b39e64cbc1ca81b9368e2174e1461a7b9813ebf1b0e
║  4e759690f823d7eac71a90a4043bfc481c10c84b1c104faea8c9980c12d3c338844949aed972e5c43d83e70ac65e2409d69a1186a8b377712437f602240d7b7d
║  7922462401d6a671db300af10ec4b961dcefdb594104e2f5ff70ddbe52af8af78747e2a6d11ca6bd665ee98b771ac18d615aa4ec70b0940585a10a1feb318096
║  ca6993ce3410ce048efe35140b43e3e612721d56f0cea89cb8c4a8c4c5187eb80d07673297fdc7748a1c6282baa30fa05b65fd7310bf04d6d010ef47a4646915
║  9e502d2de19e0d0b95207e6b6c26a2d95d8a539cf7d3aa239999ffa195a57ffecfc49fcb5d2b6f071b6625176b92dc6de68be5671702668e94431db8e4aad2ca
║  8c46770cb171a23bdd3e829c9375c8e0dbb13c72fe1b4e6a13ba5c16e71da44bd94a1218c39105a62f6d7ec366fdedbe997c023b6613e6d72ba4d03604af5cfe
║  c7eaea87320de00408a5aae91e8fedc86fee69a098d9bd6f527397644847c65618dcfbb05ed8a9fe5f60620b39061d33019df460a0269b169c13725b365ee363
║  876549d91f3d2e04736ce4264f4da352008508d2d790e4d9e3f2152480ab491588fabd456187ef154a7cabd3ffbe8d96b1bfe78936fdf646672b988e1cd8aa82
║  6186e11a765fb69ddb7ff1df1b3d97353bf7a5160e9de95228b01f0d80b4166df4a9d9ee1a61ffeff8f86658a5cc135f0d9f417fb0edf62206121723e76fbe4c
║  d82c3e40253b03d52bf0e256f9ea325090f50096a72f7a23fb2464e35180d46a98a87a8d92f369d128a5064571e2d527f6709872b03830b23cbebe286b28283c
║  a94edbf1832ffddef85cdcb0a35945ae8ec3ff066074f4bce8ba09d22a82bd1d581645cfe89c22874059ffba0769d5e300fa41b86c45c258812786b94af1848b
║  95c903cf38264877c076d7a8fdc553a3928a753bd36e01674b69355daf9a5ba536fd19456490dadbb6f2ae4cfc00fc7e706a10da6ec73c81c86f332333eb5d37
║  5e4a9426063d7423724bbef62ef2d578f6e121598f85d13c46e397861c029eb6d95828c59130548415ee1f6defd97e7ada93dfe376daa89084fbd7a78a41732c
║  3143e0f2537f9facc5ff125c4a97efe690e08744466fa6e67bc5fe0e7b9d986926165a127550b7289ba97e9fe601662bf184ac865b91b2e1eed787a80f726c6f
║  32d7aafb40617d3bc7c30bc78f9d29e8d83c28d1409c49e7c2503d6b5cf741b0d2ce85702e3f21ff170c7447b5ec0bbb022c5f3bc51d233aca603227ca486774
║  4cb2fb19329ce89a3ba47ed4adcbce8a4168bdeb9fcdd7b5ed9e5f3861664326779afaf653c11f60598f7153582aeef5f480c67b1c99d2470cd5a4ab50dec1fb
║  a0c196bd4749b4fc1f9f7339ac1e539000c4b36c3a5fe857b4178febd88760d34827888842076836872921f5e715a53fbcca278a75d565b65e30c86c3b84cff8
║  2f5436f43a7a7b0dd476cff181ead404a28087efce1fd66e2ee4b6002030d3ddc606854bf6415ba67ae5d8d11fa3928e58f8fec70e9367505e6c10f450969563
║  5beed8f6e4a2434073119f7727e954dffd423a2abd9ab64bee8a2736eb461d316f117ff49da6f7999c544a815892d17bfaaf46ff1400b1c71072c33ccfcb2d22
║  e393f99d84735791e3231d268c06581e8644f420644b788d5d445ac134ea07f0979dec65fbcd3d9ed7c4746e9329d7602cc28520df76356e447f2a3e559c1f74
║  42d9a30b49efe1cf52a741ecdd1d83ed3b67204354e2d01790b3e3d4fbd6954d4571cfb0d1ab30bf95b36e4ff1bdf73139b823c06b8307e97847cc740fca115f
║  050036e78b7b3a06ed6c1349807b4aab944dac6b2fd068834c8a479f428d69db76d7b3dabeed9536421f5442545b668e073de7ae301d860107dd955f49b58a92
║  c457ba57854a8a43d2ed022c1ca81a24e285efedf2fbaed0c96e0c1b5ef1b6fc277434b9e470c183b4062ffee6a8f519b396ed48d6e179829bedfec95367a15b
║  381ea108e3a44eb440d15ceeffb21aba57e18dfc554fa39f63d4e16719e396233e99a2ab5169a51c2fdd9256a5d80588e7213864417f9a77e043805f6336b028
║  1fc5a56aa17127ecf9a9adbdd37168ead5b33ef21b7f9723b1b67c26c888d386bc75769f28deff08eb3681e834bdb94e8f088f1db66d43a59cb2cc21631ddb22
║  dd800cb02d95f43d9990facb02622d10aeb3439d72a9fbb80fc4087210e2f79585f79734ca37ff9f01e39c898bc76ccda882ecce295c3d2b4c4ebb48edfaa569
║  ea6f93677ed5440c5f768c36e9c8590f1f941a104acdb294b6377d572b79d217004597354079002476244264491e8ed3c8084b8e805ad41a4e8cffee6eb7fa82
║  b3bdfc62bbe026e7240be46bb2e6a7c06712e9a7594902e13bb83899ebd4f23e7b302954bb53f860dce23852a039ca001ce3484723b5314b66ed8795cc183c75
║  18aef911131c3342484b6d9fccd7dcef18a7d3050948878e96d4f7256e787ba2a406107495abd21ba30025293c527494c5000000000000000000000000000000
║  00000000000000000000000310131b21272931
╚═══ 1 ═══╝
*)
