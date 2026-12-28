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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3a66a47a4fb51ee35a1daefadbf5ad22d7ae4e044d1826cca800c6b3635c95c32b06120a1b312cdf8e01e80a5ead7814959e24f88e343fec90dd7e657d248d0a
║
║  94581c0a54693ec943f60938d472428d73257d4d9e179eb617a7f5b76dbce89176afaa8f256d064e63fbf86484b60eee1ca70d0243f9d91199992c0c957d1701
║  fda5a7961af5a23b842083a7d980e5eeb8396663d490450a789a34093fd5a0add28dc70fadc3e30a66b71bcd67d4623338f3221bacaf90533852b06ead3588c0
║  939a7f9b8e42dd41e89d36d2aba1994ef94225321afe6eb8b7c40568a84329aa90244e329b798cba74b7b40a14223c19566ea9c1ccb9f4ff761ea7614d4c3e53
║  9012fd63a78884b31fc6f94e8fcf0315a4b70ad4ac44caeed2d55999476c4bf34358cc6a5c826efbbb77bde0e281c6063f361f11b7c2ab84ec129d34ba71af73
║  0d5fff9b3caa15ad631f2af9522b3c9056df8c78e360a49e14c6d2cdecb984bcc9fe0ac85f3ab569f3da4e1a6a25b5ac1a654bf015c4a81802591b4cfa2c6627
║  067d49c5a701b702d1a0bc4d8880e486fdbfd170cc6201a8238fe8b8b7e42cd537d75888f6e4f4bb4efa9e77083b9bad39e4c7ab4631ae4e0b1874de966cb5b0
║  16221efd449e495188afb59fa3172e6532770466904bf987ad54a5927433ab23e9426c7405cf877667fc157a7ea205409b1a89130986161687dfcec3808d84a9
║  dc64a2cbc0d524a77a34f1c9c0d479f613ae0e6aa4045e9c07b6630f93db3be738ce4d6ab81ca4f2e85e9ad22e0acb5e35a419117fc00d60189c2528f7764a76
║  13e263306da680255c05bb83017c5d304ee64a1030c8308e51881a0001b142ec6abab26bc08860ae39a0d9cc92a00b699e090ab4bd5b4f170450e7abab8666fb
║  83abb916516c0be0ceaf659948afd3ae93c037f6db396cf20c0760245f833a3e71b0f59f74285cc3e6d6dac8bdef40dc759ad3e9b967bd9f3ee45a8ae86b93da
║  311529e0b3827555d9cdd7afa9cd850dcda4f9dd4e7a787e9fc4d131c2fa1525a63243ee4a6bdabfc9353d364b247bfb7a1b339d0e74e39c4bb3bcda32be9f4c
║  1af93dc8ef60528ef1bb936d06c4c9b4f65acb3b170ba28eeee5f6011a9ea793149bd436d7181e12e4e774f76a5f1f556fd97b70c9128025890c603441885a4f
║  31d75bcf016cb6d53e079f27b255a6b5f4a32487a2f9f095eeeeea1ce93d9858ba0e8ea695f468762a9a6b38917c478e1f90f8b1b7e0102cee51b97a617cbc88
║  d3dc303e2fb0bd049cafcf4d0c05a3dd76beded9b60cd45aae1435404de5b935a557904a78955b91a1544f17c985f3fbd11275f41b8b7ce37fa892f65214e32b
║  81cf23865c1b33e115a516c8e82da313f4b5758216cf219f1a1a8eb5b53922bd85090457b0f06f1b946647c64955136535364d2313e467851a7ad527c00ac084
║  42c67b876b9afcb429965eb585d42395561d0a416103adfb83b1ed696b2af24dbdacc9cba9ab56e662b900342dcf695bfa3a8f69b668c15a609186a60f667361
║  434a818152a0213ce2de95d99268507935159cbbe2b31ab1691a54254388b46281d68b31b015f3dc6bb516b76f3532ef0a51009a849847a8aaf18f18178f480e
║  79b88d6985feb66d3e9b6258d6040eecdf5859164af1e0a74e408db20b9fa90dff1531a6f945da2b2cdfac63aa01ae7ed0f955ceab2268c1f294e8b7918024ec
║  6f20ac01c47726e1e87b4fb5786f458ff15bbc5dff718bea2c0998844672d54c6ffc01d7f33f8d9ad96ba3a45256d60aed6539a6b410a82f8053d9b74bfaa734
║  5b18f74e3b1165cf4ec7abb410086a84976f1913c35ec8645ceabd23d15f312722920b05ef4e0c7b4542247a3bb2af7d02d9897d86552b87f6ad1252989e0d08
║  a112733279fca1d991a21bcf621407c61e5cdf81d1d4db6bbe84734f72274bd5284809ee0b71401a109629434ab194d94891eff4372a9372a61809f717ba8e08
║  1441ddb9873c57af260c5809e6c57d12fa2837c84e528fc34948ff1621307972f96b64954b2e09b8ccde198b622f38ea14d4c73af1820eeb4b6f7bacd0f622a1
║  bcc7b2e005d6ce391e5bc4348a1cab01916e9e3a5a6039b52d1620311f86a4b15c9e1377d39ec6e2d2f67b6c3b99c1264ad5cc1df4fcde9fb9c75a931b4abc52
║  7cb31faf6012f7eb0ae202a2054047a03814a98b5b1aa9b48cd02aa5799983f788874fa9dcb34b4b05fc266cab3b8326e47f597c86ce99f25b9eae9f24a96d25
║  4401223d856416e2381160701110dfe84003629c54ae03d625740d5b90e2b0eb4a7414ba70413277f51885112c8c59e9dc27ad48397855aa4d61aa60ca36090c
║  6b929b019adf7f1172eb37dfc200090ec92c4b693859e097df7bce88753c44d8c5a5d7ff2820c2c2605d5fcd544f6dc9ff326ef1b57fa32a45f5a73f3e099c49
║  7c3a088c2a600f5c5802c1db6635913e5cfaf4c953db493b02b47879a37290faf361130285be62f8480f7586a1b254e27ea10ff8226166d27d2e5c1b8e940de4
║  032366c1c825248d0e8a9ba5ee40a4e4907b81389d1f9c111b6005996caec456df1bf5eb06d2d119fb366b484c4e475615378a732b047b3badfba853f3ce7e4d
║  b4d9a35b025e15073aebce43d9265fdc0092ad8dc6f073e24d33fd28823f291b5844430ab1f51ddbd303cbd29a13dd54fc86dcf408ebf6538caf085b01dc0763
║  644f217750109db8a896a9541cb3a53ddfb66c0d2ca37dc246c8f7eddd49bbefa0c72a046669b38299398990624239101ebe978b9c71bd54b7f87514cabf30ff
║  57f2280d987df9bdc0055d1f26eeb312e011d8c81de6008b59915aab772538fd89d2d89fe7d567dd0a0078fdce81137f47846ff5ab9529abb31f6cc4fd593803
║  21cfae6833dd2ce029c6b4d5c2326625bff464c81e2276542b9ca39836cef1e6c46d5a8f857e723fad4fd042ba70a55872320a7ae40cd7999e60b1b2b9de24d0
║  4f1959f097e3ca491e45f4bc2f4d96e736250d892ed2bb756507b651fb0361127ef0b284f7051ae6801f8c2ce65fc33122f7b1023612d876f3b07e28d5cc31e9
║  ab717857dcf051cf741f3896b20ae58082d3378e7112b52db761c280311b65faeb456e484ff361a7b120ca53ac23788b3d86a60383bf7b69a1af8511a53c8ab0
║  81d1b05b4c4f1cafc95a3126f8701c108b14f87aa2da4d74010c2816e12e3c81242cb88c988fa158b5b2a0dd5a76eeb951b4e00f1e53f85cc5ec84456dd068c5
║  061afc6192c57adebac6cf2e23c40208b93cf850520a874fc1a5870bb70ac3b20f34ce27d0f36a0eb89610682305fdcbcf57667c95993ea6faf93b4b15bdeaf3
║  d54617b392e6857db5cdb80a17980c4436323a18c840f385b8705ab56e324c38183ed6e73303e114dccc608ca0d8202d1e01a2122bdcc3863a15828898472f86
║  ec9ead21e6dab81bd7e5c1ccec70de018abdb83bf5b78869d65f43f785b72dada000ccb6bcb6b6640f3d9dd3b1ec9ffcad67801de3c4e194e5663a47fc2b06cd
║  b8abe73e6a0833fe0a07a08c37aea5fe690f79e762a6a3beffb5e7cb40bfc9777c4133fa4935a81e49e7d45cf3983578e7843d9322bb8353ca07923e1117b0b1
║  e5d43a5f1af9bafa67730b5e6ae49ec883380049007c7152e51861de2a23dc956bf770712e386f84c81b0cc8d01ea0de786416449e81192dbb4c4248310732d0
║  d71a7178b8960d9cfdf3b800c730dd55e0d4104dc2f2a050b211d266066fc599265b7239451f5b45d758d2bff0500cd7479a69344eddca96ebba6368041d7d1c
║  d7915f1a7b42c22dc98a5d2c2a974c8652b87c0751f01df39a1cc9c0050f4822c06cb38cae8fd4e19d587766e973a9e3c44d7e1f8ae0a795fea7d5d1d123ed3a
║  99cf58fef425424e1534a191464418a6c73680d7f9a7a94c0da775192f11412da05c09f8f43bb487808904a7c20df9dd3c8c8c2d9a58a15d486ef958bb1d7a98
║  b9888c0b67c2b23e8ef05d5357ecc5533a71456666953924fabe90363f72eb5bc70742c4ce5d934d76a1813181fdac0581ba390f1c3dfa974f8b7e76b25956a6
║  5ea98a3ea111840a30fea30ddd6ff06ea957e2d3701b7a9168847f5239569330ec9eedc762472d15b004f4c82192b0077eef67ae07e06cf361e02386485bdec3
║  b22fdfbac52bd104f06ebe4e2ec7471ca14a127a75c4e1fb22bcc5d9db8e05b724ff0c50f4cf2574903c07fd0df6e09e4e2613381228455da5678c75fe3b28f8
║  4c8cd1e6c558dcaa8e31ee5359c99c4cd3d36122b174289d75fc02bf00cf18549fffd3de96fec1cfa6bbe548f4605d99f84ed263c06118c1136f0df83b0fd107
║  bea02fc6e4c0d842db201a26bffa6d3fdb51135b11fac6925c06bde5be69b0fb908087fa73c16b5a5f9f78911db6df6bdc4843df8b238ab130ab3691951c00fb
║  5e2cc56b0d2b98119077ceeace908d344096e47d10b222012075f33cde0ba2676b4e9a2e14c34badfec5852059dd490fbcaa5129c2aff79784674fa8168c1866
║  127254ef1fe8f67934cc1e0068088d68c350514b399a88f8bc18791b3b79d82b54b83899bc8e34a459364ff8bcdc38e9160c6373f836de5d27985845d34717ee
║  0272daaf3d3f490938a9fa191ae7d51157487c765f9acadf8a7e87629427c605c282b28bcea8501850f4ac305fcc6243b68de82e936dc3b4f9a525807c89bbe4
║  eb444d8f9af56b36f150b41f4ef211b68aeec3a713ff973f75e66da5417b5249eccb241c96b518e0b613b2aa17a64992eabb6e063cbd89ca1eb448b0723e5eaa
║  7e4c82ca3a9559ab114a9bb06a117515f0db199c451890015e821f48dbe4a4efece1c45a5daf2c26d7b6d8bb69652ebf375dd8dcadf0aedeb2ea64814263ba30
║  374a000710718bb34399a7e71a5b6b1b395d8c5f13134e188e6261c6034a06b49c55b734227a81ca74d4c841d6b518d010afdea7438950ceccc3ce7cdd828aae
║  56526486b86c809b7f303f118355696aef6bd89d89c49eeece175b97fc2a062d6c2d2728a2cf9e6a20c3a394ffa9d42f106fb95c82c90c41f78f5b602069eba6
║  cc9b8cf37c1fa12ecde2f40bae5d1d65ecb94f08ff07b248e49ea799bd411999f2a932379a718f01f44d32a224c7a7bc4e18ccdb6eca90d0faf842ea94e3557f
║  8d8847e8b337678afa107dc1452f4477a1f1daf2b42876b5bb57b35ae2c68386c430fa736e887d06e0f8480c7838316be0f4098f6be7556a0c4e60869ba8d825
║  005e8c5954f0c4eb17fca5e7cd532a987220415b9f167506fbf03a8b1e932f1a841a8a32d5b0d95a56b96723e51619507da6ba978e9a833b4a3a00d8f9d355cd
║  b37c0a5ce5293e7a14e005649a172c820bd892251e13bcbc2d5bebd1f06206991b970d2fdfc50d0218d157dc5bce9c16d96131759fe5d203cbd6b803e3cc8729
║  e71a3e8b9aa28932f987e352d5633d539614172bd8364777bc9d45a5c15e40158fc22f12f79771445ff1e4c5cd4fd1ddbe6c5a99ca410ca75f2122dd4c962add
║  368c4beff8e86f4f327428cd157c628391d0acfe3c7e4c960ef85e1bb85fce72fcc5a79493ac3f79c1b4e2fb088529e07b5c9a96c8133bdb3e9ed73685155350
║  5463996082b1635dc92e353c48b8c4a09c9e50f1cad24da649fee4faa3a79eb3884bc010e49ff2524aab18ae7d3cc314e7ab62002209bdcd3363a1eb5e52177c
║  30358cc101e6e7850f8d9bd5ad25888761d62043a4d3a72ef1f22687a0690eedd66298e989dfbad36c206d3f68266902cd86bd91bd9be6b4c076a12969199cd6
║  a63b4f5eb23dac5346833b95f9eb9c59e4d2f6580d46b7935759d9a0be3b5b30b5b3f201d5264b1fe6ea887b238618ad7fccf9e5bf4acb4c47607487047f6802
║  430743dbf07853cabade3fbd49149bd51be1eaf032404b3520a5ff1c5eea7ccc7e5d7aece0567cc39f9bbaa5d965077ab05aba31f0a13fa15a71490890021ede
║  1a2b46c53c54caec5af3c0b842a0fae0f2ae458cd6cdcf0e138dd6334a49c14be6120f55d0b7140f318c497136f977ee5321a1602ca4e52c57ad7f3feca3cefd
║  9074332eec299c826e463c0d24247913c5175cca7c92872b70e21c477d47f1fd33a0421d1c136877ef7d093f62254523d435504ed0663695a1affb467d0f7619
║  e3092858aea9ebce3812b8c31f36ed5658da330df2ac58dfffdfbabb08afcfa157ddd763b46d448627aa62c387d9ce03922b0155b785a068ae7205b75fe24571
║  72be0c00c6a9f39f2cd1e8de0bafc7c3aa08f1fd0483f4e5e7e92d64ba15b63ac0ff77054790b914a73062fc9d9a077c3f3d713854f2d734781e6053d1b1b40a
║  fcf6ee346c7c91372d6b2f7bbf27a30ee87f8edcf84e6cd30b54bccb0cb96e54d844b7a2f204efe59b5817548c5b574f3e0ee569ad47e343b17a668ec8c35df7
║  1daf7a46ef7aa21ac9580d0669729a882c3f01c25ec717bfa6011e25dde1a103191d09fb30822527ad18f2b62460ba4d9b5899f55f16929dc9d01f9d8caf73d8
║  415184f101161a505e7a86878bd205061a226a8399f630374d5c8190939b9cc9d07dc0e8f4fbfe0e35495ea3abda13156d7499e1fa00585b6e9a9bb3c2c3dc00
║  0000000000000000000000040e1621272e353f
╚═══ 1 ═══╝
*)
