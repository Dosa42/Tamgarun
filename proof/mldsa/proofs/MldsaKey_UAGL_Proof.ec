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
