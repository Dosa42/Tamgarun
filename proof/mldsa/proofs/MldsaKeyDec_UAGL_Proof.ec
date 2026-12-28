(*
UAGL ─ MldsaKeyDec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* unpack_pk and unpack_sk of ML-DSA-87 and ML-DSA-65: the seeds and the
   vectors written are those of FIPS 204, pkDecode and skDecode
   (Algorithms 23 and 25).

   unp U m s o c lo hi j A   A represents U applied to the c bytes of m at
                             s + o + c * j, coefficients in [lo, hi]          *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof MldsaKeyEnc_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Regions                                                                    *)

lemma disjNC a n b l : disjN a n b l => disjN b l a n.
proof. by rewrite /disjN /#. qed.

lemma disjN_sub a n s N o l : disjN a n s N => 0 <= o => 0 <= l => o + l <= N => disjN a n (s + o) l.
proof. by rewrite /disjN /#. qed.

(* the source of a copy or of an unpacking call has not changed              *)
lemma bytes_src m0 m rs s N o l : frL m0 m rs => all (fun (r : int * int) => disjN r.`1 r.`2 s N) rs =>
  0 <= o => 0 <= l => o + l <= N => bytes m (s + o) l = bytes m0 (s + o) l.
proof.
move=> h ha ho hl hN; rewrite /bytes; apply eq_in_mkseq => i hi /=; rewrite /bat.
by apply (frL_keep m0 m rs s N) => // /#.
qed.

(* one copied byte, the source at offset o                                    *)
lemma copy_in m0 m a N s i : seg m0 m a N i (bytes m0 s i) => disjN a N s N => 0 <= i < N =>
  seg m0 (storeW8 m (a + i) (loadW8 m (s + i))) a N (i + 1) (bytes m0 s (i + 1)).
proof. by move=> h hd hi; have /= h1 := copy_step m0 m a N 0 [] s N i; apply h1 => // /#. qed.

op [opaque] unp (U : W8.t list -> poly) (m : global_mem_t) (s o c lo hi : int) (j : int) (A : W32.t Array256.t) : bool =
  reps A (U (bytes m (s + (o + c * j)) c)) lo hi.

(* ------------------------------------------------------------------------- *)
(* The unpacking functions of one polynomial, ML-DSA-87                       *)

op ut1_87 (l : W8.t list) : poly = MLDSA87.SimpleBitUnpack l 1023.
op ut0_87 (l : W8.t list) : poly = MLDSA87.BitUnpack l 4095 4096.
op ueta_87 (l : W8.t list) : poly = MLDSA87.BitUnpack l Params87.Eta Params87.Eta.

hoare t1unpack_87_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt1_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut1_87 (bytes _m (to_uint _a) 320)) 0 1023 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt1_unpack_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut1_87 /=; apply t1U_87.
qed.

hoare t0unpack_87_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt0_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut0_87 (bytes _m (to_uint _a) 416)) (-4095) 4096 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt0_unpack_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut0_87 /=; apply t0U_87.
qed.

hoare etaunpack_87_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 96 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ueta_87 (bytes _m (to_uint _a) 96)) (-5) 2 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyeta_unpack_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ueta_87 /=; apply etaU_87.
qed.

(* ------------------------------------------------------------------------- *)
(* The unpacking functions of one polynomial, ML-DSA-65                       *)

op ut1_65 (l : W8.t list) : poly = MLDSA65.SimpleBitUnpack l 1023.
op ut0_65 (l : W8.t list) : poly = MLDSA65.BitUnpack l 4095 4096.
op ueta_65 (l : W8.t list) : poly = MLDSA65.BitUnpack l Params65.Eta Params65.Eta.

hoare t1unpack_65_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt1_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut1_65 (bytes _m (to_uint _a) 320)) 0 1023 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt1_unpack_65_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut1_65 /=; apply t1U_65.
qed.

hoare t0unpack_65_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt0_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut0_65 (bytes _m (to_uint _a) 416)) (-4095) 4096 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt0_unpack_65_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut0_65 /=; apply t0U_65.
qed.

hoare etaunpack_65_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 128 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ueta_65 (bytes _m (to_uint _a) 128)) (-11) 4 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyeta_unpack_65_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ueta_65 /=; apply etaU_65.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_pk, ML-DSA-87                                                       *)

lemma unpack_pk_87_a (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => okv _t1 8 => to_uint _pk + 2592 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _t1, 8192); (to_uint _pk, 2592)] =>
  hoare [ UMldsa87Enc.f_unpack_pk : v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 8 => unp ut1_87 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j)) /\
    frL _m Glob.mem [(to_uint _t1, 8192); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_t1 k_pk; rewrite /pdisj /= => -[#] d01 d02 d12.
proc.
seq 2 : (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _pk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _pk) + 0) 32 by apply (disjN_sub _ _ _ 2592) => //; apply d02.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _pk) + 0 + to_uint v_i{hr} = (to_uint _pk) + (0 + to_uint v_i{hr}) by ring.
conseq (: _ ==> v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\
    frL _m Glob.mem [(to_uint _t1, 8192); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 8 => unp ut1_87 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\ to_uint v_i <= 8 /\
      vout (unp ut1_87 _m (to_uint _pk) 32 320 0 1023) m1 Glob.mem (to_uint _t1) 8 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t1, 8192); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    by move=> j h1 h2; apply hb.
  wp; ecall (t1unpack_87_s (u_leas v_t1 v_i 10) (u_lea8 v_pk (u_add (W64.of_int 32) (u_mul v_i (W64.of_int 320)))) Glob.mem).
  auto => /> &hr hs hL f0 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t1 v_i{hr} 8 k_t1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _pk v_i{hr} 32 320 8 2592 hi' _ _ _ _ _ k_pk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d12; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t1, 8192); (to_uint _rho, 32)] by apply (frL_step _ m1) =>
      //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _pk) 2592) [(to_uint _t1, 8192); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d12.
    by apply d02.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _pk) 2592 (32 + 320 * to_uint v_i{hr}) 320 hL2 hA) 1..3:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_sk, ML-DSA-87                                                       *)

lemma unpack_sk_87_a (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => to_uint _K + 32 <= 18446744073709551616 =>
      to_uint _tr + 64 <= 18446744073709551616 => okv _t0 8 => okv _s1 7 => okv _s2 8 =>
      to_uint _sk + 4896 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _K, 32); (to_uint _tr, 64); (to_uint _t0, 8192); (to_uint _s1, 7168);
      (to_uint _s2, 8192); (to_uint _sk, 4896)] =>
  hoare [ UMldsa87Enc.f_unpack_sk : v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\
      v_s2 = _s2 /\ v_sk = _sk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 8 => unp ut0_87 _m (to_uint _sk) 1568 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j)) /\
    frL _m Glob.mem [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_K k_tr k_t0 k_s1 k_s2 k_sk; rewrite /pdisj /= =>
    -[#] d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56.
proc.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _sk) + 0) 32 by apply (disjN_sub _ _ _ 4896) => //; apply d06.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 0 + to_uint v_i{hr} = (to_uint _sk) + (0 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _K) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 32) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _rho, 32)].
    + rewrite /=; by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4896 32 32 hL hA).
  auto => /> &hr hs hL f0 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 32 32 4896 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _K) 32 ((to_uint _sk) + 32) 32 by apply (disjN_sub _ _ _ 4896) => //; apply d16.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 32 + to_uint v_i{hr} = (to_uint _sk) + (32 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\ to_uint v_i <= 64 /\
      seg m1 Glob.mem (to_uint _tr) 64 (to_uint v_i) (bytes m1 ((to_uint _sk) + 64) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0 f1; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 64 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d02)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d12)) f1.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _K, 32); (to_uint _rho, 32)].
    + rewrite /=; split; first by apply d16.
      by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4896 64 64 hL hA).
  auto => /> &hr hs hL f0 f1 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 64 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 64 64 4896 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _tr) 64 ((to_uint _sk) + 64) 64 by apply (disjN_sub _ _ _ 4896) => //; apply d26.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 64 + to_uint v_i{hr} = (to_uint _sk) + (64 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\ to_uint v_i <= 7 /\
      vout (unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2) m1 Glob.mem (to_uint _s1) 7 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 7 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d04)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d14)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d24)) f2.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_87_s (u_leas v_s1 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 128) (u_mul v_i (W64.of_int 96)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s1 v_i{hr} 7 k_s1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 128 96 7 4896 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d46; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _s1, 7168); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4896 (128 + 96 * to_uint v_i{hr}) 96 hL2 hA) 1..3:/#.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at Glob.mem (to_uint _s2) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at m1 (to_uint _s1) j)) /\
      to_uint v_i <= 8 /\
      vout (unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2) m1 Glob.mem (to_uint _s2) 8 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d05)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d15)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d25)) f2.
    split; first by have h := vec_keep (unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2) m1 mem _ _ (to_uint _s1) 7 f3 hfr (disjNC _ _ _ _ d45); move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_87_s (u_leas v_s2 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 800) (u_mul v_i (W64.of_int 96)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s2 v_i{hr} 8 k_s2 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 800 96 8 4896 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d56; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _s2, 8192);
      (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d56. split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4896 (800 + 96 * to_uint v_i{hr}) 96 hL2 hA) 1..3:/#.
conseq (: _ ==> v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    v_sk = _sk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168);
    (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 8 =>
    unp ut0_87 _m (to_uint _sk) 1568 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] /\ bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at m1 (to_uint _s1) j)) /\
      (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at m1 (to_uint _s2) j)) /\
      to_uint v_i <= 8 /\
      vout (unp ut0_87 _m (to_uint _sk) 1568 416 (-4095) 4096) m1 Glob.mem (to_uint _t0) 8 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3 f4; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d03)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d13)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d23)) f2.
    split; first by have h := vec_keep (unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2) m1 mem _ _ (to_uint _s1) 7 f3 hfr d34; move=> j h1 h2; apply h.
    split; first by have h := vec_keep (unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2) m1 mem _ _ (to_uint _s2) 8 f4 hfr d35; move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (t0unpack_87_s (u_leas v_t0 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 1568) (u_mul v_i (W64.of_int 416)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 f4 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t0 v_i{hr} 8 k_t0 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 1568 416 8 4896 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d36; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _t0, 8192);
      (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d36. split; first by apply d56. split; first by apply d46. split;
      first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4896 (1568 + 416 * to_uint v_i{hr}) 416 hL2 hA) 1..3:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_pk, ML-DSA-65                                                       *)

lemma unpack_pk_65_a (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => okv _t1 6 => to_uint _pk + 1952 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _t1, 6144); (to_uint _pk, 1952)] =>
  hoare [ UMldsa65Enc.f_mldsa65_unpack_pk : v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 6 => unp ut1_65 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j)) /\
    frL _m Glob.mem [(to_uint _t1, 6144); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_t1 k_pk; rewrite /pdisj /= => -[#] d01 d02 d12.
proc.
seq 2 : (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _pk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _pk) + 0) 32 by apply (disjN_sub _ _ _ 1952) => //; apply d02.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _pk) + 0 + to_uint v_i{hr} = (to_uint _pk) + (0 + to_uint v_i{hr}) by ring.
conseq (: _ ==> v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\
    frL _m Glob.mem [(to_uint _t1, 6144); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 6 => unp ut1_65 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\ to_uint v_i <= 6 /\
      vout (unp ut1_65 _m (to_uint _pk) 32 320 0 1023) m1 Glob.mem (to_uint _t1) 6 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t1, 6144); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    by move=> j h1 h2; apply hb.
  wp; ecall (t1unpack_65_s (u_leas v_t1 v_i 10) (u_lea8 v_pk (u_add (W64.of_int 32) (u_mul v_i (W64.of_int 320)))) Glob.mem).
  auto => /> &hr hs hL f0 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t1 v_i{hr} 6 k_t1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _pk v_i{hr} 32 320 6 1952 hi' _ _ _ _ _ k_pk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d12; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t1, 6144); (to_uint _rho, 32)] by apply (frL_step _ m1) =>
      //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _pk) 1952) [(to_uint _t1, 6144); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d12.
    by apply d02.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _pk) 1952 (32 + 320 * to_uint v_i{hr}) 320 hL2 hA) 1..3:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_sk, ML-DSA-65                                                       *)

lemma unpack_sk_65_a (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => to_uint _K + 32 <= 18446744073709551616 =>
      to_uint _tr + 64 <= 18446744073709551616 => okv _t0 6 => okv _s1 5 => okv _s2 6 =>
      to_uint _sk + 4032 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _K, 32); (to_uint _tr, 64); (to_uint _t0, 6144); (to_uint _s1, 5120);
      (to_uint _s2, 6144); (to_uint _sk, 4032)] =>
  hoare [ UMldsa65Enc.f_mldsa65_unpack_sk : v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\
      v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 6 => unp ut0_65 _m (to_uint _sk) 1536 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j)) /\
    frL _m Glob.mem [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_K k_tr k_t0 k_s1 k_s2 k_sk; rewrite /pdisj /= =>
    -[#] d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56.
proc.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _sk) + 0) 32 by apply (disjN_sub _ _ _ 4032) => //; apply d06.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 0 + to_uint v_i{hr} = (to_uint _sk) + (0 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _K) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 32) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _rho, 32)].
    + rewrite /=; by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4032 32 32 hL hA).
  auto => /> &hr hs hL f0 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 32 32 4032 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _K) 32 ((to_uint _sk) + 32) 32 by apply (disjN_sub _ _ _ 4032) => //; apply d16.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 32 + to_uint v_i{hr} = (to_uint _sk) + (32 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\ to_uint v_i <= 64 /\
      seg m1 Glob.mem (to_uint _tr) 64 (to_uint v_i) (bytes m1 ((to_uint _sk) + 64) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0 f1; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 64 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d02)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d12)) f1.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _K, 32); (to_uint _rho, 32)].
    + rewrite /=; split; first by apply d16.
      by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4032 64 64 hL hA).
  auto => /> &hr hs hL f0 f1 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 64 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 64 64 4032 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _tr) 64 ((to_uint _sk) + 64) 64 by apply (disjN_sub _ _ _ 4032) => //; apply d26.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 64 + to_uint v_i{hr} = (to_uint _sk) + (64 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\ to_uint v_i <= 5 /\
      vout (unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4) m1 Glob.mem (to_uint _s1) 5 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 5 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d04)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d14)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d24)) f2.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_65_s (u_leas v_s1 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 128) (u_smull v_i (W64.of_int 128)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s1 v_i{hr} 5 k_s1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 128 128 5 4032 hi' _ _ _ _ _ k_sk => //.
  rewrite smull_mul 1,2:/# e1 e2 e3 ei; split.
  + by have := d46; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _s1, 5120); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4032 (128 + 128 * to_uint v_i{hr}) 128 hL2 hA) 1..3:/#.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at Glob.mem (to_uint _s2) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at m1 (to_uint _s1) j)) /\
      to_uint v_i <= 6 /\
      vout (unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4) m1 Glob.mem (to_uint _s2) 6 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d05)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d15)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d25)) f2.
    split; first by have h := vec_keep (unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4) m1 mem _ _ (to_uint _s1) 5 f3 hfr (disjNC _ _ _ _ d45); move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_65_s (u_leas v_s2 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 768) (u_smull v_i (W64.of_int 128)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s2 v_i{hr} 6 k_s2 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 768 128 6 4032 hi' _ _ _ _ _ k_sk => //.
  rewrite smull_mul 1,2:/# e1 e2 e3 ei; split.
  + by have := d56; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _s2, 6144);
      (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d56. split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4032 (768 + 128 * to_uint v_i{hr}) 128 hL2 hA) 1..3:/#.
conseq (: _ ==> v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    v_sk = _sk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120);
    (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 6 =>
    unp ut0_65 _m (to_uint _sk) 1536 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] /\ bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at m1 (to_uint _s1) j)) /\
      (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at m1 (to_uint _s2) j)) /\
      to_uint v_i <= 6 /\
      vout (unp ut0_65 _m (to_uint _sk) 1536 416 (-4095) 4096) m1 Glob.mem (to_uint _t0) 6 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3 f4; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d03)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d13)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d23)) f2.
    split; first by have h := vec_keep (unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4) m1 mem _ _ (to_uint _s1) 5 f3 hfr d34; move=> j h1 h2; apply h.
    split; first by have h := vec_keep (unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4) m1 mem _ _ (to_uint _s2) 6 f4 hfr d35; move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (t0unpack_65_s (u_leas v_t0 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 1536) (u_mul v_i (W64.of_int 416)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 f4 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t0 v_i{hr} 6 k_t0 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 1536 416 6 4032 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d36; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _t0, 6144);
      (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d36. split; first by apply d56. split; first by apply d46. split;
      first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4032 (1536 + 416 * to_uint v_i{hr}) 416 hL2 hA) 1..3:/#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeyDec_UAGL_Proof.ec ◇
║  kapsam ─ 52254 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0ae9ab6351ff7a9e71ead06f5456e0dfdc4255e48a1108c38af98b6f4fb24e772376d73d1c7acacbb7ff0458c7873fc96076d344ca466d183d48e60d85ac3606
║
║  55a67ec5b7bef35f5939f48a4449576dd272b1f8e021198385bd8625a60a720dbdbe537df14adfbdcd0bfb4cb3ca223b006e2915bd36fd431cdc0ceb6e639228
║  4e8b5d805599d11aa8e21ec8f9c8722bb1a01f030905b39a0f51e0aa3b3a88cff7c129629c19c1a732e8ec659c5c134055765cbd1b51d8d4d10b31a84eb06b92
║  e88a82e24020f1575bbd5da54daa29e197c2a09cfde9a0ed2f70d824b6ec62f77afd5f213bd4777bebc804baf73e53e8efe9ccc72b9dc99fecbfde61ed02830b
║  4c2d84195e7a7f2215bd0a7de0784d75317e9c522561f11dc5116d9c28ba4352ee26746fd1bde23d88bf0f4dab2611714b3d2f911c0bf538cee117b1b620dea3
║  47445c1ad5f4b5bcfadf9f206bbaa42dc4bfac1c0181d5295abdbce75ebd8852b72660fe6d2b9a6054acd2cb5ffe23c82592a6a2c77974a5b40ccde6c99d070a
║  8c5bf03936f94b0039a0f932de1b41253bc309e2c8d69625b5a9ae2de76e9c481ffbf86355ad467691811d07f3da1e9342b242d38e02d9888b18d49b0a00e43d
║  783435c71724d635563cffb668c99ce3d0b36bec00f2c0031a5a0ce32e4b71f81d760c20788741943f6155d6636ed8747d81a16e13765f98e834cea6776903e2
║  88acc32393b8fa4a93dc7857cac6bd9bf071a4e8f67bc561a9b9e07b08b00ca9bce60d9479cf8ef6504c7b34e4934cd314b8731970bd99506711cdce4d64f487
║  8cd8e08b6a44653a0428b69517167b2cd9dff05f513a135ff98780a77300c61946a497e919ce162249c70270d58f6b2d9b374eb976842589b33c2293fb5fe558
║  226e2d9903b83afad44207da795c6655a9a8e5fd8d76f6b582315161a30fb1472037019f81e13abb6571da1850f8d479b63a46d85849b70aa727e0a2914204ce
║  6b00b098f82241a18d5ae96bd855d59ae63d247be6dd278f9979dc41a6b656683ff66eb8e5141a2b7984f2c184ea6716e2e8690c56ce0e5ff2e62b1d30806187
║  c4c0ad79a49e6852bf4455c4c9836f9ddb5e6f88f3315cd2dbf0a13d0fb1ae417a9114818e346cfdcdbdbf54b14e4ad317aaa31248c93ed4acf52785899cf467
║  cd34cfde17e0018d81b137541a541e8d4b5dd89008ab05803fea780470c2647c8dc52acad1464470afd5986f5d2ea48b11f838782875e6a68ab9d62c06bada4d
║  4ac3069ea5be74cba56959bd614aa5db23c54865e1cc263cfd7db3267340c09c158f3eec8b887493440d49a56a12edbd3936b125c7a9c39e702f161ec6874b45
║  fc9ed8a7a4248f2a9271c6d39b2603698f1294eea559f87ddf2aa24fe35b7a10f511d854a3c2dd0a5c5237f955bf94333acad8678250c017c6f4c5dd044108e3
║  7c2243397d259631ae864ef7080754b057e83d5bdb355b362b95421a557b845e905f5d3949288038f83256384c11fd859df65bfbaf09623267c4d454a28774bc
║  757775f6f886a180e4e02bd6cc0e1eae282d1a05a82c256e5ce66856d465dfe5b6dd9dedc25c4514ddc2f659b8bbca3a76926976c23a04afe1f52fa9bd601d13
║  5baf864ce55bbe6a3a7552bd23d880ceeb6e4982dfb819a60bb1d6f72f90ede6dd1ccae5efb7553fdb96634f3f617938a857694e3f0581de74020bd938b32204
║  7fe14ed73a26cf750a431a8696ad9f64e572ea66a7c06535ca96ee02f127288acadd5cefe9b39aef15b71e2db57a9a72e1db9a3a315faa2c9524ca5c5790753a
║  6f8257db58a27dc56a80eb8a35ffb07f468cc8a6c88d55d927cec9e13a21a0db5bb0aad3bee424d6abd075aaba27961b3df2226eecfc39608fc1a6ba87b915da
║  48f8f53e7ed8e2a2f30526464a8cfd195b83e1f048bb4fda4099cc9fdfcfdd771fadd169a1fcf53d12d28ba509bfe7da2d8abe5970c039a6d8d53b2ca921d777
║  1c656a6eb392ddb4666aea60b6b8da13df0b924fa4c568556b8a73a72bf10e9cfb634701857d13066beb55cb3a3025e8d000cb25dcc5f5021d4e27ddf35ee73d
║  53e1faaf673cd314fe0a1bea4ec724ce504ad98c1bb082878a5cd14def591261de40a25cfc02af3b3521f75ad97fd331379d5284f9ef2923b3c66c1269af1472
║  236e7918cde0029e321199916bdfca84000b91f789c8c012205d791a4382c080e63d26e6514e3f594afa8d606d0ea561082193156c2244d2f6bc2978e28f21ee
║  d7c6ad2e2950a1cb3612c5ce5bbe086268727e066e655f6469d16a2b36f102911d7884e02c01f1da8e007aad6b025753bbcfe24875f9941673e7e2e0fd514c74
║  c937d84bc928c3791e633d979a5b9d1eae1bae3707f5601e7cd7ff917334b77ff81dc4d4a819319ca7a2e18d9a2f373ba19d124da1921680b82cdf451612d676
║  b476b09ac6070872415694b1298bf7d64f1d66be169c0a6d64cde60e5f6e4e7af256f19e97802d7f65c3123eb2c1e05f2eef3127b4593b1077b1edc0e80483c8
║  290fc8f64a5b5613dc14c2c2b0e2055ad10882f3a9628e31b6ad1e474c9b430d3eb0b58cdc829af6e787c5a2543d9fd42a0b19e9ad313069ab308ce83814f642
║  d3a5875f356574ae78507568cc8a2acd6a61b4209736d6c47bf7e0c1fab7513b23c7144d37fa3162bb56ac071a9c12c70bcd8af1c178636eda181231c059e2b1
║  d59df74eb3042b6a236d582c1ef7ab6e1fa1c59056a0f712aad71427cdcd6629169d8f85de82b5dd5474d17f659d6712a5cd93b0f3dc793aaa0479b2c0eea832
║  01637852f85de5d3a0babe34ac18e1b6a1deaa46eb7f7724d3d5fa3a8fce43ab637ff5a3721a47957d29704c429516e5cd6c6783fb17a060dcd203ddd0ed68c5
║  170d1d6dc733f982a5a243092d7008075eb8e78d99b66d5de3a65adae87c2a2a4950cb7c29961480429aca3e8052105f4b65f7da46898931c5dacafdf0d1d74f
║  1bf44492800c3f0c280503983706041e62ff4154f299752651945f2e2135b1a3e34d4d6da6410cf822c1809e0362d5059544193e80861578e5abf18d632338ae
║  7d0f39390f14e16210da6eb67fec9ef0fb8d7186edc64af0ed437f82c100a7881ba095cf3b0e8533d7a3cca4ff86979d638ad02eb796869bc4d8e76a88df2685
║  e78856ae32e19e4aeba64cd345602cb64e643fb28e53e2f08899894d94f9911d3eb1050b2529e6cee8b37de3428f3bd0d6fabbe83fd684c6a3541c60ac8e06c6
║  1957f016a7ccc72bc0e2836aa0fe8b1b0f7e173fdc04cd5de98283137f2d6747e267d2cd679080aa85630b8d4860d7468214b86b048229d09d5fb4bb7a000a85
║  2ce4dfa8ffb91c0e56599b1edef24a703f2a4f468ee237dc866f12003b88c8e40f29a226a208fe52c5914dc4b45bebef3856798213e5e52481aec56c6bfdc1bd
║  2826ce5eea8bdbd6f50ddea315575f67a7e9e40ef410f6ad9fc0228b11160d281e7167598e9b045608fe2b7e9264d67b9a5777cd5bd9f360883c26eb0ea28bba
║  1007079b0d13ba5269dadf964fabbea01026b9342e9c0d0f92b66e31bf7d7e9daf512bb65e96a07fb3bdf6da46bbfd3b8bc7febb654751aac957d83eda153c85
║  6789eb6ebbdae7c329506c2ab6cf9405bef6ba948baec7e36a43fc5c97127379c0dd35287b960882d0ea52415e597ed888fb14c277ecf835f1b02a493b7614b6
║  791c048307bf3e2982fbe57cd03c6650d535aef6463c5ec1e8a574bed810bb4977dbcf06aa610ed56297f12042c00c3e5b5a78df0a7b73f65b80a0bf191203d5
║  ccabce8082dffe43df75fdd10437201dcc468c475be7dbbebe724204bb45cdc63f8369ab96c3f7c7a33fa424dc88eb8ec6af085761c02351151bbac20e077230
║  8c5f0fa533ffb46bd4c0fd83d156f99a1561be7ee2c33f0de112ad0b01cece3cd921d47c6ed4d47c17e40607b21c388367a400f003b74809000e9add87b5f14f
║  df2eb0a4ba0ae594afef9b12a244cdf3ebdeb54695b956205ca185960d0e6e38a7c3fdc26de050b2792dc4f72a90633df4efd1e6ef042b1ca6c7b15c43feae2c
║  f58b97534c9d92e366cfbf5c20526b00216a9cc1a031144008210a59fb0965a61686d878e74292b48eb0fe1c94871e0fd0f3bac872ee37763feb365a8694e76e
║  1a28e68bbbef7ca592f135aa3e45dcc3e14ba60cf993a8203a71435f7133fd0ca4b4d49fc13f650175ffad29a8dbfb83bdc0d3a32352efe439f1d7c35239431d
║  a4829f028e5f2ebbeff63330219c440a3264f29bb6fe9eddb8bb0ad28bc868baa71f0e64ed1268019586387cb70d73db3737474285e44eed603463ad282d7e66
║  eb1930e5b51ca86d0485692af840497ba891dbbc59c3d60ded5d5dd4fe60804d5208a3de161bbe53299fa8baa962b50a351cbf8bcfe3ca828ab3dece5a606bbc
║  75f65ac2cb9987d97138df3b9a346db9a86b079ecabd9ffe66a0fef5ae6aef61e3ea23170e4615056df3d79b69cd7e967d74894ffa480b1e481dc93b1226884a
║  e171b310c18076de5bb61352b599e5be295b940caa6ac502a637fb32e8302c502fd8bcbf07b7adcc50be0da204bc158f193b08a263643fdc5d7a8763d96d0c19
║  e35aca8b0837529792fddb101ab0ca8615653f5011479ce6927a969e9e5228e986c079426005a639cbd54b02c9666b040c77294e539248cf29c44ea2008eb2e7
║  f832a73ef15e09b8f6f585805bb51bcaf0e9ce2e934c3f79808901f68b63c9904d5addbe7e14f01682ad253010f2c5e3ef9fb85cf6a2bc2f0aecd0e2559d10c9
║  8d49941a977b004ef42ff0603fce43b3033613f300a31d2be0dedb952b4451d4e8cf8a0d1190a958a2b43d7ea51767f71a27b1b3ee9b0e401988c2019c2ecbb8
║  0ada05b56dc42d3e7ea2ddaa55adbfb2614d99cd30dcfaf979cfae4be8468b94ff587ef144f27b885b309b42369e8e7ea03c251ed5ab9dc75dbcb2e83758f7e2
║  9ad2b7cd644633bc5de0fdfb1f1f921a32e7a5bf67380f51abe8b840b03f37a0327e196438646a7e9d44fc0b8a5181f69721eac451aa18ee897658b76d9c4e67
║  b1f3e269350389d7441533f314e8214632dfdd4e4019587af0e98c7b68ff046909c5230949966116f722bceb156bbd41eea668c82d9026aaaee50f016a59a167
║  4e977fef43d7fc4e1832a99c739fa810eed80969b0880aa7b4c0f26473910d78434969229fa498dc1340f002e836ad083a356c3c7d82cda853f275886168fd16
║  d35d92d2f7302fabaa189d519fb8f75b5d81c3e18b0e98da75d9331aa2f4bd5e3ad92aa03e17f5c214259a8fe45af7aff3925fd1042bd886a694ea2ca871b95c
║  75de0cd310659aa164b3ed3460bf06b46a1514208ff5163a5d66018d91de995bc106efcc23338baf3e19b0060ef8ccd1baeb632764eef372824f224fed27f8e9
║  8cf6319fb4af42910d310adeef7cd86b236a333bf71db7d0b6535cd426e0082fd2eb94a526e71ed342fe0d903a47caefe91b571aca30e5a4d30683d18a309309
║  b33f351d32a13b3dd59d9a19ce305341648ab5c8a999e10bbabc3104db5461c969dd8dbe16a8187d28a4c9e3e8b368b36ee6dacbf5986c5466c115853426367b
║  8511a0cd2e2d3d83b93d1818cc1b599a3ef7eda48985cc475ca4b81693bc4e849e2dd20ff750e8c5a80464ef906693d05f679b9b400d0c2e05def01198989525
║  f1a547f6a2a5a03d649adb8b59a81f806f451bcba3d37f4bcb7ed7e98ca61010fe7916de598d36d55189f9b874bfbeb774a3ab782caf36029b71f2586d876a3b
║  45445f5c3746839d0a911f75310a5d9e8ee4056fc8ba1e49df76895ef4ae5396c8764ede39603b2e8e8a4a05f8791f0045dbf6e2296bdd6bd794debe7c72ac44
║  b42bd5b6d8128f057d543730d142230c950357e81425a1fe620feeec5a8c05370d31e2b7ac10c7871b98374629a2e8083c4c7b997b27cc489a1c4e2c6b17e757
║  fbf91b735da5a46507d24f5656d4ca609c546d08be198159e5a2b54c35e8fb1d2e73d43ec722333f63b3072588e1b0309d09e28407b6840782a3261cef942b44
║  fceabdfb8b107fbbd3822348bb86bd4d0552ec7835b85cb95a86dd33925d08a833e480c799ae9f3b81c8e2c6d984e6c2bab0c5041a6a9f1c61c8c67660a1c17b
║  b24b0ac8d6a396e43f55f46b793625fb8ae9854d469d3550711fce1bdef80e2a78078031f3f680792ac1560710b8dc0ada24eb1b309c834b8e98c362fc921764
║  e1c9bf5688231fca9d9d93f674b014312bd1cac06bbff97401cffe6558c510d1cc0581eeb5d201c282bc34d5b9626d96b3f6144f6e59cd75a2f0b07daf514c98
║  ccb0a40977265013e169c01202fd38f6db77eaef745eae26757da6b882085729f9566327f1953e2d5c5148ad65041c16c8fbdfcb88a73f7161047fe9c2b0c6b0
║  e4c538db333b53d78ee4cd4d0e97faddf2e7622960df07fa6cbd534441d41419932a51af76be3f2803cbffa05c436747afb05b07c85e5adef31a9ddb1d6b00e9
║  041b6d727ac13233404d888aa7c0dcf2f4146c78c32b5f627cc7dfe1fc173276aacccef92d30323d99a0ccee828adde9fc29e100000000000000000000000000
║  00000000000000000000000611151d242c3133
╚═══ 1 ═══╝
*)
