(*
UAGL ─ MldsaPackHint_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* pack_h of ML-DSA-87 (k = 8, omega = 75) and ML-DSA-65 (k = 6, omega = 55)
   against HintBitPack of FIPS 204.

   hw            number of ones in rows 0..i-1 and coefficients 0..j-1 of row i
   pack_h_*      the output is the byte string of hintBitPack, for a hint vector
                 with at most omega ones; memory frame, array bounds
   *_ll          termination                                                  *)
require import AllCore IntDiv List StdOrder StdBigop.
(*---*) import IntOrder Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
(*---*) import MLDSA87.KArray MLDSA65.KArray.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaPoly_UAGL_Proof.
require import MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Number of ones                                                             *)

op cntp (p : poly) (j : int) : int = count (fun t => p.[t] <> Zq.zero) (iota_ 0 j).

lemma cntpS p j : 0 <= j => cntp p (j + 1) = cntp p j + b2i (p.[j] <> Zq.zero).
proof. by move=> hj; rewrite /cntp iotaSr // -cats1 count_cat. qed.

lemma cntp0 p : cntp p 0 = 0.
proof. by rewrite /cntp iota0. qed.

lemma cntp_bnd p j n : 0 <= j => 0 <= n => 0 <= cntp p j <= cntp p (j + n).
proof.
move=> hj; have h0: 0 <= cntp p j by rewrite /cntp count_ge0.
elim: n => [// | n hn ih]; have ->: j + (n + 1) = (j + n) + 1 by ring.
by rewrite cntpS /#.
qed.

op hw (f : int -> poly) (i j : int) : int = vweight i f + cntp (f i) j.

lemma vweightS n f : 0 <= n => vweight (n + 1) f = vweight n f + weight (f n).
proof. by move=> hn; rewrite /vweight BIA.big_int_recr. qed.

lemma vweight0 f : vweight 0 f = 0.
proof. by rewrite /vweight BIA.big_geq. qed.

lemma vweight_bnd n m f : 0 <= n => 0 <= m => 0 <= vweight n f <= vweight (n + m) f.
proof.
move=> hn; have hw: forall p, 0 <= weight p by move=> p; rewrite /weight count_ge0.
have h0: 0 <= vweight n f.
+ by elim: n hn => [|n hn ih]; [rewrite vweight0 | rewrite vweightS // /#].
elim: m => [// | m hm ih]; have ->: n + (m + 1) = (n + m) + 1 by ring.
by rewrite vweightS /#.
qed.

lemma hw0 f i : hw f i 0 = vweight i f.
proof. by rewrite /hw cntp0. qed.

lemma hwE f i : 0 <= i => hw f i 256 = vweight (i + 1) f.
proof. by move=> hi; rewrite vweightS. qed.

lemma hwS f i j : 0 <= j => hw f i (j + 1) = hw f i j + b2i ((f i).[j] <> Zq.zero).
proof. by move=> hj; rewrite /hw cntpS //; ring. qed.

lemma hw_bnd f i j k : 0 <= i < k => 0 <= j <= 256 => 0 <= hw f i j <= vweight k f.
proof.
move=> hi hj; have h1 := cntp_bnd (f i) j (256 - j) _ _; 1,2: smt().
have h2 := vweight_bnd i 0 f _ _; 1,2: smt().
have h3 := vweight_bnd (i + 1) (k - (i + 1)) f _ _; 1,2: smt().
move: h3; rewrite vweightS 1:/# => h3; have e: weight (f i) = cntp (f i) 256 by done.
by rewrite /hw; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Words and memory                                                           *)

lemma one_neq0 : Zq.one <> Zq.zero.
proof. by rewrite -incoeff1 -incoeff0 -eq_incoeff. qed.

lemma nez_sext (w : W32.t) : 0 <= W32.to_sint w <= 1 =>
  u_nez (u_ldrsw (u_sext32 w)) <=> W32.to_sint w = 1.
proof.
move=> hw; rewrite ldrsw_sext /u_sext32 /u_nez; case: (W32.to_sint w = 1) => h.
+ rewrite h; have // : W64.of_int 1 <> W64.zero by apply (contraNneq false) => // /(congr1 W64.to_uint).
by have -> : W32.to_sint w = 0 by smt().
qed.

(* a nonzero coefficient is one                                               *)
lemma hbit m a p j : reps (coefs_at m a) p 0 1 => 0 <= j < 256 =>
     u_nez (u_ldrsw (u_sext32 (cf m a j))) = (p.[j] = Zq.one)
  /\ (p.[j] <> Zq.zero) = (p.[j] = Zq.one).
proof.
move=> [<- hb] hj; have := hb j hj; rewrite lifts_wpolyE // -!cf_coefs // => h.
rewrite nez_sext //; have [-> | ->] : W32.to_sint (cf m a j) = 0 \/ W32.to_sint (cf m a j) = 1 by smt().
+ by rewrite incoeff0 /=; smt(one_neq0).
by rewrite incoeff1 /=; smt(one_neq0).
qed.

lemma bytes_put m r N n w : 0 <= n < N => bytes (storeW8 m (r + n) w) r N = put (bytes m r N) n w.
proof.
move=> hn; apply (eq_from_nth witness); first by rewrite size_put /bytes !size_mkseq.
move=> i; rewrite {1}/bytes size_mkseq => hi; rewrite nth_put; first by rewrite /bytes size_mkseq /#.
by rewrite /bytes !nth_mkseq 1,2:/# /= bat_store (eq_sym n).
qed.

lemma nth_bytes m r N j : 0 <= j < N => nth witness (bytes m r N) j = bat m r j.
proof. by move=> hj; rewrite /bytes nth_mkseq. qed.

lemma trunc8_u (w : W64.t) : u_trunc8 w = W8.of_int (to_uint w).
proof. by rewrite /u_trunc8. qed.

lemma cadd (c : int) (x : W64.t) : 0 <= c < 1000 => to_uint x < 1000 =>
  to_uint (u_add (W64.of_int c) x) = c + to_uint x.
proof. by move=> hc hx; rewrite /u_add W64.to_uintD_small to_uint_small //; smt(W64.to_uint_cmp). qed.

lemma cf_frameN m0 m p n a j : frameN m0 m p n => disjN p n a 1024 => 0 <= j < 256 => cf m a j = cf m0 a j.
proof. by move=> hf hd hj; rewrite !cf_coefs // (coefs_frameN _ _ _ _ _ hf hd). qed.

(* ------------------------------------------------------------------------- *)
(* pack_h, ML-DSA-87                                                         *)

op rw87 (H : MLDSA87.PolyKVec.polykvec) (t : int) : poly = H.[t].

equiv pack_h_87 (_r _h : W64.t) (_m : global_mem_t) (_H : MLDSA87.PolyKVec.polykvec) :
  UMldsa87.f_pack_h ~ MLDSA87.HintPackUnpack.hintBitPack :
    v_r{1} = _r /\ v_h{1} = _h /\ Glob.mem{1} = _m /\ h{2} = _H /\ UGhost.safe{1} /\
    okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75
    ==>
    bytes Glob.mem{1} (to_uint _r) 83 = res{2} /\
    frameN _m Glob.mem{1} (to_uint _r) 83 /\ UGhost.safe{1}.
proof.
proc.
seq 9 3 : (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75 /\
           to_uint v_i{1} = i{2} /\ i{2} = 0 /\ to_uint v_k{1} = index{2} /\ index{2} = 0 /\
           bytes Glob.mem{1} (to_uint _r) 83 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 83).
+ wp; while{1} (v_r{1} = _r /\ to_uint _r + 83 <= 18446744073709551616 /\ UGhost.safe{1} /\
              0 <= to_uint v_i{1} <= 83 /\ frameN _m Glob.mem{1} (to_uint _r) 83 /\
              (forall j, 0 <= j < to_uint v_i{1} => bat Glob.mem{1} (to_uint _r) j = W8.zero))
             (83 - to_uint v_i{1}).
  - move=> &2 z; auto => /> &1 hr hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    rewrite uaddc 1,2:/# (adr8 _ _ 83 (to_uint v_i{1}) hr) 1,2:/#; split; last by smt().
    split; first by smt().
    split; first by smt().
    split; first by apply frameN_store8 => // /#.
    by move=> j hj0 hj1; rewrite bat_store; case: (j = to_uint v_i{1}) => [_ | ne]; [rewrite trunc8_u | apply hz; smt()].
  auto => /> &1 hs hv hr hd hp hw; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 83 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by apply eq_in_mkseq => j hj /=; apply hz; smt().
while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} <= 8 /\ to_uint v_k{1} = index{2} /\
       index{2} = vweight i{2} (rw87 _H) /\
       bytes Glob.mem{1} (to_uint _r) 83 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 83);
  last by auto => /> &1 hs hv hr hd hp hw ei ek hf; rewrite ei ek vweight0 ltc 1,2:/# ei.
wp; while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} < 8 /\ to_uint v_k{1} = index{2} /\
       v_poly_ptr{1} = u_leas _h v_i{1} 10 /\ to_uint v_j{1} = j{2} /\ 0 <= j{2} <= 256 /\
       index{2} = hw (rw87 _H) i{2} j{2} /\
       bytes Glob.mem{1} (to_uint _r) 83 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 83).
+ auto => /> &1 hs hv hr hd hp hw hi0 hi1 hj0 hj1 ek hf _ hj.
  have hi: 0 <= to_uint v_i{1} < 8 by smt().
  have hjj: 0 <= to_uint v_j{1} < 256 by smt().
  have [e1 o1] := leas_poly _h v_i{1} 8 hv hi _ => //.
  have [h1 h2] := hbit _ _ _ (to_uint v_j{1}) (hp _ hi) hjj.
  have eJ: to_uint (u_add v_j{1} W64.one) = to_uint v_j{1} + 1 by rewrite uaddc /#.
  have hB1 := hw_bnd (rw87 _H) (to_uint v_i{1}) (to_uint v_j{1} + 1) 8 hi _; 1: smt().
  have hB0 := hw_bnd (rw87 _H) (to_uint v_i{1}) (to_uint v_j{1}) 8 hi _; 1: smt().
  have hS := hwS (rw87 _H) (to_uint v_i{1}) (to_uint v_j{1}) hj0.
  rewrite addr32 // e1 -/(cf Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1}) (to_uint v_j{1})).
  rewrite (cf_frameN _ _ _ _ _ _ hf) 1:/# // h1 eJ ltc 1,2:/# eJ.
  move: hS; rewrite /= h2; case: (_H.[to_uint v_i{1}].[to_uint v_j{1}] = Zq.one) => hc hS; last first.
  + by rewrite /b2i /= in hS; smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite (adr8 _ _ 83 (to_uint v_k{1}) hr) 1,2:/# eK bytes_put 1:/# trunc8_u /=.
  have hf2: frameN _m (storeW8 Glob.mem{1} (to_uint _r + to_uint v_k{1}) (W8.of_int (to_uint v_j{1}))) (to_uint _r) 83.
  + by apply frameN_store8 => // /#.
  by smt().
auto => /> &1 hs hv hr hd hp hw hi0 _ ek hf _ hi; have {hi} hi: to_uint v_i{1} < 8 by exact hi.
rewrite hw0 ek ltc //=; move=> m s j k _ hj hs' _ hj0 hj1 ek' hf'.
have ej: to_uint j = 256 by smt().
have e5: to_uint (u_add (W64.of_int 75) v_i{1}) = 75 + to_uint v_i{1} by apply cadd; smt().
have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
have hK: vweight (to_uint v_i{1} + 1) (rw87 _H) = to_uint k by rewrite ek' ej hwE.
rewrite (adr8 _ _ 83 (75 + to_uint v_i{1}) hr) 1,2:/# e5 eI ltc 1,2:/# eI hK bytes_put 1:/# trunc8_u /=.
have hf2: frameN _m (storeW8 m (to_uint _r + (75 + to_uint v_i{1})) (W8.of_int (to_uint k))) (to_uint _r) 83.
+ by apply frameN_store8 => // /#.
by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* pack_h, ML-DSA-65                                                         *)

op rw65 (H : MLDSA65.PolyKVec.polykvec) (t : int) : poly = H.[t].

equiv pack_h_65 (_r _h : W64.t) (_m : global_mem_t) (_H : MLDSA65.PolyKVec.polykvec) :
  UMldsa65.f_mldsa65_pack_h ~ MLDSA65.HintPackUnpack.hintBitPack :
    v_r{1} = _r /\ v_h{1} = _h /\ Glob.mem{1} = _m /\ h{2} = _H /\ UGhost.safe{1} /\
    okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55
    ==>
    bytes Glob.mem{1} (to_uint _r) 61 = res{2} /\
    frameN _m Glob.mem{1} (to_uint _r) 61 /\ UGhost.safe{1}.
proof.
proc.
seq 9 3 : (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55 /\
           to_uint v_i{1} = i{2} /\ i{2} = 0 /\ to_uint v_k{1} = index{2} /\ index{2} = 0 /\
           bytes Glob.mem{1} (to_uint _r) 61 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 61).
+ wp; while{1} (v_r{1} = _r /\ to_uint _r + 61 <= 18446744073709551616 /\ UGhost.safe{1} /\
              0 <= to_uint v_i{1} <= 61 /\ frameN _m Glob.mem{1} (to_uint _r) 61 /\
              (forall j, 0 <= j < to_uint v_i{1} => bat Glob.mem{1} (to_uint _r) j = W8.zero))
             (61 - to_uint v_i{1}).
  - move=> &2 z; auto => /> &1 hr hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    rewrite uaddc 1,2:/# (adr8 _ _ 61 (to_uint v_i{1}) hr) 1,2:/#; split; last by smt().
    split; first by smt().
    split; first by smt().
    split; first by apply frameN_store8 => // /#.
    by move=> j hj0 hj1; rewrite bat_store; case: (j = to_uint v_i{1}) => [_ | ne]; [rewrite trunc8_u | apply hz; smt()].
  auto => /> &1 hs hv hr hd hp hw; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 61 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by apply eq_in_mkseq => j hj /=; apply hz; smt().
while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} <= 6 /\ to_uint v_k{1} = index{2} /\
       index{2} = vweight i{2} (rw65 _H) /\
       bytes Glob.mem{1} (to_uint _r) 61 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 61);
  last by auto => /> &1 hs hv hr hd hp hw ei ek hf; rewrite ei ek vweight0 ltc 1,2:/# ei.
wp; while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} < 6 /\ to_uint v_k{1} = index{2} /\
       v_poly_ptr{1} = u_leas _h v_i{1} 10 /\ to_uint v_j{1} = j{2} /\ 0 <= j{2} <= 256 /\
       index{2} = hw (rw65 _H) i{2} j{2} /\
       bytes Glob.mem{1} (to_uint _r) 61 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 61).
+ auto => /> &1 hs hv hr hd hp hw hi0 hi1 hj0 hj1 ek hf _ hj.
  have hi: 0 <= to_uint v_i{1} < 6 by smt().
  have hjj: 0 <= to_uint v_j{1} < 256 by smt().
  have [e1 o1] := leas_poly _h v_i{1} 6 hv hi _ => //.
  have [h1 h2] := hbit _ _ _ (to_uint v_j{1}) (hp _ hi) hjj.
  have eJ: to_uint (u_add v_j{1} W64.one) = to_uint v_j{1} + 1 by rewrite uaddc /#.
  have hB1 := hw_bnd (rw65 _H) (to_uint v_i{1}) (to_uint v_j{1} + 1) 6 hi _; 1: smt().
  have hB0 := hw_bnd (rw65 _H) (to_uint v_i{1}) (to_uint v_j{1}) 6 hi _; 1: smt().
  have hS := hwS (rw65 _H) (to_uint v_i{1}) (to_uint v_j{1}) hj0.
  rewrite addr32 // e1 -/(cf Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1}) (to_uint v_j{1})).
  rewrite (cf_frameN _ _ _ _ _ _ hf) 1:/# // h1 eJ ltc 1,2:/# eJ.
  move: hS; rewrite /= h2; case: (_H.[to_uint v_i{1}].[to_uint v_j{1}] = Zq.one) => hc hS; last first.
  + by rewrite /b2i /= in hS; smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite (adr8 _ _ 61 (to_uint v_k{1}) hr) 1,2:/# eK bytes_put 1:/# trunc8_u /=.
  have hf2: frameN _m (storeW8 Glob.mem{1} (to_uint _r + to_uint v_k{1}) (W8.of_int (to_uint v_j{1}))) (to_uint _r) 61.
  + by apply frameN_store8 => // /#.
  by smt().
auto => /> &1 hs hv hr hd hp hw hi0 _ ek hf _ hi; have {hi} hi: to_uint v_i{1} < 6 by exact hi.
rewrite hw0 ek ltc //=; move=> m s j k _ hj hs' _ hj0 hj1 ek' hf'.
have ej: to_uint j = 256 by smt().
have e5: to_uint (u_add (W64.of_int 55) v_i{1}) = 55 + to_uint v_i{1} by apply cadd; smt().
have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
have hK: vweight (to_uint v_i{1} + 1) (rw65 _H) = to_uint k by rewrite ek' ej hwE.
rewrite (adr8 _ _ 61 (55 + to_uint v_i{1}) hr) 1,2:/# e5 eI ltc 1,2:/# eI hK bytes_put 1:/# trunc8_u /=.
have hf2: frameN _m (storeW8 m (to_uint _r + (55 + to_uint v_i{1})) (W8.of_int (to_uint k))) (to_uint _r) 61.
+ by apply frameN_store8 => // /#.
by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Termination                                                                *)

lemma pack_h_87_ll : islossless UMldsa87.f_pack_h.
proof.
proc; while true (8 - to_sint v_i).
+ move=> z; wp; while true (256 - to_sint v_j).
  + by move=> z2; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  auto => /> &hr h; have [-> ?] := lt_step _ _ _ h => // j.
  by split; [rewrite /u_lt (sint_small 256) // /# | smt()].
wp; while true (83 - to_sint v_i).
+ by move=> z; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
by auto => /> i; split => [| _ j]; rewrite /u_lt sint_small // /#.
qed.

lemma hintBitPack_87_ll : islossless MLDSA87.HintPackUnpack.hintBitPack.
proof.
proc; while true (MLDSA87.kvec - i).
+ move=> z; wp; while true (256 - j); first by move=> z2; auto => /> /#.
  by auto => /> /#.
by auto => /> /#.
qed.

lemma pack_h_65_ll : islossless UMldsa65.f_mldsa65_pack_h.
proof.
proc; while true (6 - to_sint v_i).
+ move=> z; wp; while true (256 - to_sint v_j).
  + by move=> z2; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  auto => /> &hr h; have [-> ?] := lt_step _ _ _ h => // j.
  by split; [rewrite /u_lt (sint_small 256) // /# | smt()].
wp; while true (61 - to_sint v_i).
+ by move=> z; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
by auto => /> i; split => [| _ j]; rewrite /u_lt sint_small // /#.
qed.

lemma hintBitPack_65_ll : islossless MLDSA65.HintPackUnpack.hintBitPack.
proof.
proc; while true (MLDSA65.kvec - i).
+ move=> z; wp; while true (256 - j); first by move=> z2; auto => /> /#.
  by auto => /> /#.
by auto => /> /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPackHint_UAGL_Proof.ec ◇
║  kapsam ─ 17937 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  104f8f519d1febfbdb125298a244afea8b2002342adf91e0b3dd9e9fe2944480656f476affbad2e89a3162e858196afdfaaa01fdb73d89c3b92c2a81e77ee407
║
║  4a674cc14335b78868b57a075c2c5d4a6209ba073f6065be1d7e6489e12b53bc765d859cc1fea9be40cf99a16fff195e2397650de3658a6e60c08c920c81e8b7
║  5063bc7c5f7d1cf2b79153d68fb8b47b334f62d897c06f29a8bbc20016ad17242a79c14f7cf8dc520f0896b7edaa0e54284c0e36e3dac47f9d7b72fa016e3eca
║  54e5496b525185526f176677ff9ab09301a46592f88340cfadaa400aed09f0a534fbf63db68127bde7209aeede1d336c54e494e3a0a148e0ef6469464ee2ea5d
║  e79c096c3c4d0502436daeba835a6bd3d4a6ce9e28a1a76fce9bc43ec223f11ed8c4f26c8682cb175034bf8c8b518e6074aa5301562097f2610b4065ba4b9910
║  9b22ebc2a58359e04b893292f2dd3af833ca5269e5c406708596d4092e3bd129d7cb882a460d44a4a4936eef4d8ab3b06105ac2617e00ffe7551154bd9367cd6
║  609c5dab2aa8a7cd69bc8ead3d20e68809c543e9e5b23eae6ddc34f27fbaa033f1c87938b5c7867469d342a38961c102e5e336e6c6bc32ef813f6964b4218d4c
║  09fdd50aacf7110b3223b52f54bfb25c550ed73f04e0e02ddb7c23494e17618ecad1e3c693e00a93311665e6f11964025bfebb8dd06288f0be6dba479c4b5a6c
║  33daca3d4c3521ee8cc0278fb59679766bff365bc6a4b7a8dda015a1ce0137c29c2f5762fe086554edafa1a1da59f04ff77c546a0b376e7449db45df354fc35b
║  dc29132b46fb25a13064ee8efdaf112283f8fa8370051a13527d1409591dd713fdae7f3133706ea0e4cf71e52e1a412f62a39d51c148510ebe0585f7dbaee73b
║  765b918090b181208d7ef1df03e6c4568b44b1d250e7592ee60a555cb4ce779288a28a2a9c2e157f1a8d3f8364b82dc1915b1f30208f327d099c2f8d60b84bb1
║  530bca3073497e72dafb6c0302415489bfa8616b8651bc993dbd9da3ecce4d924f644605093688e5fab3429ccec471a69b6e0a2dc90c6889859e19474f4f23d4
║  b46b8c219470e7578a8deb52d865d4e082e739f5e5ae6d1ad4d09f04ca9d017711bb5b3ef81034ef6e7d5db907a18af691f5d9ae7ca27235a62d811e7db60637
║  5029dda85592950fea39cbc0e14470761e1b25404f03111f21c7d9ab543fe32957d4e2fa25d90cc43f144b70ba166046abfd9ecbf936c2abbc31e901b1fff300
║  2238580c5f2035917ebcbeed25aaf257f01b1756ab7149a17811685675b83eb6409ee6bf848a9ad76d8f7f99fec47203d99a9e2cff87e847c0155cfcd3c8d078
║  3c239f467894b3d9faf114eb09e4ebf1a3b6f52ce628e0ea518b96e25a545dab5ec983f07d46110c98290f25ffe8672cc869a427ca180ee72db8e8e9d511e747
║  f1f57e1f9adcd76b4659b562246ae64d96b6218f505583fd9464c69e213365023e11d76482fc61a8d0d24d1f95e93583a203ed8ecbc99d5300ca83a66415a8f4
║  4519dbbef35b6abbfa00a75e9a590d859df49750450cf726d8f146d02161b2523d35439ab1935eec2089874053f137612859ec494422da51c7b7b1a83b8e6aa4
║  f15b4de54d943e518fa493d25c923d6e06bf7814789d251ff164712f3e4b9a0f5d1408f8d86aa6cd85b3427cbc4a396f796f397c5e6f7398b856dad9804a636f
║  74bec125a2a84c272a21ff60ffda3d2292cdb6f5d131dbafc6e9295b0e9a35ca6ece52e2a66eb66ff69b5c5f00240ae8c6b428691ea7ca1db8ad995f1975e0c9
║  90a874d6e0bd6173be8319064c10d3a113d41d6b80d98dd6f8a519f48e825a62c3460fc424e36ec2fb0098703b49cae73c392736a9c9aea735f9ae776cc584d7
║  528390958870b6ac23792d4ae3cb1136aa2156e63d3e6f6d7d8bd14bf0f5056902382ddef7a3888b383b5f26547c982effe5fd1e7b6a410e180315f814e02b91
║  cd5dda60a7a64e37bd9c48392115cd785cc760aa21ad59be0723a65eb345f0d1ada6fde0b90d15e0f308553698b01559a3edd35f14381a01e230587c262556e0
║  13603ba0ca14b8abab08e6b5bab5bcae1cdadc1f8aed3e38b722559b3ca7abe8b49e167f3eb2c6e8ffb50ecab446ab7d6fff379288700192c303617068fd0bb0
║  81f3732ad6e62b33ad9f3f59e5bf818fbeba412578db0ffb9220d7c3867ca24bd3f575f1e6eff34c52ba8c09399c48a27d6c432ac570412150d10bce76bfb2ea
║  6f261797edb30df6260c82cb7820538e1bf19b8567ee3b06a63ed5851f7c66b86f9f82621b3a207c64aa11fcc13df57d13353c794836dd99e229ec8ee779a01e
║  09463eeb17ea1c0515c81fa7427658dfbfbfe1203228aa0b984a24df3f0e3cb787ac1d270274a0b0e2f20da212749e88414b54b7c37386527b8ae639f50afcc2
║  3d615e5c331bfd495bf65414656eaaa2b293a64218c22867e8719b726fa052f13681c3874b3f63c0de2625121c6d3bc7a970d15939f35d3ba2d914bc1266b856
║  6f9b6cec832474176c65964d874b85b22c4ca82dbcbef3b9f5433beff284ce5c6363a6cfebed57a4674b6874deb2a1f76711ae2d817df16d3e9925af2e87a454
║  88c1d4b916f3fa4ec4aa2802937a05b320255c823161b6445e7fbdb3dfa2caebfa241d0bee2fe54e9401cbfbac67c5df42893b73227be4f24196fbfdfdc3b1df
║  29f454e51cf939d01dcdecede2a55decabdeed407b0a074f02ade377a32147e81bb4a6d4ca62d23ddccdf8b5ca6719cc7ccbebb2a097064777392a72c6be52c3
║  a12f01ed9b09ae2bc2dcffd9cfd50ddaf69d65220b067f27da13cf8d5750b9b18e6ade3ba4a9492d70b40919932f9ac4bbe6f9937f5df25d246e2966cfecc2cd
║  f6820e37ad7f0fbbb7359e07280d61afd299566394ba7d067f8a234707cc15cf1ef003f68fe580bbffce754ab82cfa18a55084a963d0855a6b8e7798321587ac
║  f83fd47deae1850ca120ad1712dd00fe0b25b02a1a54df82e339ab6f366cfb5411ae4ff45798845d5b7def941e1d920c4036cf203249d9f62b153343f86b0c42
║  773c75581e1c0d144292d88b5e142947374cbdde99fbd38c9e7a881e30ff83c9d85bca16a384b98b3dfbd7c14b2204e11e961518a269e74c6178f165e2bac947
║  346d2e56d0a93f91f47e9696c06354d7423df4c6a27bd6da04792eb5ef3ae2223b63ad7e021026ae6d112fb9dc9c8e625190951c1053010bc045ec6939c6e4db
║  779819ee6168e64d031690a2f4c55ee054e00abc27c63f94ea8c9ee6b8a5678d07aad912f1a516f366f44a42e2972f104cb1e04ac4e98b105827cb41cce1df20
║  a6fc93934dc99e3b097f398624a01264ae6803662264edef66932f5f731ce634dac6e6b88c8a98a532edcd1600d6c44571e7b24228e11ac5ff2e8371915fff11
║  3b81676b9c6ac88294325c63e3611d8bacd17844c585312b88a99172f2ab2618d446b8c9df00f3c4ebefa14d235b5695f9406bf5e745cb6d44901edb96cd2be1
║  af2baaaf825faba8afc1babd72eac08639763950cf6636011d014c0cf38bd78631693dbc8ed5b77689d0ce3faf9132bd9b7907926b5213621c723e3301199cd0
║  b816ee50330545692fccf50721a6b55b82ed68166cef704cb839667331f262cc52d059201407e7dd3ff4bd8932e34ba77705e656402f408d0191d979e4043fc2
║  f362d7d43c7d4a50eb2651bae7ca0eb884b2d7f46ee8e2ff583dc72b66f29e52911af933bc9f24003e7f29bef9eaa30ee5ba4f9515f07c3b25211e687417cd1e
║  670e822e4a5e9402b59d31edd15c65628bf1fc7018389fb8ae2d99f86c776f06ba6b44429b183f9085b32d39ece442e9fe50c8621091b1ded1b422033f713831
║  a8e432834358ea464c067e59eacf0d53fa23cacb73ac731278e2a2300448faffca1326f7ec0bd940bb0dc37aa4f18716bf66417c252c3245cd2b397fc2bffc75
║  20e64cd2644c9d06b410fe8f8da10a52da2c5376501d8fc4c178ac5b8c96166b175099def8914df6324dad02924f906d3d2308ff2333e082be1dfa08feb10edf
║  3227fcc1417eedc65b2de185129615c6552e36fac95826334af97da0fb4064b87358e717d7f9c8a97352615cbf09baed5e18dcccef2753b45c2329476f1ac22c
║  d67cb9b09fae94c907521408db09f2652856c064ed619a2757b76938f313fe548034c710a341e9d2a31c7305793f8ce72d7b52e515700c512853b23dedfa67f4
║  eb35e8085615193a43d57476e66b049ac18e8d1847bfcd0686e3a497bb29ed09d0e08ba1d72e39a2a6262ce1dcf5718a2c82940197e9ebd5bb4372cbd491a006
║  6f563afcf68ee79bde1d561f1669612a7badc28167d45d8632eb26d70756d1f52aa979e28de3ced16a1981450e88f7940331554827cf6247a245ecf24441c5bd
║  dd7696f0b280690c6701d59c9426714637aabee89e5a01b6f5cc44b2a994c1bb97de787c56758fb8b0365b83658077ebd5a7053e4e2bdb71b52e6d8d40085b4c
║  d4d86d7fe1ab2c7bc5716e6099d5e74c8bca7c9a9971d4fb4dfddaf46fab6d08c13ea58a47f8d529a34aee24950be740a9a6b76b7e228ec9f0a253878003a8a0
║  0f362f3fe27f145b012594c6ecdebbf2b2ad764ff07fd37fd37088b58044a6b53d005bef3050410c6aedb3faad44fa4256ecfd7687045f95d5f631a2f058db47
║  2890f29078c2779de6a63feb7eb6b47789daa40b77794a84db51c120b9681dd9c82fe98705e2272c0ab5f53befe22862d6ea1d0b01998c2bc94b982a1aa6b5d4
║  fb9f625628cfd6af9002ba4dff0c732537737ea1eec0655131c491dd0cfcdd52780a365794c8151051434a3ec769e2063691d5098b5698ec6e936d0c5696ee06
║  85bb6524ee177facc03f857a0c592ba444806a72e350562eda61baf6a349522706a209a8376403f5e7afa2943695f4aee917563efef99b82e99ffddb4ad54908
║  53987fa7a589926f65faf498a409dc8ca5ab1f270503627d4de62f60572867613087cf5c65cb2d44d6df98ea5cf945a43623f4e0d74152af31e773fa4350f8e9
║  bf072002e567e17fa0033546b43e2bddc7ac9d96cac093272fb8606a0bf96a4519ecfa7b1bd98c0effb1ac23c6a92903933afc6f755dd3139ed6499923e1014f
║  259504d6a489bba8eaa2531b0dc69fbaa206eab469852b6abad0b40ff4e18368577945f5f526cbf3f8ac19ac5d324823e66a6f4bbe2b088c6a2002e5733daeb9
║  04eeb9d8439e008c8bf27a14fe3764989f5d3dddc2396ee29b1c7d345dedec9bc4b32d997f7e12f1da63f05f54eec2a37366b0b144969c40f59aa473fd964759
║  5b220b367eae5f3058a942dbd49cfd0edc4fac8dc952f3c7f87b35940aef53c09a2e7e750579a7a68ff096f9da2a1304d4e1b0cd4dfc6eeca3df301902d5d87c
║  928e7eb187d231d9efa5ca603df4e8b3832f64092f915918a432be6152fd9415138300323eb77c3172d53c94fcbb085233b45e8becd76f9120035869e45dd163
║  d832bd6b021d75bbc03a228d609444d505b91971ca721eaaa500c71b194939a99c6b39fd663d3fe24709db1262ad60cb8f790d9554b8ac28e9c5c7e274e8565c
║  fee05d0f92fddf97988b744ac3408819c71bce051aa49e06373cc0c91f3024c1f1d41aedae2555ca6773633646eff454a2107a281ce0bbe23030eed6b4da0e84
║  1ff7cd93d4f482601a1a27e4ac79af806cc35e160105192d14b02a4b670f838eaefb5145c056d06718107d169626777911ac7bdf850631cfe61c55c594de2351
║  76a42d05522eadd0a895fbb9bd6e9706185d5ce59de713f0c64c2dbabca8deb52f44ece08686d63cbe18d80cc81b7716e182ffd05878fdd5f15c90fb9f17befe
║  fb4930bb0b11c7a723c44e9e862c584e221b85efceb7e8a7aa55106e287993f8bddf161ff937156aa17d7f01159979327344cd85f5cb6acd5e3b44fd84f8a2b0
║  c771598188ba0b2d8c932d1f209a57a6275179da1fed0236b058488ad41892d0217defb13a8c186d6dc794a889797863b3d867dd7944d5dc7c96eadb6dde7834
║  3854665e092a6c15b34d5e3fbe8bc34c22ddee73dd3180ed367bbd7b4bdfe547af49ba1fc718bf19beffa50c806269afd125d9cde20bf51359ad38b172f02234
║  bf000d75431f3760d1e522e86bd78be370b10a025b726a8a5ee259ef918f7a8584a7a64b2b1ddc9bbf98f754fe863b193b69b2674a92769e356fee592561a50c
║  c447be104be5dca7cf08b2e9c935ade007999110e1e2bf84424e6cc253f87d0ccf94d08722567f06fe885dbc1a76bff0eb0be2ea3fe98af8ae92701ac463d4e2
║  5b8ea7317a2485ebe06271e5e7a6977c48fbeb4dd276956fe16fdce53759bf7307fa3f898eb8547b57739d26ab4216d8b3e8ab7028729ee9648931aad0078c24
║  dcd96cab5e925bebd23a4504762e0b56d5d66a813a5bce67cc6e15c992aa72701c37266a37a1fab5347b6956854acfc3f833826dc0b42202a29d0f28ccbf9cd3
║  012443454da4d6dee90122587195babec9e6ee3e539eecf03b4e629a1e204880a5525582e1e9f50e4e598fc2c900000000000000000000000000000000000000
║  0000000000000000000000010913181c21272d
╚═══ 1 ═══╝
*)
