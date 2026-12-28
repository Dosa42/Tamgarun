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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  dcb92f13f7b3a7da1dc8f430f0754a6750d1ce323d0eaecc128c6ae0416f39878e862eed714b3312a9748701c9c4a8e0d9fb0f9d87dfb2cfd273c95795868f08
║
║  964b4a91ae4cf9fd1b573699dd43fd33cdd829d3d3eeb2cc984d1943127e6b80abfdea5018b51758cf8e90b8c88e5b700461b9cc6c08e9f95492edea1158e04f
║  b1eb6681ca2fd07c4b80a52ce09c3d5ab8f7fcb0aa8ff91758f2e4bcd2e27946927a57be26b2e5f9dec58340ccdbadc5e3cf605ccc694717364e34c9443449c5
║  ad3537b821f9aa794dcf6f7e333d821e40bd699921c00c64a4a456803d3399ddad5ab0cbedf23d8186adb92d04e988d8edd5b9f79a72d18897a8eaee5b6ad914
║  fc24435e622f88b8ee5a9680bad8b19bfb5e85c69b56dbb0d0401a14f99ff0a47cfe487c7364a0536f809a37a710d78156cbf73fd84f66bf2f8aa7f860e75eab
║  a047e6eb4daa444c7421007e74c314489e042cbda4a97201498ba213e57c62d85f5f05d552a3a91b46cf894c12e91840e88f4d8cd8bfe52523b33f7fa28782bd
║  55accaa0561ef5f901c64e8f285ae5bfe0c1f76e412459af6cddd96309af450151047e3c2fbfc49a50e675394c2f77a924abd38544e0af20477e055561bba2d3
║  627ab692cbea0526cfb3001178d83b9c5ea338e31f1652d29fa72e592bbbf9f9f4c51391db24eb4850922858713f3e5b4f01779adf9fd6ed1cdf20c22755e982
║  866bcbcbf650e4a9d5736f8873c3690b2cd58834778716e85ce642005e73f839e46729e44f4a95fde9f94292a4b5fc19b54125b82ba84f2673a5173ad8ebffee
║  e962ec19eaaa82e0142c7fafe9911f470f482582d74198001bcd7762cb24ca9060d0970c5f05d520c89e4cc4281fba5925035baea1c557f650eb6682c7e5738e
║  835081ec49a62613b18e6a758447efc226a1ed55af9d4fe1ef4084403ebcab30d11bc71b9b6912323265733f49d2c7171fead2e659a8d04b479a531d64c82280
║  376bd9da2cc12a9044f3706ae361ef246eb862c18d761a31d4b2449f1d590d6759ea73dabe8cf3dfd143377479e596d300b996206d7c4ee52ebececf1700a9b9
║  b700a5e51a4e889451818802484f2ec14dbd7c3e8d2759266c7364a80b06291dfdf40bbc68d900d90f388eba8685376e7ec42618d89325d1ad663e9281539fa9
║  8a0e70c832ad04b6784771fa18d453276db780c8fe52a7a1c23bae0fcfa264d886ef7f141c6e41abf511825a690504db1d1c87646acff4f91c6239d7af79d136
║  b43954052f50acf7a1d3fc6b4884abd889f9d02d8ae9600e2f9681ca42943dba7f3b756aceea73892ea39d85ec3ab8bdf89d673ff68220ffe1cecbfae210b010
║  64c6eb6918d49833b57f164a4130e9cc59828cac5e7ec95e58eea2a28f2ec94b605ba733ed98fc9b65e1548c9a16755439bfacd9d4e6c1318ccd490fad13b36d
║  5034a7caf6acd02d94c3a2b171c07dc71a77941505304bb32a037f771b4a054af12da3263241a5c5da0d12dc766e40a0cf18f02f39d65d41cc510bd9ef8f905d
║  b210f3e638eb239ffa0a24591e19469acfedc763dd3d439cb3a10b8a48a87a719189f74f693afe0c81791932bfd4ef565aa39bf769309c90233bf60d84d07115
║  403024287645b92c3527aa1c5267c6fe34c197c810618d0c4d7133178368dce5e68407dff489d34fa0e9619dc31658add40c13d6dc16b30f3c6462268d7977dd
║  01f5eddb377e0e2995467d369b0cf81e72396b00f61d059fee5e3cfe3fe93ca87ee907f255f20eea65edbc701245cbef04ad091df27ba6ecbf5904d100a1480f
║  a3042131ef8b3ed487adb699021c0eae8c400aff13a2ed04cd9a27c1abf6b626254048ba153d52824ad1486e16c9123f15dd0f64fa163bdccfeb60bf0f3aeef8
║  63a1e10ebe8c5a35198fbcc2dc0674f7d625113b055113a329fdf6f206fbe8667faf1e32a4b5c6471bcfe0973a2040d16feb8e256be87ee3a65505ada3cfa6cb
║  0b34566835ee0c60934242542fdcbd3df7483edbde119a250c0718a65b78a18f19f5f61b9ed8691025b896d69df3de5dd3405e40512d8f1db3e77a2a3be58411
║  377b43edcd5a8a61bc4314aae2997009f31bed698f60987513b4608ad3e9890230ba9437f117177b2118ccfb0b042ce3038cdd405c38c25c8989bd4322e8ebc4
║  27eed9caba5daba62e891e2287b486f719f32e64192a09c222d61eadd948689e38bda6a88902be83dd5895f8973775adcf093302089628c42f9d91eba30fd32c
║  7b281d9e21fe1d38c754f0991e9704847135b3bc043ab895b92f0db26cf4bbf3e40d0b6f3d5d2b0dda263dd90182b875c661993a8a920ba0abc89bc2bcd4fcd3
║  1e096d2f7df624e986c2beb15add135fdaf66dc6fdeadd01d12251b971ec3fb4872dc3b682a480ba8e5b42c860bc9e4eddd484a7e51a403c10e3c7a629556628
║  ffba0714338ccc7b8b581feecdcaf14690792f9f5ce316eae9b6b8f44856bac92b377c60fe7dbc2c031a158ec3444b6ab65c40379f1805e67fe4f7074f165d1f
║  495817c529b3f91e8493dd6be6fd9b939e71511b7f56028ccfa45911e316c7350106788c3c1f0de5f50dbc5d452170abc537f9e86d9d9c8e287252ea15871344
║  7e6c96bce2fb3f916d2e9490a5de883271a607e0f0aa943f58758d075d50f99df26f0659c343d7943eea993112c4e6fed5915a35ab8cf777ec31e9328012a107
║  7c45882bd9a3d73cb8a548ebcac2eb26347917c4b74d8b5a8272b3f64713cfc2c0e68bc33044a0540e54c634c4f164be41ca5b2c006a181c3718b052d424e24f
║  2d37950f4ceea479cf8acf5fff48da9b4153b77ab35d446bc4597ae5f5a140da395f42af2a86b1a6fbe70d76f66a222d1de5af5eb2957e42b39faba529fd2595
║  cabd4d9732857fe5427de4c57fb4e3a8e0a3810696063f84da38c666e9a51416e000d3c1de488e58802e3e5f43efee186933ecfad3a9c7ef8a86518e728c469f
║  03b48b53c3ec916e37d8ed31921db40c0b19b43eb865eb805056e65f0110a0800a3ea2c63b2cbb5cad4251fec78857a8f23dac96749ed91a2a371fa47542b7d0
║  30ab3612dba0a25303e5a9f7d73f24a3cdc54a846a51ece82c26bba70eb33e6dff9d7761b272b72a6ed8c03488a44bd1ef15035f3735ae9e9d2eb64d3d37a58b
║  aa5f7b3ec0c594380a8dacd6b5ae557958639ddf76dcdd74fb5ca5d642228130f869484c2ffdbee4d25b62bef5f46877d752c0d03d04bb8a043e215916f3318e
║  3d4287e09b7cc4b417a7b295ef1b0d4f93a44222c045fa47d01f42d95e71b29613788e8a45af3d6380ffbc28cdbafe301de030c1414a25e0ab81c8b01df7dc4c
║  a36f663c8991db26e2a47c29f6b0cfe2bb0a11c64acfe0d4a0eb1a3a2e697a9f291b15fb4cb20e436da51f1691ec93b38a855c7f53f6b1483e6ef77410401189
║  c42f2247298dec13772056e227558f0a9de1a17aab78be78a28001fa012e1a347e0650be3b7361a3b49323223a7b2666ff6fc3616755f0828d71622d26db3e34
║  68637fead7d4dcf8270c78f52d09a89264e7323ef875cde762c537435b15be3f0915f1991633a259ae5fc56bbd6278fae51e76283d051cc0bc07549960679c36
║  2535d1112851d82436a51b726514e12e8f66f08f5da415ba58a33483a6495ccb68beba1fbfb9781341b84f38ba00bea6cb51d0ff7271610e00f1be29c91674cb
║  e0a0b1dc6b1329e6ca4a84f8b3e0d28afb54c7c2808d3d1936ce7f5b6b86f66d98a57574131b611fb7b15a5a656087b8bb37aad7e8ef5ffc90311102e6facaeb
║  774564333b9cc44a927b795f44b9f4de2eadd13b985b6d303d16808bb008bac438446ea7b03cf4484c9a845f35661a0ac457cb934b3c0d48ab044571bdfbf535
║  b0482271de600201a201d3c1ff5aa33c35cadc54b450b24f1d27c4dc98403cce96297d7b2d528237e2d606e9ea72008de361d9040072e3ce6afe42f2e0e175b8
║  eff0094608088424027b59a23bba86363faef1a262868b4ab6e57eef9f565141dd48d4022107fb7ca3df0ce4b3af8c3ac0f1ed6e5c4cbd635d534d968f714d00
║  56d7d6f0ac93be52df8fe588b8056ed7454864187c9841718459efaa22879f70a2627f0b6eca65650a3b24ffc873c211d92bce40f36b4e9b0224b0420af3801d
║  a3c58192e5afe0d9ca2c4aa5f51798a5c1076b2dea99e88939b3af3cf68ff444318e13e1bb30cac73e1ec97fc8657d2553494a4ce4e0affcb18d6d15f65e42a7
║  ec6889588e99b89ec69e2346cd09a963d2795c0ca18e3a3c0cb7abb8c0ff0b22ee097bbfa6e41007dcea69394c6871848781d41603caeddef62b0f721f028476
║  458c92f5b57f8b92fec20994fe9e4740d8f3aaa990fa9646a87ea36dfc0b15fbbf00a826e43464d238562216e6c8db92dd2baf06f2c2898e09c3a07688a110f7
║  9cb456e1ece2dc06004558c060d370839dc2ad174c7a69258f6f7fcdc962fb1f5d97066f4f6064b860f9a2717b2cc0a18f6e155967f452f49d262a2566a595f2
║  aee2991a38e73f860bde4f1a95ca3e109cf387fd93fb0b44da01ddbe49d1ef3cb04a827a8c04a7cb858aec9a52f0beb1000bf976c6e46f06823912a674ac006b
║  0dadd16af3552c67d0ffb8e37a0b14dbcb38bfd35b264d750538b49f5ee005b1d148f84dbe5993b10560547e9e7c239eeb1b7ea624847c2882cfc71bad5ed07b
║  e53cc38769c4c0cfbb8ec1fdb025dd01e0e9fb28c0ef10c05c267b5d3b8a18ffe377c572421721628e15709101336547b8297c9dd92c1251f5572fb5386e66bb
║  996e70cfaa622cfd6637b52597ad8317b40837b573f7f5483228c86f5b39d8e91726d30cf97bcb86e5667f9d8ea1b9d0b82ec949e0c848b2c3829dae974dc8ce
║  08a11873702cf003eb861c68525617a69e25e858904fec0e1938cc4eefb4f0b22c6dfc2a316add191ad4656f60253ac103a5a9060ccf66b4d93ab7a166c28b65
║  db5214d18baf0018131a1726c84ba5d9eb6209fa263aa8ef5f597bc0747303ac7744e5df68a3348390a67acaf57062af088208ab99a15efc8e252b9ea7a20e7e
║  9ce2dfa47b59ae0f85e7fb87e7a31ee88f32b997e5b0ad57e598aa8e0b436bded25266843f694ba09b3b4630640ed7f0da2a0686e504e6ea04187888e11f1a58
║  9aa193bf0805f316b2c32f00e694922881264e272b1f638ef72ebfb1d5fa857852f95f4831df5a8c239487fe7a3a194b52fbb78248b6f755f0e65f7c4393fca3
║  892106dfcedffcc7ce14a518a439ed96fd0ea86117f882912a3f0aead82614aa17d75d9a0dac8f24c48c09619b042920a11a4cdb0c065cda4170031d2cf2b6fc
║  5c9ec61ca1da2a83fee8c37b589c4b48c8b1e70d6ec8de0f19bbebd5ffc4fc84dbb5f3e80ecee6ce287ed12f5f8b2e08ff66e2d9a806baf8fc5e1b8513a98a46
║  49274f75e9a3614697ab14a898d2ab7d08d76d375e10a64d8a60313f083abdff78c3b56d2347775ea675ec0b1a7f05f1dd0ba0c69b090bd757a0724951a9b8ff
║  359188ed2059310d867aacf6ef6551d063574cd4e8fd0d9e0ca01140ada59cc4c0934f7395f6a64f5e99876775a91024d55b4dd821a8a95b03f2db1d02cc6336
║  b6d597abf21d2c332b0411616eb6fc8773acb621ea69a778a70caf7375e9fda729b4f891ba19f029f39e64cd5f852d5bfb5fe291662f9c97b07bd0f79d9d5a80
║  a2a95df629784617504fe057941ba4db3d76b151849f41a9943e871f4e7160116134b63c6ed634e8ac9c88bd83ce6f23f23b84a8d7c35063a61ae11bdd9c10a1
║  5d5fc7c473a6b33fd6226457aa020be4171593a5ee78c4309ef0c6607e5c0eca8997f8d06001eb071d89865a8d0b985081a66b131c06c32445776a14b5e03746
║  9596f097ccc4bb991aaa72df3b1909747d7bf2919a9b58447c47bda456deec43b3f119d91b00bcb21c2f362eb00f7a2ff7d58e93e75da3fe42decd738ac5080e
║  638f13437854b2767d883ec0e426b688aa95adcc22757fbfb42da8e1c489408b1180d8552f0437d9124aba4f79fb00d66a7fc7feef7f0f4ee1548975927391e5
║  276302f64bcc1b7cab854ddfcc17790f7db33f050a4630dacf191b091b0ace6cbc4343fb1b3f4767155231b85e5e8bd968d4564b1a9abeafd21d61b1c482c837
║  c754923b17536f1c45b119da33d9c04ac2975c32d462df6200e45d376d60fa6b23fd4eaf5cc54cc3eef0ab81bc32899ac6c9cc5521779a3412189d677390cc38
║  b90e586adc092dfdfae6c64c0059e686da402d73b9a4ec9385ce976a0c2077d6e142162cc247529031fefe554bff8fc41042f353a312188f75eef76e22add163
║  e0b70eea51afe84709486ce6576d15d28f6ef5ac58b200ae690700c8943c537e3ff466c685fa4d7ac256a604a9774b6c26165b043b5c2f2686ec3ffaf4b182a9
║  11e456cb572a904b9329fec05e74cde7c1653b4a3e2a93d009a73e76d90f1e09eaca0fedcb4b5fb97907ce5b5d3b57c064cec4eae3a4d2ac9557d199e74559a9
║  040e1d518da9ccecff14175e6295c0e8fe131c3b41646d7d94a40b4c565967dbe0e14057647779db171d4b6a802b3c5456c9e50473f200000000000000000000
║  000000000000000000000009111a22282d3336
╚═══ 1 ═══╝
*)
