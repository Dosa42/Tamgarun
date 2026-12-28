(*
UAGL ─ MldsaUnpackHint_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* _vfy_unpack_h of ML-DSA-87 (k = 8, omega = 75) and ML-DSA-65 (k = 6,
   omega = 55) against HintBitUnpack of FIPS 204.

   rws           loop invariant: rows 0..i-1 of h represent a vector over R_q,
                 the other rows are zero, the memory outside h is unchanged
   unpack_h_*    the return value is 0 and h holds the vector of hintBitUnpack,
                 or the return value is -1 and hintBitUnpack fails; memory
                 frame, array bounds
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
require import MldsaPackHint_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Rows of the output of _vfy_unpack_h                                        *)

lemma vec_store m h i j t w k : 0 <= i < k => 0 <= j < k => 0 <= t < 256 =>
  vec_at (storeW32 m (h + 1024 * i + 4 * t) w) h j
  = if j = i then (vec_at m h j).[t <- w] else vec_at m h j.
proof.
move=> hi hj ht; have ->: h + 1024 * i + 4 * t = h + 4 * (256 * i + t) by ring.
case: (j = i) => [->> | ne]; apply Array256.tP => x hx; rewrite cf_vec // (cf_store m h h k) 1..3:/#.
+ by rewrite get_setE // cf_vec //=; case: (x = t) => [-> // | nx]; rewrite ifF /#.
by rewrite ifF 1:/# cf_vec.
qed.

lemma reps_set A p t : reps A p 0 1 => 0 <= t < 256 =>
  reps A.[t <- W32.of_int 1] p.[t <- Zq.one] 0 1.
proof.
move=> [<- hb] ht; have e1: W32.to_sint (W32.of_int 1) = 1 by rewrite sint32_of /smod32.
split; last by move=> i hi; rewrite get_setE //; case: (i = t) => _; [rewrite e1 | apply hb].
apply Array256.ext_eq => i hi; rewrite lifts_wpolyE // !get_setE //.
by case: (i = t) => _; [rewrite e1 incoeff1 | rewrite lifts_wpolyE].
qed.

lemma reps0 : reps (Array256.create W32.zero) (Array256.init (fun _ => Zq.zero)) 0 1.
proof.
have e0: W32.to_sint (W32.of_int 0) = 0 by rewrite sint32_of /smod32.
split; last by move=> i hi; rewrite createiE // e0.
by apply Array256.ext_eq => i hi; rewrite lifts_wpolyE // createiE // e0 initiE //= incoeff0.
qed.

(* rows 0..i-1 represent H, rows i..k-1 are zero                              *)
op [opaque] rws (k h : int) (H : int -> poly) (m0 m : global_mem_t) (i : int) =
     frameN m0 m h (1024 * k)
  /\ (forall j, 0 <= j < i => reps (vec_at m h j) (H j) 0 1)
  /\ (forall j, i <= j < k => vec_at m h j = Array256.create W32.zero).

lemma rws_rd k h H m0 m i s N x : rws k h H m0 m i => disjN h (1024 * k) s N => 0 <= x < N =>
  bat m s x = bat m0 s x.
proof. by rewrite /rws => -[hf _] hd hx; rewrite /bat /loadW8 hf // /#. qed.

(* row i starts as zero                                                       *)
lemma rws_new k h H H' m0 m i : rws k h H m0 m i => 0 <= i < k =>
  (forall j, 0 <= j < i => H' j = H j) => H' i = Array256.init (fun _ => Zq.zero) =>
  rws k h H' m0 m (i + 1).
proof.
rewrite /rws => -[hf [hr hz]] hi e e0; do! split => //; last by move=> j hj; apply hz; smt().
move=> j hj; case: (j = i) => [->> | ne]; first by rewrite hz 1:/# e0; apply reps0.
by rewrite e 1:/#; apply hr; smt().
qed.

(* one coefficient of row i set                                               *)
lemma rws_set k h H H' m0 m i t : rws k h H m0 m (i + 1) => 0 <= i < k => 0 <= t < 256 =>
  (forall j, 0 <= j < i => H' j = H j) => H' i = (H i).[t <- Zq.one] =>
  rws k h H' m0 (storeW32 m (h + 1024 * i + 4 * t) (W32.of_int 1)) (i + 1).
proof.
rewrite /rws => -[hf [hr hz]] hi ht e e1; do! split.
+ by move=> x hx; rewrite get_storeW32E hf // /#.
+ move=> j hj; rewrite (vec_store m h i j t _ k) 1,2,3:/#; case: (j = i) => [->> | ne].
  + by rewrite e1; apply reps_set => //; apply hr; smt().
  by rewrite e 1:/#; apply hr; smt().
by move=> j hj; rewrite (vec_store m h i j t _ k) 1,2,3:/# ifF 1:/#; apply hz.
qed.

lemma rws_end k h H m0 m i : rws k h H m0 m i => k <= i =>
  frameN m0 m h (1024 * k) /\ forall j, 0 <= j < k => reps (vec_at m h j) (H j) 0 1.
proof. by rewrite /rws => -[hf [hr _]] hi; split => // j hj; apply hr; smt(). qed.

lemma rws_fr k h H m0 m i : rws k h H m0 m i => frameN m0 m h (1024 * k).
proof. by rewrite /rws. qed.

(* the zeroing loop                                                           *)
lemma rws_z k h m0 m m' i : 0 <= i < k => frameN m0 m h (1024 * k) =>
  (forall j, 0 <= j < i => vec_at m h j = Array256.create W32.zero) =>
  frame32 m m' (h + 1024 * i) => coefs_at m' (h + 1024 * i) = Array256.create W32.zero =>
  frameN m0 m' h (1024 * k) /\ (forall j, 0 <= j < i + 1 => vec_at m' h j = Array256.create W32.zero).
proof.
move=> hi hf hz hf' h0; split; first by move=> x hx; rewrite hf' 1:/# hf.
move=> j hj; case: (j = i) => [->> // | ne]; rewrite -(hz j) 1:/# /vec_at.
by apply (coefs_frameN _ _ (h + 1024 * i) 1024) => // /#.
qed.

(* a source byte as a word                                                    *)
lemma zb_u (w : W8.t) : to_uint (u_zext8 w) = to_uint w /\ 0 <= to_uint w < 256.
proof. by have [-> h] := zext8_of w; rewrite to_uint_small //= /#. qed.

lemma zb_nez (w : W8.t) : u_nez (u_zext8 w) = (to_uint w <> 0).
proof.
have [e h] := zb_u w; rewrite /u_nez; case: (to_uint w = 0) => h0.
+ by have [-> _] := zext8_of w; rewrite h0.
have ne: u_zext8 w <> W64.zero by apply (contraNneq false) => // h1; move: e; rewrite h1 /= /#.
by rewrite ne.
qed.

lemma src_rd k h H m0 m i (s x : W64.t) N : rws k h H m0 m i => disjN h (1024 * k) (to_uint s) N =>
  to_uint s + N <= 18446744073709551616 => to_uint x < N =>
     to_uint (u_zext8 (loadW8 m (u_addr8 s x))) = to_uint (nth witness (bytes m0 (to_uint s) N) (to_uint x))
  /\ 0 <= to_uint (nth witness (bytes m0 (to_uint s) N) (to_uint x)) < 256.
proof.
move=> hw hd hs hx; have h0 := W64.to_uint_cmp x.
rewrite nth_bytes 1:/# (adr8 s x N (to_uint x)) 1..3:/#.
by rewrite -(rws_rd _ _ _ _ _ _ _ _ _ hw hd) 1:/#; apply zb_u.
qed.

phoare poly_zero_ph (_p : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_zero : v_p = _p /\ okp _p /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _p) = Array256.create W32.zero /\
        frame32 _m Glob.mem (to_uint _p) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_zero_ll (poly_zero_h _p _m). qed.

phoare poly_zero_65_ph (_p : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_zero : v_p = _p /\ okp _p /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _p) = Array256.create W32.zero /\
        frame32 _m Glob.mem (to_uint _p) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_zero_65 (poly_zero_ph _p _m) => /#. qed.

(* ------------------------------------------------------------------------- *)
(* _vfy_unpack_h, ML-DSA-87                                                  *)

equiv unpack_h_87 (_h _s : W64.t) (_m : global_mem_t) :
  UMldsa87.f__vfy_unpack_h ~ MLDSA87.HintPackUnpack.hintBitUnpack :
    v_h{1} = _h /\ v_src{1} = _s /\ Glob.mem{1} = _m /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\
    okv _h 8 /\ to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83
    ==>
    (res{2} = None => res{1} = W64.of_int (-1)) /\
    (res{2} <> None => res{1} = W64.zero /\
       forall j, 0 <= j < 8 => reps (vec_at Glob.mem{1} (to_uint _h) j) (oget res{2}).[j] 0 1) /\
    frameN _m Glob.mem{1} (to_uint _h) 8192 /\ UGhost.safe{1}.
proof.
proc.
seq 12 4 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
            error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ to_uint v_i{1} = i{2} /\ i{2} = 0 /\
            to_uint v_prev{1} = index{2} /\ index{2} = 0 /\
            rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} 0).
+ wp; while{1} (v_h{1} = _h /\ okv _h 8 /\ UGhost.safe{1} /\ 0 <= to_uint v_i{1} <= 8 /\
              frameN _m Glob.mem{1} (to_uint _h) 8192 /\
              (forall j, 0 <= j < to_uint v_i{1} => vec_at Glob.mem{1} (to_uint _h) j = Array256.create W32.zero))
             (8 - to_uint v_i{1}).
  - move=> &2 z; wp; ecall (poly_zero_ph (u_leas v_h v_i 10) Glob.mem).
    auto => /> &1 hv hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    have hi: 0 <= to_uint v_i{1} < 8 by smt().
    have [e1 o1] := leas_poly _h v_i{1} 8 hv hi _ => //.
    rewrite o1 e1 hn /= => m' s' h0 hf' _; rewrite uaddc 1,2:/#.
    by have [h1 h2] := rws_z 8 (to_uint _h) _ _ _ _ hi hf hz hf' h0; smt().
  auto => /> &1 hs hv hr hd; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 8 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by rewrite /rws; do! split => // /#.
seq 1 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
           error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 75 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
           frameN _m Glob.mem{1} (to_uint _h) 8192 /\
           (!error{2} => rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} 8)).
+ while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 75 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
         frameN _m Glob.mem{1} (to_uint _h) 8192 /\ 0 <= to_uint v_i{1} <= 8 /\ to_uint v_i{1} = i{2} /\
         (!error{2} => rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} i{2})); last first.
  + auto => /> &1 &2 hs hv hr hd _ _ e0 ep hw; have hf := rws_fr _ _ _ _ _ _ hw.
    rewrite e0 ep ltc 1,2:/# e0 /=; split; first by done.
    move=> m s d i pr rt hR ix _ hn _ _ _ _ _ _ hi0 hi1 hw' hd'.
    have hk: 8 <= to_uint i by move: hn; rewrite hd' /= -lezNgt.
    have ei: to_uint i = 8 by smt().
    by have := hw' hd'; rewrite ei.
  seq 2 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ 0 <= index{2} <= 75 /\ to_uint v_prev{1} = index{2} /\
         0 <= to_uint v_i{1} < 8 /\ to_uint v_i{1} = i{2} /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} (i{2} + 1) /\
         to_uint v_cur{1} = to_uint (nth witness y{2} (75 + i{2})) /\ to_uint v_cur{1} < 256).
  + auto => /> &1 &2 hs hv hr hd hr1 hx0 hx1 hp' hf hi0 hi1 hw' hd1 _ hi; have {hi} hi: to_uint v_i{1} < 8 by exact hi.
    have hw := hw' hd1; have ep := hp' hd1; have e5: to_uint (u_add (W64.of_int 75) v_i{1}) = 75 + to_uint v_i{1} by apply cadd; smt().
    rewrite e5 (adr8 _ _ 83 (75 + to_uint v_i{1}) hr) 1,2:/# nth_bytes 1:/#.
    have [-> hb] := zb_u (loadW8 Glob.mem{1} (to_uint _s + (75 + to_uint v_i{1}))).
    move: hb; rewrite -/(bat Glob.mem{1} (to_uint _s) (75 + to_uint v_i{1})) (rws_rd _ _ _ _ _ _ _ _ _ hw hd) 1:/# /= => -[_ ->].
    split; first by smt().
    split; first by exact ep.
    split => //; by apply (rws_new _ _ _ _ _ _ _ hw) => //; [move=> j hj; rewrite /rw87 MLDSA87.KArray.get_setE /# | rewrite /rw87 MLDSA87.KArray.get_setE].
  case (to_uint v_cur{1} < index{2}).
  + rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; rewrite ltv 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; left; move: hlt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb hlt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  case (75 < to_uint v_cur{1}).
  + rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
    rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; right; move: hgt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb _ hgt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
  rcondf{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt hgt; move: hlt hgt; rewrite ec /= => -> ->.
  wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (75 + i{2})) /\ to_uint v_cur{1} <= 75 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} <= to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 8 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} (i{2} + 1)); last first.
  + auto => /> &1 &2 hs hv hr hd hr1 hnd hp0 hp1 hi0 hi1 hw ec hb hlt hgt.
    have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 83) (MLDSA87.w_hint + to_uint v_i{1})) by exact ec.
    have kk: MLDSA87.kvec = 8 by done.
    rewrite -ec2 kk ltv 1,2:/#; split; first by smt().
    move=> m s d k rt hR _ hn _ _ _ hk0 hk1 hw'; have hf := rws_fr _ _ _ _ _ _ hw'.
    have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
    rewrite eI ltc 1,2:/# eI; split => hd'; last by smt().
    have ek: to_uint v_cur{1} = to_uint k by smt().
    by smt().
  case (_first{2} < index{2} /\ to_uint (nth witness y{2} index{2}) <= to_uint (nth witness y{2} (index{2} - 1))).
  + rcondt{2} 1; first by auto.
    rcondt{1} 3; first by auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 _; rewrite gtv 1,2:/#.
    rcondt{1} 5.
    + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; have e1 := subc1 v_k{1} _; 1: smt().
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
      by rewrite gev ?r1 ?r2 1,2:/# e1.
    rcondf{1} 7; first by auto.
    by auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; rewrite subc1 /#.
  rcondf{2} 1; first by auto.
  seq 3 0 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (75 + i{2})) /\ to_uint v_cur{1} <= 75 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} < to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 8 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} (i{2} + 1) /\ !b_done{1} /\
         to_uint v_idx{1} = to_uint (nth witness y{2} index{2}) /\ to_uint v_idx{1} < 256).
  + case (u_gt v_k{1} v_prev{1}).
    + rcondt{1} 3; first by auto.
      rcondf{1} 5.
      + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ hlt _ hc; rewrite gtv 1,2:/# => h1; have e1 := subc1 v_k{1} _; 1: smt().
        have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
        have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
        by rewrite gev ?r1 ?r2 1,2:/# e1; smt().
      auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc; rewrite gtv 1,2:/# => h1.
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      by rewrite r1 subc1 /#.
    rcondf{1} 3; first by auto.
    auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc _.
    have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
    by rewrite r1 /#.
  rcondt{1} 1; first by auto.
  auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd eix hix.
  have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 83) (MLDSA87.w_hint + to_uint v_i{1})) by exact ec.
  have hi: 0 <= to_uint v_i{1} < 8 by smt().
  have h0 := W64.to_uint_cmp v_idx{1}.
  have [e1 o1] := leas_poly _h v_i{1} 8 hv hi _ => //.
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite -ec2 addr32 1,2:/# e1 trunc_of eK ltv 1,2:/# eK -eix.
  have hw2: rws 8 (to_uint _h) (rw87 h{2}.[to_uint v_i{1} <- h{2}.[to_uint v_i{1}].[to_uint v_idx{1} <- Zq.one]]) _m
    (storeW32 Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1} + 4 * to_uint v_idx{1}) (W32.of_int 1)) (to_uint v_i{1} + 1).
  + apply (rws_set _ _ _ _ _ _ _ _ hw hi) => //; 1: smt().
    + by move=> j hj; rewrite /rw87 MLDSA87.KArray.get_setE /#.
    by rewrite /rw87 MLDSA87.KArray.get_setE.
  by smt().
case (error{2}).
+ rcondf{1} 1; first by auto => />.
  rcondf{2} 1; first by auto => />.
  by auto => /> /#.
rcondt{1} 1; first by auto => />.
wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 75 /\ to_uint v_k{1} = index{2} /\
         frameN _m Glob.mem{1} (to_uint _h) 8192 /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} 8).
+ auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hf hw hnd _ hlt; have {hlt} hlt: to_uint v_k{1} < 75 by exact hlt.
  have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite zb_nez eK ltc 1,2:/# eK; move: r1; have [-> _] := zb_u (loadW8 Glob.mem{1} (u_addr8 _s v_k{1})) => ->.
  by smt().
auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hp hf hw' hnd; have hw := hw' hnd; have ep := hp hnd.
have [_ hR] := rws_end _ _ _ _ _ _ hw _ => //.
rewrite ep ltc 1,2:/# ep hw /=; move=> sf dn k rt _ _ _ hrt _ _.
split => hdn; last by rewrite hdn /=; apply hrt.
move=> j hj0 hj1; have [e hb] := hR j _; 1: smt().
by split; [exact e | move=> i hi0 hi1; have := hb i _; smt()].
qed.

(* ------------------------------------------------------------------------- *)
(* _vfy_unpack_h, ML-DSA-65                                                  *)

equiv unpack_h_65 (_h _s : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65__vfy_unpack_h ~ MLDSA65.HintPackUnpack.hintBitUnpack :
    v_h{1} = _h /\ v_src{1} = _s /\ Glob.mem{1} = _m /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\
    okv _h 6 /\ to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61
    ==>
    (res{2} = None => res{1} = W64.of_int (-1)) /\
    (res{2} <> None => res{1} = W64.zero /\
       forall j, 0 <= j < 6 => reps (vec_at Glob.mem{1} (to_uint _h) j) (oget res{2}).[j] 0 1) /\
    frameN _m Glob.mem{1} (to_uint _h) 6144 /\ UGhost.safe{1}.
proof.
proc.
seq 12 4 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
            error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ to_uint v_i{1} = i{2} /\ i{2} = 0 /\
            to_uint v_prev{1} = index{2} /\ index{2} = 0 /\
            rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} 0).
+ wp; while{1} (v_h{1} = _h /\ okv _h 6 /\ UGhost.safe{1} /\ 0 <= to_uint v_i{1} <= 6 /\
              frameN _m Glob.mem{1} (to_uint _h) 6144 /\
              (forall j, 0 <= j < to_uint v_i{1} => vec_at Glob.mem{1} (to_uint _h) j = Array256.create W32.zero))
             (6 - to_uint v_i{1}).
  - move=> &2 z; wp; ecall (poly_zero_65_ph (u_leas v_h v_i 10) Glob.mem).
    auto => /> &1 hv hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    have hi: 0 <= to_uint v_i{1} < 6 by smt().
    have [e1 o1] := leas_poly _h v_i{1} 6 hv hi _ => //.
    rewrite o1 e1 hn /= => m' s' h0 hf' _; rewrite uaddc 1,2:/#.
    by have [h1 h2] := rws_z 6 (to_uint _h) _ _ _ _ hi hf hz hf' h0; smt().
  auto => /> &1 hs hv hr hd; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 6 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by rewrite /rws; do! split => // /#.
seq 1 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
           error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 55 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
           frameN _m Glob.mem{1} (to_uint _h) 6144 /\
           (!error{2} => rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} 6)).
+ while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 55 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
         frameN _m Glob.mem{1} (to_uint _h) 6144 /\ 0 <= to_uint v_i{1} <= 6 /\ to_uint v_i{1} = i{2} /\
         (!error{2} => rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} i{2})); last first.
  + auto => /> &1 &2 hs hv hr hd _ _ e0 ep hw; have hf := rws_fr _ _ _ _ _ _ hw.
    rewrite e0 ep ltc 1,2:/# e0 /=; split; first by done.
    move=> m s d i pr rt hR ix _ hn _ _ _ _ _ _ hi0 hi1 hw' hd'.
    have hk: 6 <= to_uint i by move: hn; rewrite hd' /= -lezNgt.
    have ei: to_uint i = 6 by smt().
    by have := hw' hd'; rewrite ei.
  seq 2 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ 0 <= index{2} <= 55 /\ to_uint v_prev{1} = index{2} /\
         0 <= to_uint v_i{1} < 6 /\ to_uint v_i{1} = i{2} /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} (i{2} + 1) /\
         to_uint v_cur{1} = to_uint (nth witness y{2} (55 + i{2})) /\ to_uint v_cur{1} < 256).
  + auto => /> &1 &2 hs hv hr hd hr1 hx0 hx1 hp' hf hi0 hi1 hw' hd1 _ hi; have {hi} hi: to_uint v_i{1} < 6 by exact hi.
    have hw := hw' hd1; have ep := hp' hd1; have e5: to_uint (u_add (W64.of_int 55) v_i{1}) = 55 + to_uint v_i{1} by apply cadd; smt().
    rewrite e5 (adr8 _ _ 61 (55 + to_uint v_i{1}) hr) 1,2:/# nth_bytes 1:/#.
    have [-> hb] := zb_u (loadW8 Glob.mem{1} (to_uint _s + (55 + to_uint v_i{1}))).
    move: hb; rewrite -/(bat Glob.mem{1} (to_uint _s) (55 + to_uint v_i{1})) (rws_rd _ _ _ _ _ _ _ _ _ hw hd) 1:/# /= => -[_ ->].
    split; first by smt().
    split; first by exact ep.
    split => //; by apply (rws_new _ _ _ _ _ _ _ hw) => //; [move=> j hj; rewrite /rw65 MLDSA65.KArray.get_setE /# | rewrite /rw65 MLDSA65.KArray.get_setE].
  case (to_uint v_cur{1} < index{2}).
  + rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; rewrite ltv 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; left; move: hlt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb hlt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  case (55 < to_uint v_cur{1}).
  + rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
    rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; right; move: hgt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb _ hgt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
  rcondf{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt hgt; move: hlt hgt; rewrite ec /= => -> ->.
  wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (55 + i{2})) /\ to_uint v_cur{1} <= 55 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} <= to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 6 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} (i{2} + 1)); last first.
  + auto => /> &1 &2 hs hv hr hd hr1 hnd hp0 hp1 hi0 hi1 hw ec hb hlt hgt.
    have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 61) (MLDSA65.w_hint + to_uint v_i{1})) by exact ec.
    have kk: MLDSA65.kvec = 6 by done.
    rewrite -ec2 kk ltv 1,2:/#; split; first by smt().
    move=> m s d k rt hR _ hn _ _ _ hk0 hk1 hw'; have hf := rws_fr _ _ _ _ _ _ hw'.
    have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
    rewrite eI ltc 1,2:/# eI; split => hd'; last by smt().
    have ek: to_uint v_cur{1} = to_uint k by smt().
    by smt().
  case (_first{2} < index{2} /\ to_uint (nth witness y{2} index{2}) <= to_uint (nth witness y{2} (index{2} - 1))).
  + rcondt{2} 1; first by auto.
    rcondt{1} 3; first by auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 _; rewrite gtv 1,2:/#.
    rcondt{1} 5.
    + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; have e1 := subc1 v_k{1} _; 1: smt().
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
      by rewrite gev ?r1 ?r2 1,2:/# e1.
    rcondf{1} 7; first by auto.
    by auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; rewrite subc1 /#.
  rcondf{2} 1; first by auto.
  seq 3 0 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (55 + i{2})) /\ to_uint v_cur{1} <= 55 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} < to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 6 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} (i{2} + 1) /\ !b_done{1} /\
         to_uint v_idx{1} = to_uint (nth witness y{2} index{2}) /\ to_uint v_idx{1} < 256).
  + case (u_gt v_k{1} v_prev{1}).
    + rcondt{1} 3; first by auto.
      rcondf{1} 5.
      + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ hlt _ hc; rewrite gtv 1,2:/# => h1; have e1 := subc1 v_k{1} _; 1: smt().
        have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
        have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
        by rewrite gev ?r1 ?r2 1,2:/# e1; smt().
      auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc; rewrite gtv 1,2:/# => h1.
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      by rewrite r1 subc1 /#.
    rcondf{1} 3; first by auto.
    auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc _.
    have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
    by rewrite r1 /#.
  rcondt{1} 1; first by auto.
  auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd eix hix.
  have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 61) (MLDSA65.w_hint + to_uint v_i{1})) by exact ec.
  have hi: 0 <= to_uint v_i{1} < 6 by smt().
  have h0 := W64.to_uint_cmp v_idx{1}.
  have [e1 o1] := leas_poly _h v_i{1} 6 hv hi _ => //.
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite -ec2 addr32 1,2:/# e1 trunc_of eK ltv 1,2:/# eK -eix.
  have hw2: rws 6 (to_uint _h) (rw65 h{2}.[to_uint v_i{1} <- h{2}.[to_uint v_i{1}].[to_uint v_idx{1} <- Zq.one]]) _m
    (storeW32 Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1} + 4 * to_uint v_idx{1}) (W32.of_int 1)) (to_uint v_i{1} + 1).
  + apply (rws_set _ _ _ _ _ _ _ _ hw hi) => //; 1: smt().
    + by move=> j hj; rewrite /rw65 MLDSA65.KArray.get_setE /#.
    by rewrite /rw65 MLDSA65.KArray.get_setE.
  by smt().
case (error{2}).
+ rcondf{1} 1; first by auto => />.
  rcondf{2} 1; first by auto => />.
  by auto => /> /#.
rcondt{1} 1; first by auto => />.
wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 55 /\ to_uint v_k{1} = index{2} /\
         frameN _m Glob.mem{1} (to_uint _h) 6144 /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} 6).
+ auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hf hw hnd _ hlt; have {hlt} hlt: to_uint v_k{1} < 55 by exact hlt.
  have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite zb_nez eK ltc 1,2:/# eK; move: r1; have [-> _] := zb_u (loadW8 Glob.mem{1} (u_addr8 _s v_k{1})) => ->.
  by smt().
auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hp hf hw' hnd; have hw := hw' hnd; have ep := hp hnd.
have [_ hR] := rws_end _ _ _ _ _ _ hw _ => //.
rewrite ep ltc 1,2:/# ep hw /=; move=> sf dn k rt _ _ _ hrt _ _.
split => hdn; last by rewrite hdn /=; apply hrt.
move=> j hj0 hj1; have [e hb] := hR j _; 1: smt().
by split; [exact e | move=> i hi0 hi1; have := hb i _; smt()].
qed.

(* ------------------------------------------------------------------------- *)
(* Termination                                                                *)

lemma poly_zero_65_ll : islossless UMldsa65.f_mldsa65_poly_zero.
proof. by conseq poly_zero_65 poly_zero_ll => // /#. qed.

lemma unpack_h_87_ll : islossless UMldsa87.f__vfy_unpack_h.
proof.
proc; seq 12 : true => //.
+ wp; while true (8 - to_sint v_i).
  + by move=> z; wp; call poly_zero_ll; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
seq 1 : true => //.
+ while true (8 - to_sint v_i + b2i (!b_done)); last by auto => /> d i; rewrite /u_lt (sint_small 8) // /#.
  move=> z; seq 2 : (!b_done /\ u_lt v_i (W64.of_int 8) /\ 8 - to_sint v_i + b2i (!b_done) = z) => //; 1: by auto.
  + if; first by auto => /> /#.
    if; first by auto => /> /#.
    wp; while (u_lt v_i (W64.of_int 8) /\ 8 - to_sint v_i + 1 = z) (to_sint v_cur - to_sint v_k + b2i (!b_done)).
    + move=> z2; auto => /> &hr hi hd hk; have hs := sadd1 _ _ hk.
      by move: hk; rewrite /u_lt; smt().
    auto => /> &hr hd hi _ _ d k; split; first by rewrite /u_lt /#.
    by move=> _ _; have [-> ?] := lt_step _ _ _ hi; rewrite /b2i /= /#.
  by hoare; auto.
if => //; wp; while true (75 - to_sint v_k + b2i (!b_done)).
+ move=> z; auto => /> &hr hd hk; have [-> ?] := lt_step _ _ _ hk => //; smt().
by auto => /> &hr hd d k; rewrite /u_lt (sint_small 75) // /#.
qed.

lemma hintBitUnpack_87_ll : islossless MLDSA87.HintPackUnpack.hintBitUnpack.
proof.
proc; while true (MLDSA87.w_hint - index + b2i (!error)); first by move=> z; auto => /> /#.
while true (MLDSA87.kvec - i + b2i (!error)); last by auto => /> /#.
move=> z; seq 1 : (i < MLDSA87.kvec /\ !error /\ MLDSA87.kvec - i + b2i (!error) = z) => //; 1: by auto.
+ if; first by auto => /> /#.
  wp; while (i < MLDSA87.kvec /\ MLDSA87.kvec - i + 1 = z)
            (to_uint (nth witness y (MLDSA87.w_hint + i)) - index + b2i (!error)); last by auto => /> /#.
  by move=> z2; auto => /> /#.
by hoare; auto.
qed.

lemma unpack_h_65_ll : islossless UMldsa65.f_mldsa65__vfy_unpack_h.
proof.
proc; seq 12 : true => //.
+ wp; while true (6 - to_sint v_i).
  + by move=> z; wp; call poly_zero_65_ll; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
seq 1 : true => //.
+ while true (6 - to_sint v_i + b2i (!b_done)); last by auto => /> d i; rewrite /u_lt (sint_small 6) // /#.
  move=> z; seq 2 : (!b_done /\ u_lt v_i (W64.of_int 6) /\ 6 - to_sint v_i + b2i (!b_done) = z) => //; 1: by auto.
  + if; first by auto => /> /#.
    if; first by auto => /> /#.
    wp; while (u_lt v_i (W64.of_int 6) /\ 6 - to_sint v_i + 1 = z) (to_sint v_cur - to_sint v_k + b2i (!b_done)).
    + move=> z2; auto => /> &hr hi hd hk; have hs := sadd1 _ _ hk.
      by move: hk; rewrite /u_lt; smt().
    auto => /> &hr hd hi _ _ d k; split; first by rewrite /u_lt /#.
    by move=> _ _; have [-> ?] := lt_step _ _ _ hi; rewrite /b2i /= /#.
  by hoare; auto.
if => //; wp; while true (55 - to_sint v_k + b2i (!b_done)).
+ move=> z; auto => /> &hr hd hk; have [-> ?] := lt_step _ _ _ hk => //; smt().
by auto => /> &hr hd d k; rewrite /u_lt (sint_small 55) // /#.
qed.

lemma hintBitUnpack_65_ll : islossless MLDSA65.HintPackUnpack.hintBitUnpack.
proof.
proc; while true (MLDSA65.w_hint - index + b2i (!error)); first by move=> z; auto => /> /#.
while true (MLDSA65.kvec - i + b2i (!error)); last by auto => /> /#.
move=> z; seq 1 : (i < MLDSA65.kvec /\ !error /\ MLDSA65.kvec - i + b2i (!error) = z) => //; 1: by auto.
+ if; first by auto => /> /#.
  wp; while (i < MLDSA65.kvec /\ MLDSA65.kvec - i + 1 = z)
            (to_uint (nth witness y (MLDSA65.w_hint + i)) - index + b2i (!error)); last by auto => /> /#.
  by move=> z2; auto => /> /#.
by hoare; auto.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaUnpackHint_UAGL_Proof.ec ◇
║  kapsam ─ 35255 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5d0b6bef1d20ab88488fd705bacd8a5877798596b9fce8a757d846b610ff6f726305cef0adcc87b76c0d8278c0ae6b5e6f76fa415f22bf0aa69090bce888990e
║
║  4bad2bf34d3dae7606feb47e198a24beea09656d35caab49b20a33dd6a08924e69be84d14a8288c4c0715976480044c7c15f86bc7852900e3fb5f6dba6474773
║  fae29c0266d4e98a9b1824e6dbdbf359f76d955d292ba2eee383fbdfb9a719ff89e7f141651ca80a0565a21a752427eef3edce1868183705247ceca26644af6c
║  472b0300c405d71e62b7b4d078acaabf78a785cb03b4f38d14148238a3161a099549b7db28ed466b2e8907755808fadfcfc9735cbd368f14bb22d8d2c67a5c8e
║  048764e0e1118b523d47030a4f036298d7bb94e3624a2786d28cd0e4e68d8f7ced203d4bb54d90247082afa9e72dd36be7ea1bead4e858df4da8a63c79e5bb37
║  7768a0671501465360a7e96ce39284728cfcbf3fdefbd1c11dce628c9767de498c08adf6d572b526e9126ae92bb32775e5874bc03bac3419f8ada9d51ad0c4f4
║  2083ad07b014aacabe90b11437c514084e4d220de6e3ac021c4322ec145dd4e0c17e391c888c7ed2e697cfd35709d7cc6ce1ba6b062a19ee7ff0ac6c747a2fb6
║  98e99628e2ffe8e8f40d8657742eb67502e26ea1655e37f42c88854a39292be9b5dcd44023e4035a357376a65f2992c6589f8cfaa69ed092dc76b1ff0904d6c8
║  a51d5572c8734b9e44da3ae3aa8fac42f600878246daae243526bb9e9f4ab565b760557a57de58b86043a3d1168b7e52e9abe6d91ddd73dd3ff3d8939331e296
║  6098c6d11db595cdc7cac5bcd71d1e4e8b57531725de572b21a4b8484265c7adf4c37f1a18fa40191228103afd4a706f191192dfccde4ea4ef6960e76aead648
║  b72193afcf47456d5df07a68a1d89fb85bef0c07366b56a81d1cea9bd8b2d22c7f1558b993bb48a231ff4008e1d5053c8f7012568e289500a61e0ad82d95d607
║  c9ede101f9131850abdb943f7333ae8e698d0854c81ca541ff00a76d4936a4462ddbdc0e65a0e690114773839bd6f3f7bd9a33e57445d5c437522565e63094e6
║  e0d422a4434b3221e48d1c88cfe8285d8245d22e4f8cef9a1f491d85f796301be0489b46dfbe7a425c718011bb876ed2c82ed3089a5347b3ee6d38ce650d7a8d
║  8330f05de0d3d5611289f7a993e837c29c7d8c28f914c92b9bb2efbe6409040f10adb1dd875f69c1605f1e8450b969b151e1e5d1e332395522bc5ed28f064fc6
║  afcd427f33f6f69b3f96d010b315b3a593122c0893068575f4d5115005bea8c99c978dbf63a20294f0609043fd8a174e1e8f98066d8e049fcf77edb96df980ec
║  168c219811057e7ca33327de0bfe917b07f68b457aa007bff8a12d8407c8718341967d553af31ff8a086f31da42ba1835ffff5fc73336834b497735b2d213bf5
║  117621c5a65f295e2f75d3efe18f6b54536f3b480c9ce95eca868e29781367eafd916618126808b244d0f39d548e8f3365e72d39926def733bae0e063eb51a0c
║  183e8654276dff36f0a769430c6504c2d9b18a4e0d2b46d6fd7f450b4e1bf7f4978f4fe77348cdfb82cdcc32879a0fe00949d235712061bbeb24121de33a661b
║  2c125ac6ff04adb17ae2b7e318080d2c5edf40385d4af2300d070686e261124171b15c4730a049de0e71813a48707cb94ac16a340f81d7154b19c7b8c5ec5a35
║  aa89a8979735698d682f751ae9f09cfe65b9aa46db43bbae4168efa4650895f17e44cfc74c7aafd1da97296005fdfb57042f84c61284de6139b37dc44f17bfb9
║  74e963dbe6da2f4e663aa7b7cab6ad23357880e4c1b04183554aa9bcb183971598c908368767e54c1b991b7f60d4aa293d03a71341e164c81d60a8511cc2ae4d
║  62c7686a3045c5d6474676872053e0b6465aec81f2088e6acfe8a7317b7f6085cd4c6b0eb268c248224c94894419fd5fab0d90d27cf8ed4aefed071ddc0c62a3
║  7f81b3f9f4693d40f847696b63eb2ff39fd3b7d28ec580d26d9626690ec3189908f8cc7ec798b1861a0409777b5111529244af81e9584b2d94ef28d0b4cff637
║  e1c74f9b7ab06340ddca6d91b52e2cfbe1f27bbcb22e6354391f55f2cf10b15960846748b56a6674ab808557fec6bb67ecf2c5071c1950e7cd34c2dc41630dc2
║  0a69866a83389fae32a25f9b319e0b859774dc3f335a4e0504a5c1f83c800114ee9767eedad42c8cb66c2c09bcf675e435352ac307d91387e68de64091335e8f
║  0e3bc0b3531a14361488e1a6575f04e205bab05f1618b0759932e1410c9368052960550dc8f18ade27946108f2fd3bdf1dc9145e6bc916c82b7b1d51e31c72f5
║  ab443a201ac4b0d773d7e9be99e5a5b7216776459587b62748f806d43204fc45233ede4acc6b5b466ef540b962d4ea5e0483e635fee6e3ea467835eed65a5bff
║  4b6606c1462f0cbe205152da572efc15c2c57bfec45f64bc6f4a965392966b1281b4abc8b8c9004880bb95c5df40618f6b2234d2c10ba8d5f8c3841172aa2b16
║  ccd6372045731b7607eb683b600dba67f84ab21b1e44eb77176735d6ab87224750616b0a8387251a8290f74eb6f3b3c8da3bc29655bba37d754b7f6fcdacfced
║  1646207a889db548af45f0c7888f2bd351c8a9bfa85a75a03e4e430d5da43c926775a6abd662be79148b707fc3184455d0a87e89676a2816611647d4c1a7b92c
║  c30406e9f53ddf6caf57e03ad109f9c6cbcfcbd7bf6b2c36c9a3e1a05ae19c166918e576b71ac13bfabb62543c931b46bffb0e8671f1c1f0577fd88e56c1232e
║  9d9ca2ad16bd1c33737173b40967f30363c0f8c80f1e2a26399f94f32cabc374e131caa611a4b8b86b0139b0f74ce0a69c842f8727e8d30a1774f70336f49c43
║  7267c071597d2ac35a551860bed73a22a10575a20dd4692c99b2bc65ae2a9d1ec6dd2c00409ce1c65f5682beb6a43ba273aa079e12af24d9c5bf3270a6627ffe
║  405faa5b3ed10d13bfeaa4c7f858a4139bce1206c842622bf21b7ae2bd4ca2997e2ed26a1fe29f61de0f6f316e77bd5eea876257c952a576ed20a6db798988c0
║  ee10fe62f1f90ba1d908e7827acb29f17422e735a267a1354ca127a137d9fb4ed79365459cd8677cda824295c63a35658c6b741183be54118ed163acc5843f16
║  fa578769bfce8824514add0666491b97fe39e72fd4da980371867c640065ff1cb762c0fbe981dee5ff50f575a542c6260b5ddaeaded62c7ef3d008b177ae94a6
║  25a386d5ab93638c56555dbe51c29e23ee79517b6df551b051fa655ebdce898c52c070b407b4fb4a963c33ef0cfd29df34612b8516608566807f1bfbce2f8f55
║  dc52f28d398c6ea7929984094966a6d03c37cbdc5b7c4debb88e880a7a0d83973cf4e8463ce8693d1c19c76a0e24633e046dd7ea93fc4e642d7655258dabe027
║  5e592dad611cdb8a4bb82c43ff6fcbc91fccea9d444eefce7308a58c346c84251578dbe492370cd97855691bedfd50afb51267cad0fbf03d93c33e5985d343e8
║  6b4700f7d9fdb05ea69b246523eb0dedfb4f53299e29875f488d73a5a485466b2af8705a0bd15fe267d8bc4a7663b8c82bb592d40ba4f73094caf3d232c9b9ef
║  edc3f56665273e26985013ff0332062e110bc92f7f93b1ddbc6eece0d2a48831a32bacee806691b4d1fa70598adfc52339994dbc0f4a752f3ac79286ac30a4f2
║  c993ec2ade66876f66d18cecfa87a2a97c76d5a7fa7f74580d0a9d6634a44db140c10a337576a44512a96c2631b5e384da02722f8b3bed96a465aaa2f845810e
║  cf39c2a07d2a3e024851b9ef6322f688ab7fff89625ac14d3a1df298905ff85861da81aaf05e8b8271fb6749a868460631bdfad6b347442e5e52212417f407bc
║  fb20ede70c7381c3b649c3d243dcdc9a356da3719ab9b5d99ac5d5e1f8c6bce64c19bce77afc9768d3a899f3a856553a0e8499c57ed490d32495423d639f62a3
║  801be53158f6c3c7684c7adc3be89e3b46d66e0b6f1b7db0dcb01f89ee0e73ce9c4bceb02b52814477b9f8535a3bb7cd3c89c302f5178b7d2d9aa5c594ce3ba8
║  f76a98d59aa5f0d478d1f7d1b2796942cc9cc2ffda727ba020d7b9f935ade3ef3844503cc0c84dcf5a025fd9003d0495fe96f99427b7d168962cdbcdda2625a6
║  12b50019660b72e67f1873c733985a4b08e3e22748ae8bed0f8d8a10f49cda732026b6f090975d2fc8ab684a5fa2cdffcaacee218264a2d9d210d4ccf35c0328
║  1e3cf066f51dcc03a6886448f409d9ac0089f79f4948c813e6934b6f6a418a51095e101a13e8ec71733c6f41068f867f6f970ecde52b85ab567040059afab633
║  4d7f77df6644e435b5d54855f3a24d0dda616f8e2ab0be77aa00779d58b20d1692b59ba5653311593b9a7b72e5c72b61fa69862f224f1817a0b3a2a7dc949208
║  b5ea2bff39e3f2e1b985c5428f98df544cabc384be4d5e4c668862f76feaa98c289f8497b688ccd35a6cf9c0b8ef2cc7447088dc426bbe8224e2ce2e5e9b762e
║  39e7f7ea01027fc5e5995d6ead3839e12c6ad0b3d9bc631ae7812dcb8ab58e1d3f5a29204d9705921f2d5f9d3f3715a4253abf85ba9a0dadbf10816306d0f5f0
║  19ebc14ea949a6fa82488ad7fe9bd396f762a6dbaf5c59de9adf896502001f6dc2cb794c208d9e183960e902e19fbf9c09d4f9e44edf511bb7afb786abe5de4d
║  10e8c14d795cb69645970705d62566b46ed7b32654f1bd497ee00c60e0ba035fc92574bc7f8ce371a26ba6dc0fcb2c1366c4de3e9a416c3c1cb395dc0e5a85b0
║  f1c5fc5367e46ab9680b3c42d1046e5e42b3f7af4ff987da5bc34d8374f2fc8f55131a3f2bd0a8aa36f89aa2dba5780efe0342825cc8e8510c13b153d1cdd5c7
║  1e8f3473d92a30a63e8315fb04fd4cf2dca04d52acfa6ef2005f2c76c1260330b368946fa928cbda24a437e4b72fd0aa03abdc2ef9b00222b22b5a59fceeeefc
║  78287061e9b7fd84949759fc1af7066110ab458874bbc6150d190be0a9434fc083ffb5f8a772777a3b23cfa7fc89c05ab9108d4a87f35f750df185a9151ce0d1
║  d0a0b219288fb2f0526e7e9d18dbbe1349d9d7dd0387bbcdf64370c6b394be88bce5c2df7e325fcfe4f308b7030208a906cfd208d7d319d986e2c634288df77e
║  488ecac9ffa7280d7c46c46ad0ac36453b84fa912ee80023fe01bbe85b3478604ca32f4aba8d505e9a50b6af0eca4f51643b83efc75315481100718349077f0c
║  7cd5dc693140d2d223cd1714356385ef72038518c0f63d5979ee104de7d21d773aa5ed255ad16a3f3a038babe7ecbd25628a35c3e10a0eb8f8b93724b9b2b400
║  2d654fb9df3401f4072bb1c563eca16f4deda8b6139ee38ddb6b12b8d86abad3c3908722158154204de89c49adad29024e34ed0a346b7fa12ecd8c31cb0a618f
║  45f582a1b089449418af207f6bbf2b9b5ea16c4e60942b454827944d154056ce12dee9dda00ad921b3ff1fc9748c54b3b0dfbd3029aa6043aaad370fa651bae4
║  97f5f498953e8b573d1d66ac94de53189bb3acb04b687635d2c334a2dea7ddc79c1da958aa1947d401c19a29015de2ca58d80622e00844a0f7ab760face91a50
║  df4369e799635e4cc66792ecaa492c4843cc9ff99044a1d39ac5d82ad4ed9aa87918de9725e3bb3c3db04403d45e4d0a89119b635649f7ae3079a04144ce4d06
║  4ed824ff3718789f2d14d4ed91242e0a27da2e449aa3eade79e024b00a7586d8f6b936c305e88a3697c4a28b7eaffd06282e7c55f0d43aad5bc7b33ec8d38190
║  d1d492c0e59c40092466989a8066368dd34794c9a17567a557039206f1fde0a570049958532e4585965d219f1be8376d866ca5ec50215bfcc9e7aea363e1a3c1
║  cc6ea8e091b28a6c0881ee630691cbdd14e05597232763cb98b4344ec6f7034c41a46c29face33ebcf21621d652ad3aa7b322c1d5d29d61c8f6c4be3223dd4cb
║  07a6158daa1ff4fbfc270d822667a2c38777ac2da24c0f5fc6497e20b8f7c476446650a6ae7e9fa160c2fd14c428d1ae6ad84953dcc848e53a6b10b67e6f7d44
║  a1d62c5d9f26734b1bcbb34dbe3cae25aa7973849f3d523760ad83b71b0238bfcc1f17885f0bf5bf25fa024dc7f47e56bf0dd50e7295aa8bba3e046bca9d699f
║  d131a923fa60e313d3ad7dd1022ba54e5cb32490a83b45742866ccd4f413001eb182779beed31ee8f9093d48b9d78c3286afb5bd86f7312387b993df33eb4be7
║  f34cab6957168d43b484b754e3024fcbfb8f9dbe1a4b86445a1479620087c7df3c16941c6b2b05dc5c04f76bf9f3b9c6c71491ea5c665cc77c999cf7dcc5991f
║  971b021e3c26d18ac2473ddfbacd776ba53c980156daf4f70a89eee23880ff1b84f7553490ad7fb1a0a48f02be3663513344b84a115a605ea64436945f7c3790
║  d36ee7c1f037636772bed8136175ce92840e1ca4347777ab8bd3aa046f48dcfc4689191d16144245b889610bfa03a9f625536878cdc68a9af3a10c2507c9e742
║  1e505d687880c9d6db2229313a54bbcffa05343a3e4a89d41b26465f75e7649abacacbd3f13e767985a4a7c1ebf4051832374b6e8290b5bddef3f51d2539437b
║  829bc9cfdbedf3f90000000911181e252e3b48
╚═══ 1 ═══╝
*)
