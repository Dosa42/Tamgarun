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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  11d0471edfefc041a79083ac7483393a661e83d84389e9ad63244c563716147f4fa4d5de35b9da0fb7cd4570c6e39cb8778c1b14dfea42ec28c225fe18f37f0a
║
║  c66fbea938148440fbb1ba5ac105fa872fb89dc333bfa0fff820cdc135d5fe806655bf4be85c2c32d737d7abfb84345bb860140fe3fb9f11884960200f973a0b
║  eefad17b446c5ed38bffb459ca1db28583ffb01fdf922e8c466c2ac0e5298ca44f595184df4ae96cb0f8b8d636f6de708e56cafa556b1254ca35692d6f7b6c04
║  1223882ae3db183130362d19ed5fbf3cc122419bc8a2f6eac79a4f6b2ffe125b245d68bb87cc55969f36c882f5ebb50cea92f8db0ba0e46234d9aa545fd4f18c
║  5b1fd847d86995c76691dfbac68c337f97c82029640e3e41985c33adc092755c62147fb481ce6309edbfbf8d4ce1e4bca3056ae0c5ee1d2a9f6bbe9aa090ea56
║  91fa62af69d6d6bc8e554f2604424114bb136c01b9250b9dbe4bc3a4e15f8f32085e2c6cf5dcae14089869aadad90d851c209f630cc73974e55cf3a1f7d7022d
║  77ed95ff6963e8b02356898429edace0f0ac0345c6b49e9af5500113d2d48a875e9fbf49cc1e8e31c0dccb97c121d70282ee0e0fdc72cd339e527c5d1b12ec64
║  c5651cb69c4609c7857ef9e117604fa0ca78fb734e25d26bdc740e8d6b6f48d2369c854eae84685a83ce9cba362e088898fcd462d1177f0a4367e0fa105a3fa5
║  38a7fec98d0524c0bee375da7e9e3bc22190ebfd9ee0081605bd5cedf9749cedaad0819cdc7900ba6d55e5db0716c0bf61cd54c1c2e3f332f1084e173e13d0cf
║  574150a438214bc91bfdad2db5d177a28d6f82b072168c82db0b36ac7a006d2f0643906820303d694963e25eb0b2a5c4c7de3b071d3413aa29d58860c4296f4a
║  75ec005c58c9a99fda3363e55a6af9cbea3ed192093e443f1d220f6a8a6216439dfa81510a9be40e19aad8aa0466e09372318cf930f5a27ccb686f47fce1526a
║  a031a313d7177c83ed4bd16a21a8a92094ce5a4aade5d2c6dd361c81ea49abafe6b8d28bc3e952b7c435ad0180152891a64943e1d95c8a7b43dd73837f578162
║  723cbcf52716db416c3cb30c670112e110522da238b6a3ba8269bdf01d8debf5d5b3141a9e1c3539da58be0a7493691262c7b768614e1a779ba4f591a6b64b51
║  b0c063887d9f7cf561e3500c9d2971a836a7745421e12fedea3a138b1d8c0fb9533f95c083676477e5bc39fd0f23d247dde8103d932786a27e1aeff06c6fb65e
║  0859a5345050b531b017ab0ce88ea1c09c787d133855b0d30709872764b905a2f2263efa16887011ce7d80b3dd99c4c40d097a1ba25d1ebfa8a135a8c3b6d48b
║  88f39945f96bc7530473d7adeece8b96523afd354a0de126fad2695025915ab451ba9802811c59ef0cafd16d514ae3f749165bea81b53f4c1d14cb616934e647
║  85e6499e3b0122db90a262cae8cb8223dcca161e044e83627b89d8aef2d5293596a77f7449acb65d8ec4dde2f3450c9a007614661862df2625487cc78655663a
║  335e5f928c77f8ee2d12c0e44175896bea198c5b132f881acb4d0e7992127448dcb283fe98950c93672bc856bfb01801dfd46377bb1163d98a716e0315f9f4d5
║  a92c7a5007ec0cfa92afe9e20f7a1b5d00ae135d6bda7075ac04ed0ad1c5e5d6c8b13f7d400042a0c9e43e09e1a97dda1e08ee4168d9feb616b2e9069a84de32
║  94e8981ced062e2f5c60a3a85838a95b51abff2e09eb3840b6f9fa8b5fd6c8da4f7974cc7a414c9adf07e9bb8c6cedcc33938d549c4cefff9978f0e324ec6a6f
║  741b837ff367c6840ebadb7c08e1fb82aeb4b60950984e8f9916bb746c84ff4870ff9aad4849d64039e1f61784173de53e9e9ba6728b1f7718c18ef3511bac4f
║  a6de2d9e9608d48e6323efef95f477e551a245ee08188ee9dd9467a9126707d42204be65cba2a6a40927d3eeb677bb0d1d29b608116cfe57f3a52ed1efefe6a1
║  ffd6fca2a890c7bd7e452920bdf296c9250e1f87429997f16a8033780388e6af86bf946b129f09636431287e784b34576d1a542bffd4142299e270cbb91e4a00
║  b1c22916e301cfb8fa2d990e118b52b2cc0b0f3b894997fcf9c68a2bd6c1a60624c42d8c12d64a66be942cdcb5352558769cd4da834509657e8e8c2c837a5be9
║  c573d73fc247a51e9a8d8c9cabb0233ea365e6785176b64e0555de8ff13f8de40a6f3af1e1a9885270914a7cab90e860b6532dfca08075b6e92b740515d4a8ce
║  e596711e804c0a8f17cc158b02f77d8fc990d2c9a4beb4535471619a9f6e54e525ad1ba244ec6eb6e10bfbcf6d84ab5ee56b17cdcdd248b329a2d1a15a553f83
║  a72d90ebdc91a3db79073efdadbb25bc044898b0692c857579e07d2a4d33b821a74b21e6799a43e077bbd7bcdbc7f8c48454274ea3e79296ce4a5cd4fca14f8d
║  cb8226368a2d5e16e912e7884d32d3ac016ef24a63f0233d04c8beba7ec054ce6235767cfd25794953b222b6c44bcdf0e79b869d4b9e2558c56209aff020479c
║  eb2ab39c01b993f3e9e96f92591fc462e24b8dc94215047751d1e3c6ed5da9537ed0cda1df4882f8ea170870ba57ab813675b19002391521d4e33e93fe2ada79
║  eefc8e712b4ea94aafa79abaac827fd4836d455d9d8ced36c37046e1002381733c7edd8d9e510dabba208bc9837792bf2bd2a0ea84337c72de7de0eacf772feb
║  a3c4528ef71e3f34126e083aa6ee0f42dd36428dcba55a4e1b96fb99a350a38a0999c09c53825641a8e1f23f5b9559e91f7335462cfebe9d218b4950fc6931e2
║  cc9d194ff07fa4ce9e4ebc9c73d10f4d919be41e502165c672cca5c53db563728e8b31397ea06235448496b4ed7e757b7ba573d7030f01d6c1b5bbe6a4747e6c
║  6c052c24fe2cfa976b3e2361185541e6fc15e108d69e845abda96bfb86f1ec78bab60ce9c2dbab6ec8c78be744ba87b7f34e10f3536658cb121ed3e4d64aebf6
║  e9ce581b42775f181861f185ca1b9acb1b45a0a50731901aa6f1d9f0498b17787611190dcfab296a308788aeb2ca3d06df53306d85b91a3b83238cb4d046b9b0
║  d3e749e4c1975c63ae0a366ae34c757c3b5e90ba38536b40a385e38f012dd86ec51acdfb4b6982bf01a975a209d846c97478556565ebc8df78f586c9d756dbb7
║  aef74d4856fd3dd07f5ec1dfeae83b73c004244caa64c3dc62c9ed8171a20baa7915bb57f82f23ce7b69a26de205417b3de01979654f9a490605e3afc8b2a97f
║  c6674945f119ef518c121799c93c5558bc1c347f2236e7d0c466a49ab0b8fea88b7ef4ef1b79c11e5346efeae3d0a88d301b5f4c693fc4841845a4949a1e390a
║  2508e4f94594f7a8cfc4f1704945b595a0948e055f9a2d390530f1baa46561af0c59022bea16319d00ad6fcbeb2e3babc592a0020792e44dada6effb955e9f64
║  04ace9d478e8a82480fc57bed72840fb6fa9bae0c506758c6ed65da0f5bdfa447928486023d52120ac497ccbc98013c0def350a6a1a8250956dcad36e7d7f5d2
║  0f191b2bb3b71966c0d1c680d414747f30c937237625f6c99142965168f7002ce33b1fab1a14e24af6bbb4ab51543361d059677993f62d7a61414a301a2b5991
║  93d77ff710f1de09e2f8341757509054831944532ef5793989177c197a10f90cfc80617cc86da124e4435a8f345afed29690f7d865652b5a6ea4918d151fbc11
║  4ed8d2540552fa6809d091c58b3b79ec95f3e7e4ef7915d95756621fa95e7ac7f63c41c6392b6e15d4337fcbfe1b430cf9bcc23701776be715817cf4860ff3a1
║  0f7efaeebf5a7d71f44a44ae93a60ec3ee6089e3431cee5c7c19361089a1038283bfa8b9420585ae9ae407da51de4b21ec29a7b788ce0e2f189af5af8d613d85
║  dc29087c8cf3b4dcf79a8b67566bea1c74d038036d7eea20d211f5483bb7cfe472246e107eda801b351c30da69437bdbe080474dcb027425f7b3b8149a725e15
║  212b2550ad9c139a3326b754f12c45106c33f22fb3d6497ae51e0615277aa39015a0041ec505b2036a097f1a09dd4cb1b079e94b5bd778e251c3eb47fb8b54c6
║  a60efe14d20a883743b6b5d460dc6fb48e603ec5f207fe43279cdef5120a5fce878f824ce16f03ba51a29b992bb424008c66f523657c6982aa7020b8eac89fc2
║  70078ec091194e4ca4a7d31a4d87acbab1f58cfab24259306ece2509bf20d5d0904acb4cae13eff207528cad37932be4754e7e023815792cceec69c57a1fa7dd
║  eabd7c3d576aea712c52f4a0280088b79b34f34e56e3feebbf101eb094f56fac48d8bef50122c39191236c76251a9548a83e4f77256ccdbc72dd2ec1f879ce51
║  069ddccaeeecf0684da7a0ab7b953ce70018e9a1fedd04b3fdc9592f0d29bd0489d7b6c6e2ca01476e5ac7a65e55fe5a0a648f3907d79370db7b9353d20e9637
║  a8f077694e1907599fd53b0b6c1d0119e27086db63d6a4d58f3426db11e8774047374fd0ba045ecd32e0998db16d57a696edfa5f4bc1040fe022d377a22b5841
║  aef80a294605e7e816b12dc1ffc7fddf714d62d43aeb33fc9dea73d7baacab1629521a2d12628a1e4e65fcfdcd80d5800bf3fcc4447ce887090f00c08bbf0568
║  196f5556b3fd1f3962c28f751b58c734479731695bdce96f9bacfe0839e13f1dba8bc9829a0ad3d33f3d19840fa7821127ac224ac63a7d311da236d11fbe5fe9
║  7dacea8cfe4a33fd17300d116ab3dd96f1d623abc4a388cd32a8b126ac1e830aac8c792ba2ee7897d64a68c0919642f660515ce9d498f3056a3400bb4bea1e6b
║  2342bd351a1c0d579accdb1eb7fd39ede76105c2cf536f539daa9e13932c9bfc150cf29298745118e269456c86fd16e272783eafc0204157be644813f83be6d0
║  c5b66c1f58187503bc13b036cb0b57bdf2e52f41dca7ad07de318934af4edb015b03d1e42446d547cb4ba2f5ba5b105e6bb13ef436229e42e26184abba834641
║  323024a0222b75691f4d2194e89c4f09224317bb2701eca428603fe4abb7fb3f7ab4e52c26570320273f9bffade3f9ac624dacd669e3c4a95097df7f7ac18e35
║  d46fcf7a4827125a83bb95b1f260c33c2ad1c48c31beb910c9d7971f415303fbef6a41f3ba65b6bc2daa9738d05cad5170adcd08fa2a1cfabbad7010f7877b86
║  1e672750cae2e24f93b11f752f219c1369a6635d4586dd66bbaef23402f6a74a0451c6d744a50de8f7bf77567081ba1cf0a5b0eeb58ea49790c2fdae85046640
║  e1f1c0723b818792f58d95e7869da11b6f911c7075843511378902d8170c2228f3e56e26aba267d1a43c7b3a88cdd00b354bba22312ca44a82075a70b1563754
║  423e1fa5b7d31100d5a489a62d1e4742e70d35bb3e15779841cf0a772d46f32fc92bea000fb6f5433273e9115ece24bf902b1a9b5c4acf9795751e665cde749d
║  ee9704d933414b58f519564e2c04b2f419b8cacf4c1ff0f1057bf9cda09bc7f239e95c8fddbfa24f27f68f79848f7ff1978f3cbbac045bd69363f5e89bdff324
║  dfa21996652763a98669f4e5bb97b17171b1ea68d0d25835d744c1a6fb1247a006444a934a674060ba8f8948747787f1b5a1f615fe96f21206e7f80d3e750b7b
║  f6f5b00781441b3f1b42480341860dd0c03f488746d22f0ca808fcdbe81349d70ebe48b2fd3223b41dd36931fe11655c3ee41b0f62d19aeab78cdcf3b17a1f0c
║  7b95df10f5f3eead36a6799c88243b321ebda4a859ad1ca3b84dbf536813b0f331501ab8a48b1b71fe7d3a0f33bdec046f075e9c4db6341a4358210bc63fa399
║  b855504bc0c7691832dfb1aa8cdd3c0023215282a9c3f6ed7fbd2f486ecafe33e068ff0afc224a26823e330688a0ddb30d213f0adb9a5357126c2f1a0362c548
║  1e3bc908487c53676d07373f3429708001bdf366773780b143ad8c66ea14c1596b5ddeaac8f5a522f50660650a95f8a3bb0efa216ad959e03f3fbfb0a9a44d64
║  c17f45d9b066b2efe3c17a6a89601944357dbc6204041d99923de04b4ce14e80f371610ff45a64340d80bc64f8275a14921a838908e542cff2d44114bed807a4
║  900a97b9f2cc98ead33e308d41067b4229484438f111320d226cf757782ba960ff207a904bce7e68a333068644f249b8d52a91c2123bb7d8531971389972c2d6
║  6bfed3789a6299967ac1f1aab7c567e79ba199b49f5554148b3dc873cbc85a3429aa58f2e908bdb2469170a1fccff3c71e6bd95f4f768e5a12c4011fb2a32279
║  3d67216b518db541e97f26afa484a915be2edb58f870f152487ca03c4e0fe8edc97172e205372c26d2a46777dd01b8ea98ca09fc84d835125889da97e9d2e35b
║  6594c0aabf1e722482c0ee6b673b8ad02ef5f50c4232ac45e0b4d120a630053905d379bb78398fbf4788529869ac983a3d149f65592bad69038a8fb79357099f
║  4ef75e7e205de850a86cbfb5193e978873bca720deb4908bcdddb85d9d51349dbe979c2bb11a32518a88674681a261f19d17b49df6c77cea88b44b4093bdc4ef
║  43575f6b7c848bace005166e6faabdcbd0f8222ca7bf146880f632bec2f2f7393b76808e8fb9bdd0e60d36565f7f95bce505082027717b92aee0000000000000
║  00000000000000000000000912161a1f29313a
╚═══ 1 ═══╝
*)
