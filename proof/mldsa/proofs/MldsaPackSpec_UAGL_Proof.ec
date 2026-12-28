(*
UAGL ─ MldsaPackSpec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* polyt1_pack, polyt0_pack, polyeta_pack, polyz_pack, polyw1_pack and
   polyt1_unpack, polyt0_unpack, polyeta_unpack, polyz_unpack of ML-DSA-87 and
   ML-DSA-65 against FIPS 204.

   packlE       SimpleBitPack and BitPack as a sequence of stream bytes
   unpackE      a value of SimpleBitUnpack and BitUnpack as uval
   *_87, *_65   the procedures equal SimpleBitPack, BitPack, SimpleBitUnpack and
                BitUnpack; memory frame, array bounds, termination            *)
require import AllCore IntDiv List StdOrder BitEncoding RealExp.
(*---*) import IntOrder BS2Int BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaNtt_UAGL_Proof MldsaPoly_UAGL_Proof MldsaRoundPoly_UAGL_Proof.
require import MldsaPack_UAGL_Proof MldsaUnpack_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Lists of bits                                                              *)

lemma ilE x n : 0 < x => 0 <= n => 2 ^ n <= x < 2 ^ (n + 1) => ilog 2 x = n.
proof. by move=> hx hn h; apply ilog_eq. qed.

op packl (d : int) (g : coeff -> int) (p : poly) : W8.t list =
  map W8.bits2w (chunk 8 (flatten (map (fun c => int2bs d (g c)) (Array256.to_list p)))).

lemma nth_i2b d x j : 0 <= j < d => nth false (int2bs d x) j = ibit x j.
proof. by move=> hj; rewrite /int2bs nth_mkseq. qed.

lemma packlE d g p V : 0 < d => (forall i, 0 <= i < 256 => g p.[i] = V i) =>
  packl d g p = mkseq (sby (cst d V)) (32 * d).
proof.
move=> hd hg; rewrite /packl.
have ->: map (fun c => int2bs d (g c)) (Array256.to_list p) = mkseq (fun i => int2bs d (V i)) 256.
+ by rewrite /to_list map_mkseq; apply eq_in_mkseq => i hi; rewrite /(\o) /= hg.
pose L := mkseq (fun i => int2bs d (V i)) 256.
have hL: all (fun s => size s = d) L.
+ by rewrite allP => s /mkseqP [i [_ ->]] /=; rewrite size_int2bs /#.
have hs: size (flatten L) = d * 256.
+ by rewrite (size_flatten_ctt d); [move: hL; rewrite allP | rewrite /L size_mkseq].
have hc: size (flatten L) %/ 8 = 32 * d by rewrite hs /#.
apply (eq_from_nth witness); first by rewrite size_map size_chunk // size_mkseq /#.
move=> j; rewrite size_map size_chunk // hc => hj.
have hj2: 0 <= j < size (chunk 8 (flatten L)) by rewrite size_chunk // hc.
rewrite (nth_map []) // JWordList.nth_chunk 1..3:/# nth_mkseq //=; apply W8.wordP => b hb.
rewrite W8.get_bits2w // /sby W8.initiE //= nth_take 1,2:/# nth_drop 1,2:/#.
by rewrite (nth_flatten false d) // /L nth_mkseq 1:/# /= nth_i2b 1:/#.
qed.

lemma nth_b2b (f : int -> W8.t) N i : 0 <= i < 8 * N =>
  nth false (flatten (map W8.w2bits (mkseq f N))) i = bbit f i.
proof.
move=> hi; rewrite (nth_flatten false 8).
+ by rewrite allP => x /mapP [w [_ ->]].
by rewrite (nth_map W8.zero) 1:size_mkseq 1:/# W8.get_w2bits nth_mkseq /#.
qed.

lemma size_b2b (f : int -> W8.t) N : 0 <= N => size (flatten (map W8.w2bits (mkseq f N))) = 8 * N.
proof.
move=> hN; rewrite (size_flatten_ctt 8) 2:size_map 2:size_mkseq 2:/#.
by move=> x /mapP [w [_ ->]].
qed.

lemma unpackE (f : int -> W8.t) N d i (F : int -> coeff) : 0 < d => 0 <= i => d * i + d <= 8 * N =>
  nth witness (map (fun co => F (bs2int co)) (chunk d (flatten (map W8.w2bits (mkseq f N))))) i
  = F (uval f d i).
proof.
move=> hd hi hN; have hs := size_b2b f N _; 1: smt().
have hc: i < size (chunk d (flatten (map W8.w2bits (mkseq f N)))).
+ by rewrite size_chunk // hs; smt(leq_div2r mulzK).
rewrite (nth_map []) 1:/# /=; congr; rewrite /uval; congr.
rewrite JWordList.nth_chunk // 1:hs //.
apply (eq_from_nth false); first by rewrite size_mkseq size_take 1:/# size_drop 1:/# hs /#.
move=> j; rewrite size_take 1:/# size_drop 1:/# hs => hj.
have hj' : 0 <= j < d by smt().
by rewrite nth_take 1,2:/# nth_drop 1,2:/# nth_mkseq //= nth_b2b /#.
qed.

(* ------------------------------------------------------------------------- *)
(* The arrays in memory                                                       *)

lemma vc_at m a i : 0 <= i < 256 => W32.to_sint (coefs_at m a).[i] = vc m a i.
proof. by move=> hi; rewrite /vc cf_coefs. qed.

(* the values packed for a polynomial p represented at a                      *)
lemma reps_u m a p hi : reps (coefs_at m a) p 0 hi => hi < q =>
  forall i, 0 <= i < 256 => asint p.[i] = vc m a i /\ 0 <= vc m a i <= hi.
proof.
move=> [<- hb] hq i hi0; have := hb i hi0; rewrite vc_at // => h; split => //.
by rewrite lifts_wpolyE // vc_at // incoeffK pmod_small /#.
qed.

lemma reps_s m a p lo hi : reps (coefs_at m a) p lo hi => -4190208 <= lo => hi <= 4190208 =>
  forall i, 0 <= i < 256 => crepr p.[i] = vc m a i /\ lo <= vc m a i <= hi.
proof.
move=> [<- hb] h1 h2 i hi0; have := hb i hi0; rewrite vc_at // => h; split => //.
by rewrite lifts_wpolyE // vc_at // incoeffK_centered /#.
qed.

lemma reps_of m a (F : int -> int) (p : poly) lo hi :
  (forall k, 0 <= k < 256 => vc m a k = F k) => (forall k, 0 <= k < 256 => p.[k] = incoeff (F k)) =>
  (forall k, lo <= F k <= hi) => reps (coefs_at m a) p lo hi.
proof.
move=> hv hp hF; split; last by move=> i hi0; rewrite vc_at // hv //; apply hF.
by apply Array256.ext_eq => i hi0; rewrite lifts_wpolyE // vc_at // hv // hp.
qed.

(* ------------------------------------------------------------------------- *)
(* SimpleBitPack, BitPack and their inverses as functions of the array        *)

lemma t1P_87 m a p : reps (coefs_at m a) p 0 1023 =>
  vrng 10 (vc m a) /\ mkseq (sby (cst 10 (vc m a))) 320 = MLDSA87.SimpleBitPack p 1023.
proof.
move=> h; have hr := reps_u _ _ _ _ h _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /= /#.
rewrite /MLDSA87.SimpleBitPack /= ?(ilE 1023 9) // => {h}.
have /= <- // := packlE 10 (fun c => asint c) p (vc m a) _ _ => //.
by move=> i hi /=; have := hr i hi; smt().
qed.

lemma t1U_87 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = uval (bat m a) 10 k) =>
  reps (coefs_at m' r) (MLDSA87.SimpleBitUnpack (bytes m a 320) 1023) 0 1023.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; have /= := uval_rng (bat m a) 10 k _ => // /#.
move=> k hk; rewrite /MLDSA87.SimpleBitUnpack /= ?(ilE 1023 9) // initiE //=.
by apply (unpackE (bat m a) 320 10 k (fun x => incoeff x)); smt().
qed.

lemma t0P_87 m a p : reps (coefs_at m a) p (-4095) 4096 =>
  vrng 13 (bv 4096 (vc m a)) /\ mkseq (sby (cst 13 (bv 4096 (vc m a)))) 416 = MLDSA87.BitPack p 4095 4096.
proof.
move=> h; have hr := reps_s _ _ _ _ _ h _ _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /bv /= /#.
rewrite /MLDSA87.BitPack /= ?(ilE 8191 12) // => {h}.
have /= <- // := packlE 13 (fun c => 4096 - crepr c) p (bv 4096 (vc m a)) _ _ => //.
by move=> i hi /=; have := hr i hi; rewrite /bv /#.
qed.

lemma t0U_87 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = bv 4096 (uval (bat m a) 13) k) =>
  reps (coefs_at m' r) (MLDSA87.BitUnpack (bytes m a 416) 4095 4096) (-4095) 4096.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; rewrite /bv; have /= := uval_rng (bat m a) 13 k _ => // /#.
move=> k hk; rewrite /MLDSA87.BitUnpack /= ?(ilE 8191 12) // initiE //=.
by apply (unpackE (bat m a) 416 13 k (fun x => incoeff (4096 - x))); smt().
qed.

lemma etaP_87 m a p : reps (coefs_at m a) p (-2) 2 =>
  vrng 3 (bv 2 (vc m a)) /\ mkseq (sby (cst 3 (bv 2 (vc m a)))) 96 = MLDSA87.BitPack p Params87.Eta Params87.Eta.
proof.
move=> h; have hr := reps_s _ _ _ _ _ h _ _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /bv /= /#.
rewrite /MLDSA87.BitPack /= ?(ilE 4 2) // => {h}.
have /= <- // := packlE 3 (fun c => 2 - crepr c) p (bv 2 (vc m a)) _ _ => //.
by move=> i hi /=; have := hr i hi; rewrite /bv /#.
qed.

lemma etaU_87 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = bv 2 (uval (bat m a) 3) k) =>
  reps (coefs_at m' r) (MLDSA87.BitUnpack (bytes m a 96) Params87.Eta Params87.Eta) (-5) 2.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; rewrite /bv; have /= := uval_rng (bat m a) 3 k _ => // /#.
move=> k hk; rewrite /MLDSA87.BitUnpack /= ?(ilE 4 2) // initiE //=.
by apply (unpackE (bat m a) 96 3 k (fun x => incoeff (2 - x))); smt().
qed.

lemma zP_87 m a p : reps (coefs_at m a) p (-524287) 524288 =>
  vrng 20 (bv 524288 (vc m a)) /\ mkseq (sby (cst 20 (bv 524288 (vc m a)))) 640 = MLDSA87.BitPack p (Params87.gamma1 - 1) Params87.gamma1.
proof.
move=> h; have hr := reps_s _ _ _ _ _ h _ _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /bv /= /#.
rewrite /MLDSA87.BitPack /= ?(ilE 1048575 19) // => {h}.
have /= <- // := packlE 20 (fun c => 524288 - crepr c) p (bv 524288 (vc m a)) _ _ => //.
by move=> i hi /=; have := hr i hi; rewrite /bv /#.
qed.

lemma zU_87 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = bv 524288 (uval (bat m a) 20) k) =>
  reps (coefs_at m' r) (MLDSA87.BitUnpack (bytes m a 640) (Params87.gamma1 - 1) Params87.gamma1) (-524287) 524288.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; rewrite /bv; have /= := uval_rng (bat m a) 20 k _ => // /#.
move=> k hk; rewrite /MLDSA87.BitUnpack /= ?(ilE 1048575 19) // initiE //=.
by apply (unpackE (bat m a) 640 20 k (fun x => incoeff (524288 - x))); smt().
qed.

lemma w1P_87 m a p : reps (coefs_at m a) p 0 15 =>
  vrng 4 (vc m a) /\ mkseq (sby (cst 4 (vc m a))) 128 = MLDSA87.SimpleBitPack p ((q - 1) %/ (2 * Params87.gamma2) - 1).
proof.
move=> h; have hr := reps_u _ _ _ _ h _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /= /#.
rewrite /MLDSA87.SimpleBitPack /= ?(ilE 15 3) // => {h}.
have /= <- // := packlE 4 (fun c => asint c) p (vc m a) _ _ => //.
by move=> i hi /=; have := hr i hi; smt().
qed.

lemma t1P_65 m a p : reps (coefs_at m a) p 0 1023 =>
  vrng 10 (vc m a) /\ mkseq (sby (cst 10 (vc m a))) 320 = MLDSA65.SimpleBitPack p 1023.
proof.
move=> h; have hr := reps_u _ _ _ _ h _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /= /#.
rewrite /MLDSA65.SimpleBitPack /= ?(ilE 1023 9) // => {h}.
have /= <- // := packlE 10 (fun c => asint c) p (vc m a) _ _ => //.
by move=> i hi /=; have := hr i hi; smt().
qed.

lemma t1U_65 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = uval (bat m a) 10 k) =>
  reps (coefs_at m' r) (MLDSA65.SimpleBitUnpack (bytes m a 320) 1023) 0 1023.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; have /= := uval_rng (bat m a) 10 k _ => // /#.
move=> k hk; rewrite /MLDSA65.SimpleBitUnpack /= ?(ilE 1023 9) // initiE //=.
by apply (unpackE (bat m a) 320 10 k (fun x => incoeff x)); smt().
qed.

lemma t0P_65 m a p : reps (coefs_at m a) p (-4095) 4096 =>
  vrng 13 (bv 4096 (vc m a)) /\ mkseq (sby (cst 13 (bv 4096 (vc m a)))) 416 = MLDSA65.BitPack p 4095 4096.
proof.
move=> h; have hr := reps_s _ _ _ _ _ h _ _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /bv /= /#.
rewrite /MLDSA65.BitPack /= ?(ilE 8191 12) // => {h}.
have /= <- // := packlE 13 (fun c => 4096 - crepr c) p (bv 4096 (vc m a)) _ _ => //.
by move=> i hi /=; have := hr i hi; rewrite /bv /#.
qed.

lemma t0U_65 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = bv 4096 (uval (bat m a) 13) k) =>
  reps (coefs_at m' r) (MLDSA65.BitUnpack (bytes m a 416) 4095 4096) (-4095) 4096.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; rewrite /bv; have /= := uval_rng (bat m a) 13 k _ => // /#.
move=> k hk; rewrite /MLDSA65.BitUnpack /= ?(ilE 8191 12) // initiE //=.
by apply (unpackE (bat m a) 416 13 k (fun x => incoeff (4096 - x))); smt().
qed.

lemma etaP_65 m a p : reps (coefs_at m a) p (-4) 4 =>
  vrng 4 (bv 4 (vc m a)) /\ mkseq (sby (cst 4 (bv 4 (vc m a)))) 128 = MLDSA65.BitPack p Params65.Eta Params65.Eta.
proof.
move=> h; have hr := reps_s _ _ _ _ _ h _ _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /bv /= /#.
rewrite /MLDSA65.BitPack /= ?(ilE 8 3) // => {h}.
have /= <- // := packlE 4 (fun c => 4 - crepr c) p (bv 4 (vc m a)) _ _ => //.
by move=> i hi /=; have := hr i hi; rewrite /bv /#.
qed.

lemma etaU_65 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = bv 4 (uval (bat m a) 4) k) =>
  reps (coefs_at m' r) (MLDSA65.BitUnpack (bytes m a 128) Params65.Eta Params65.Eta) (-11) 4.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; rewrite /bv; have /= := uval_rng (bat m a) 4 k _ => // /#.
move=> k hk; rewrite /MLDSA65.BitUnpack /= ?(ilE 8 3) // initiE //=.
by apply (unpackE (bat m a) 128 4 k (fun x => incoeff (4 - x))); smt().
qed.

lemma zP_65 m a p : reps (coefs_at m a) p (-524287) 524288 =>
  vrng 20 (bv 524288 (vc m a)) /\ mkseq (sby (cst 20 (bv 524288 (vc m a)))) 640 = MLDSA65.BitPack p (Params65.gamma1 - 1) Params65.gamma1.
proof.
move=> h; have hr := reps_s _ _ _ _ _ h _ _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /bv /= /#.
rewrite /MLDSA65.BitPack /= ?(ilE 1048575 19) // => {h}.
have /= <- // := packlE 20 (fun c => 524288 - crepr c) p (bv 524288 (vc m a)) _ _ => //.
by move=> i hi /=; have := hr i hi; rewrite /bv /#.
qed.

lemma zU_65 m m' a r : (forall k, 0 <= k < 256 => vc m' r k = bv 524288 (uval (bat m a) 20) k) =>
  reps (coefs_at m' r) (MLDSA65.BitUnpack (bytes m a 640) (Params65.gamma1 - 1) Params65.gamma1) (-524287) 524288.
proof.
move=> h; apply (reps_of _ _ _ _ _ _ h); last by move=> k; rewrite /bv; have /= := uval_rng (bat m a) 20 k _ => // /#.
move=> k hk; rewrite /MLDSA65.BitUnpack /= ?(ilE 1048575 19) // initiE //=.
by apply (unpackE (bat m a) 640 20 k (fun x => incoeff (524288 - x))); smt().
qed.

lemma w1P_65 m a p : reps (coefs_at m a) p 0 15 =>
  vrng 4 (vc m a) /\ mkseq (sby (cst 4 (vc m a))) 128 = MLDSA65.SimpleBitPack p ((q - 1) %/ (2 * Params65.gamma2) - 1).
proof.
move=> h; have hr := reps_u _ _ _ _ h _ => //; split.
+ by move=> k hk; have := hr k hk; rewrite /= /#.
rewrite /MLDSA65.SimpleBitPack /= ?(ilE 15 3) // => {h}.
have /= <- // := packlE 4 (fun c => asint c) p (vc m a) _ _ => //.
by move=> i hi /=; have := hr i hi; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Termination                                                                *)

lemma lt_step (i : W64.t) (c : int) : 0 <= c <= 256 => u_lt i (W64.of_int c) =>
  to_sint (u_add i W64.one) = to_sint i + 1 /\ to_sint i < c.
proof.
move=> hc h; have hs := sadd1 _ _ h; split; first by exact hs.
by move: h; rewrite /u_lt (sint_small c) //; smt().
qed.

lemma polyt1_pack_ll : islossless UMldsa87.f_polyt1_pack.
proof.
proc; while true (64 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 64) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyt0_pack_ll : islossless UMldsa87.f_polyt0_pack.
proof.
proc; while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyeta_pack_ll : islossless UMldsa87.f_polyeta_pack.
proof.
proc; while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyz_pack_ll : islossless UMldsa87.f_polyz_pack.
proof.
proc; while true (128 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 128) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyw1_pack_ll : islossless UMldsa87.f_polyw1_pack.
proof.
proc; while true (128 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 128) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyt1_unpack_ll : islossless UMldsa87.f_polyt1_unpack.
proof.
proc; while true (64 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 64) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyt0_unpack_ll : islossless UMldsa87.f_polyt0_unpack.
proof.
proc; while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyeta_unpack_ll : islossless UMldsa87.f_polyeta_unpack.
proof.
proc; while true (32 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 32) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyz_unpack_ll : islossless UMldsa87.f_polyz_unpack.
proof.
proc; while true (128 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 128) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyeta_pack_65_ll : islossless UMldsa65.f_mldsa65_polyeta_pack.
proof.
proc; while true (128 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 128) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

lemma polyeta_unpack_65_ll : islossless UMldsa65.f_mldsa65_polyeta_unpack.
proof.
proc; while true (128 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 128) // /#.
by move=> z; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The procedures of ML-DSA-65 that have the text of ML-DSA-87                *)

equiv polyt1_pack_eq : UMldsa65.f_mldsa65_polyt1_pack ~ UMldsa87.f_polyt1_pack :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv polyt0_pack_eq : UMldsa65.f_mldsa65_polyt0_pack ~ UMldsa87.f_polyt0_pack :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv polyz_pack_eq : UMldsa65.f_mldsa65_polyz_pack ~ UMldsa87.f_polyz_pack :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv polyw1_pack_eq : UMldsa65.f_mldsa65_polyw1_pack ~ UMldsa87.f_polyw1_pack :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv polyt1_unpack_eq : UMldsa65.f_mldsa65_polyt1_unpack ~ UMldsa87.f_polyt1_unpack :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv polyt0_unpack_eq : UMldsa65.f_mldsa65_polyt0_unpack ~ UMldsa87.f_polyt0_unpack :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv polyz_unpack_eq : UMldsa65.f_mldsa65_polyz_unpack ~ UMldsa87.f_polyz_unpack :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

hoare polyt1_pack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
    vrng 10 (vc _m (to_uint _a)) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 320 = mkseq (sby (cst 10 (vc _m (to_uint _a)))) 320 /\
        frameN _m Glob.mem (to_uint _r) 320 /\ UGhost.safe.
proof.
conseq polyt1_pack_eq (polyt1_pack_h _r _a _m) => // &1 H.
by exists Glob.mem{1} UGhost.safe{1} (v_r{1}, v_a{1}); split; [smt() | exact H].
qed.

hoare polyt0_pack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt0_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
    vrng 13 (bv 4096 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 416 = mkseq (sby (cst 13 (bv 4096 (vc _m (to_uint _a))))) 416 /\
        frameN _m Glob.mem (to_uint _r) 416 /\ UGhost.safe.
proof.
conseq polyt0_pack_eq (polyt0_pack_h _r _a _m) => // &1 H.
by exists Glob.mem{1} UGhost.safe{1} (v_r{1}, v_a{1}); split; [smt() | exact H].
qed.

hoare polyz_pack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyz_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 640 (to_uint _a) 1024 /\
    vrng 20 (bv 524288 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 640 = mkseq (sby (cst 20 (bv 524288 (vc _m (to_uint _a))))) 640 /\
        frameN _m Glob.mem (to_uint _r) 640 /\ UGhost.safe.
proof.
conseq polyz_pack_eq (polyz_pack_h _r _a _m) => // &1 H.
by exists Glob.mem{1} UGhost.safe{1} (v_r{1}, v_a{1}); split; [smt() | exact H].
qed.

hoare polyw1_pack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyw1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
    vrng 4 (vc _m (to_uint _a)) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 128 = mkseq (sby (cst 4 (vc _m (to_uint _a)))) 128 /\
        frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe.
proof.
conseq polyw1_pack_eq (polyw1_pack_h _r _a _m) => // &1 H.
by exists Glob.mem{1} UGhost.safe{1} (v_r{1}, v_a{1}); split; [smt() | exact H].
qed.

hoare polyt1_unpack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt1_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (uval (bat _m (to_uint _a)) 10) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq polyt1_unpack_eq (polyt1_unpack_h _r _a _m) => // &1 H.
by exists Glob.mem{1} UGhost.safe{1} (v_r{1}, v_a{1}); split; [smt() | exact H].
qed.

hoare polyt0_unpack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt0_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 4096 (uval (bat _m (to_uint _a)) 13)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq polyt0_unpack_eq (polyt0_unpack_h _r _a _m) => // &1 H.
by exists Glob.mem{1} UGhost.safe{1} (v_r{1}, v_a{1}); split; [smt() | exact H].
qed.

hoare polyz_unpack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyz_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 640 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 524288 (uval (bat _m (to_uint _a)) 20)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq polyz_unpack_eq (polyz_unpack_h _r _a _m) => // &1 H.
by exists Glob.mem{1} UGhost.safe{1} (v_r{1}, v_a{1}); split; [smt() | exact H].
qed.

lemma polyt1_pack_65_ll : islossless UMldsa65.f_mldsa65_polyt1_pack.
proof. by conseq polyt1_pack_eq polyt1_pack_ll => // /#. qed.

lemma polyt0_pack_65_ll : islossless UMldsa65.f_mldsa65_polyt0_pack.
proof. by conseq polyt0_pack_eq polyt0_pack_ll => // /#. qed.

lemma polyz_pack_65_ll : islossless UMldsa65.f_mldsa65_polyz_pack.
proof. by conseq polyz_pack_eq polyz_pack_ll => // /#. qed.

lemma polyw1_pack_65_ll : islossless UMldsa65.f_mldsa65_polyw1_pack.
proof. by conseq polyw1_pack_eq polyw1_pack_ll => // /#. qed.

lemma polyt1_unpack_65_ll : islossless UMldsa65.f_mldsa65_polyt1_unpack.
proof. by conseq polyt1_unpack_eq polyt1_unpack_ll => // /#. qed.

lemma polyt0_unpack_65_ll : islossless UMldsa65.f_mldsa65_polyt0_unpack.
proof. by conseq polyt0_unpack_eq polyt0_unpack_ll => // /#. qed.

lemma polyz_unpack_65_ll : islossless UMldsa65.f_mldsa65_polyz_unpack.
proof. by conseq polyz_unpack_eq polyz_unpack_ll => // /#. qed.

(* ------------------------------------------------------------------------- *)
(* FIPS 204                                                                   *)

phoare polyt1_pack_87 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa87.f_polyt1_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p 0 1023 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 320 = MLDSA87.SimpleBitPack _p 1023 /\
      frameN _m Glob.mem (to_uint _r) 320 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt1_pack_ll (polyt1_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t1P_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t1P_87 _ _ _ hp.
qed.

phoare polyt0_pack_87 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa87.f_polyt0_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p (-4095) 4096 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 416 = MLDSA87.BitPack _p 4095 4096 /\
      frameN _m Glob.mem (to_uint _r) 416 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt0_pack_ll (polyt0_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t0P_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t0P_87 _ _ _ hp.
qed.

phoare polyeta_pack_87 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa87.f_polyeta_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 96 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p (-2) 2 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 96 = MLDSA87.BitPack _p Params87.Eta Params87.Eta /\
      frameN _m Glob.mem (to_uint _r) 96 /\ UGhost.safe ] = 1%r.
proof.
conseq polyeta_pack_ll (polyeta_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := etaP_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := etaP_87 _ _ _ hp.
qed.

phoare polyz_pack_87 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa87.f_polyz_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 640 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p (-524287) 524288 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 640 = MLDSA87.BitPack _p (Params87.gamma1 - 1) Params87.gamma1 /\
      frameN _m Glob.mem (to_uint _r) 640 /\ UGhost.safe ] = 1%r.
proof.
conseq polyz_pack_ll (polyz_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := zP_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := zP_87 _ _ _ hp.
qed.

phoare polyw1_pack_87 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa87.f_polyw1_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p 0 15 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 128 = MLDSA87.SimpleBitPack _p ((q - 1) %/ (2 * Params87.gamma2) - 1) /\
      frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe ] = 1%r.
proof.
conseq polyw1_pack_ll (polyw1_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := w1P_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := w1P_87 _ _ _ hp.
qed.

phoare polyt1_unpack_87 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyt1_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA87.SimpleBitUnpack (bytes _m (to_uint _a) 320) 1023) 0 1023 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt1_unpack_ll (polyt1_unpack_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (t1U_87 _ _ _ _ h1).
qed.

phoare polyt0_unpack_87 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyt0_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA87.BitUnpack (bytes _m (to_uint _a) 416) 4095 4096) (-4095) 4096 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt0_unpack_ll (polyt0_unpack_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (t0U_87 _ _ _ _ h1).
qed.

phoare polyeta_unpack_87 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyeta_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 96 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA87.BitUnpack (bytes _m (to_uint _a) 96) Params87.Eta Params87.Eta) (-5) 2 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyeta_unpack_ll (polyeta_unpack_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (etaU_87 _ _ _ _ h1).
qed.

phoare polyz_unpack_87 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyz_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 640 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA87.BitUnpack (bytes _m (to_uint _a) 640) (Params87.gamma1 - 1) Params87.gamma1) (-524287) 524288 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyz_unpack_ll (polyz_unpack_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (zU_87 _ _ _ _ h1).
qed.

phoare polyt1_pack_65 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa65.f_mldsa65_polyt1_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p 0 1023 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 320 = MLDSA65.SimpleBitPack _p 1023 /\
      frameN _m Glob.mem (to_uint _r) 320 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt1_pack_65_ll (polyt1_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t1P_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t1P_65 _ _ _ hp.
qed.

phoare polyt0_pack_65 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa65.f_mldsa65_polyt0_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p (-4095) 4096 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 416 = MLDSA65.BitPack _p 4095 4096 /\
      frameN _m Glob.mem (to_uint _r) 416 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt0_pack_65_ll (polyt0_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t0P_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t0P_65 _ _ _ hp.
qed.

phoare polyeta_pack_65 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa65.f_mldsa65_polyeta_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p (-4) 4 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 128 = MLDSA65.BitPack _p Params65.Eta Params65.Eta /\
      frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe ] = 1%r.
proof.
conseq polyeta_pack_65_ll (polyeta_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := etaP_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := etaP_65 _ _ _ hp.
qed.

phoare polyz_pack_65 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa65.f_mldsa65_polyz_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 640 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p (-524287) 524288 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 640 = MLDSA65.BitPack _p (Params65.gamma1 - 1) Params65.gamma1 /\
      frameN _m Glob.mem (to_uint _r) 640 /\ UGhost.safe ] = 1%r.
proof.
conseq polyz_pack_65_ll (polyz_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := zP_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := zP_65 _ _ _ hp.
qed.

phoare polyw1_pack_65 (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  [ UMldsa65.f_mldsa65_polyw1_pack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
      to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
      reps (coefs_at _m (to_uint _a)) _p 0 15 /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 128 = MLDSA65.SimpleBitPack _p ((q - 1) %/ (2 * Params65.gamma2) - 1) /\
      frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe ] = 1%r.
proof.
conseq polyw1_pack_65_ll (polyw1_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := w1P_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := w1P_65 _ _ _ hp.
qed.

phoare polyt1_unpack_65 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyt1_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA65.SimpleBitUnpack (bytes _m (to_uint _a) 320) 1023) 0 1023 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt1_unpack_65_ll (polyt1_unpack_65_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (t1U_65 _ _ _ _ h1).
qed.

phoare polyt0_unpack_65 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyt0_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA65.BitUnpack (bytes _m (to_uint _a) 416) 4095 4096) (-4095) 4096 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyt0_unpack_65_ll (polyt0_unpack_65_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (t0U_65 _ _ _ _ h1).
qed.

phoare polyeta_unpack_65 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyeta_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 128 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA65.BitUnpack (bytes _m (to_uint _a) 128) Params65.Eta Params65.Eta) (-11) 4 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyeta_unpack_65_ll (polyeta_unpack_65_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (etaU_65 _ _ _ _ h1).
qed.

phoare polyz_unpack_65 (_r _a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyz_unpack :
      v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
      to_uint _a + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 640 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem (to_uint _r)) (MLDSA65.BitUnpack (bytes _m (to_uint _a) 640) (Params65.gamma1 - 1) Params65.gamma1) (-524287) 524288 /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyz_unpack_65_ll (polyz_unpack_65_h _r _a _m) => // &hr _ mem safe; split => // -[_ [h1 h2]].
by split => //; split => //; apply (zU_65 _ _ _ _ h1).
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPackSpec_UAGL_Proof.ec ◇
║  kapsam ─ 36031 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c5e0f09a0931afb3ba1232bff9959688565dc49931f9b3dce027f5443be955bd5518872498f2898eee473c44d8b3039be5f718c9f4795d9214480abb3965970e
║
║  353ad9ede29ecd9ce0c351703a84713091d6c13b2cae94be0ba322a757c040c53307ff780365ac9a2c4052458787dd47a4658d054166b1ea2d6167e8500eacf6
║  9c1fa2a17488071d9fc29cfdcd559ffb306e0a13c09346012df7ae7ec06002c072c0a4b2b0e6e2d84b626d3feb86ce4d908f3adc3c083cef70579d7e71d24c43
║  ef8f547b09d35b0b0aef635eb34d73b7861263c3a952026714858ba2b245c79c0b814437bd492ac3de7df0ea69110138b80c3e4b386add135e2ddaff9dc3b485
║  2860a5b14ae8a9096dc5fe6065876c982bb5f9da48ed36bfa1223e8352fd89ff6f4c77d7277761d554388eeb0259cf5f3b4516163bda50fb6ead43b9fff00bde
║  e88d5c537580683a13264cf38809bcbe6b1ac6a83b167ca8a0658db07ee1328dc9db2cee069a77e1da8ecb6ff2d911d87b3b4a95df536beaca726d6ab5a3eae7
║  ecb6fdf7ff376bce908afd209561ea268a551322b7315893ca55c7f0bd33fc331c897c70c168c68420469973c48e4b5cb33a39731aaf0fcca5a1567759159355
║  b0748f5a071915d3790d641d57ac34fc665e50e7d9c7e0bd98b9c1a41926eb3eb158e52b4c53e44172482acc82d65cd427896c04c45e85835998ee9c969c10ae
║  8663fc26cb604edb6ac08befaa088754c68304e9b59dba4279092284e5edbc52d5bce724231fd686f0bc8946b8f568dea9f5e7ba0e1b5f4b1c3ef2e0988feff4
║  051c21795a223fa0aa693afbd55b548615f7335dad2e19ed46a6b2c122011f36001a9f99b5c57cfbf25f36617197047ef37988f0585b702fe02a114d16e8d4d6
║  d515c63c92a12ce53e73e0e2c21d815c02c60252475fd043cbe8bab968a716d09d69de56ee2620fab70ea3bed401fba6493037e1d376f3d80288f04a08890ebe
║  847d9ccc9662213ff34aad398120e7e0f01882c8baea0075ca4fa21f7677704d34f0b55b84eff3c7e39725e0fcdba3ecb053375bb2b16da439ebb5578c2a03f6
║  367b039f4eebb8acdbfb0cb2645d47fad3763117e76288765b7405e7f33f3542020fc68cac5fe229cffb003349482cb2001e7a2563834f2a842293177b30af15
║  992b15f271a87123f5deabeec03aa891f648b6da94fcd8e7f28122885ae636f7296250ed1a26b781188ce710e4bbc27f4df32cce603e98308caebba0f0fa3181
║  e8e1da738517f159cc7e417347e2c3dde72e3f79e996d95c311637dcfe36134a0dfaba8c83998018125348a7e8d510b4cbd07bd40ed6ba29091b69f766880133
║  3b095a61861e76706e39f2e69068730e6715d9a133023912e356b021fc58a73a6cd7e14d1c5124351340fc7a00ffd74026e0e1f16a8b8d17a41dd64160b143b3
║  59394f2b1b4b3e334c1dd44777f86556bb62e71cbb78154879da611c9e3bf0ee00dd6e8e2019f79e328fe3ed350ed2e06ce57d4eef7dc0de8acaed2c7e168912
║  3c0a2548d85c8c5a19be54773d07d91d6334b57cccfbf65c6e657770372e0571f5624068795cd6ead8af5b4b8d47543c036bf0555d266191c743c16fe0caa960
║  dc4d5060edf5c30f715e2df81ca3b2db9d626bcac56a69a1dd495dc12cd3336f80efe84a9b55e9d2b4c0fe8fba529bec16d92eb2a9763d103b91299e66391ebd
║  4a6b2e1c2a73f2c2e89ac772d9ff32c46e58992e386cfdc602226a02cf2aeea40f0562ac2ec452a32453656468e3733cd2c3647d75a3e47629f1156c74ceaa81
║  3640ac6b7ddf609eca017e8a1eee7bc2293cbaa9bf9f33aa9fcae48a9405e60d6617dcbfcbbfa29fb96191055b24b922291fb3a80b759527727ca08bc89dac0e
║  3c273170902caaab41fbcb63dd22dbc8508f585503d1aefd1645e9e08f9acd2c9b84b9dd2c1b0eb168f1dc209d9e1bd94fd5c47e8fc2096f5320e476813368c0
║  c980e9081b0fc07ec86f9f5516abb94736b9489cd6967d75fafb05f751a863feaacf78e9f08ff5476ac8bf68c41595cb78fab957e3d482453b06871cb1d123f1
║  e03bd382e5c3380fdac80d7e541d3bf4393da6ab3a8e3b62d22ee15ea7b7694e2adefffd000c47cb5994cee70d74599ab5fc52e20e8318ce429158f532f9c163
║  4da8498b57102672fa05597841f2f859e6c73be23b156eac536a082be30cc22d5aa5c165d53d9766a868cd59ab443696d8eb733405016b7a78506e636865e400
║  bc4fb39d85b8d5c02874c215261b0e1da79cb36680133ba275dd40d65d1a257a40a7538a3574f5bd2bf2b805988dcb2a95fe2a8c3604e6137f9eb219699c7974
║  44c2ce42d4f7fe7872c53b6a8558f180b1d8b4b671ef3ebaf39077555fa7971ab6a4ed338fd80e8d42e9766b7844e595dbdc0867de98afc413c1fb0572003ef8
║  5543854048072610bc27d0ac946200690ea4f93fa07a15d4f8d991eab457039438f37d1d43fff23b34810097c9fc1f526d859e848ec4c4081b16fc54a0efb51d
║  2e7134ab71cb916deb689243728ccd0197e7037c14e6759ed95530d8e60b34e4a35d1c8273e42e0abf4b1fc0c09ff283521c86d911fad7d2b05f44dd19dcb7d1
║  16aba8a6ac2eecd0a8afa656cd28bb2435ebf35174ac3b1d05b0d1cb30812bee3ae84cd337570b2a243d34adef2212e1a9a853ba26580d933dd12a830d5494f7
║  0903d63a61b5d1036740a54e33af4a3d610ec118c9742de55198b1998d2df52f610d5a6f23246303b6df04b18963ba0c35ad3b8fba6e73d02acf254ff7454d8d
║  e8383256a3b27e2850ea64000ede4bf42f7d431681fb6d989495f7dd64a0568c37d19a0c872bb91af8452bf15e9c51cac81e77bf3470af01e2a0aa29ba0abb71
║  1e2e698406da87ad6a8c44bbac0e744c2061f57f4db372d82eb014abdd82979df16c3e33144f6e2b27bb4f8b83005d820a3e2e841f8e1e55af8ff7cf6e78f7dd
║  4726ffb6a8bdf698ee495ffd9b80c1d35b52b2e52b64a01fce9fc9a59c3d5e0e35c03dd0fb6532feb87e70b7fa02f590daf96bece5ec6ef4467ec8095d2b911e
║  96be0b0a4cfe424c7b428efbdbaca4727af849305187ac4d748b11f5ccf19a3c6b2e05ebc3cb6d27d1298e33e8c5dd87526660c8eadbb0f54b4a7a7efade0cb3
║  091e76e5061e13c8070887c6fc6fe8128f505c7e2384a30151d1eda2f8c6c4d591b58d2799d2095e7f8d82209772d72e3e61844913fc68f148654dc4ee6e2a2a
║  7db653c264155cb59c36334d0df8aa4ab17d54fda4695386760ee6f92744b229c3a73f8c9d90aea75571cbc1bc2486c273508a7a99d22b4b8c3e8b08e64bfcc5
║  7bd253b10db95c1bb495ed41cba8e7f6c5b9ca33db73650389d3e7cddaea1cd0c0eca76bf711d5e061d2440257fe3710fb906ddb5c54ad6ead63870b7becbc53
║  435506a67a7478613b85ce2978a0ee305208557401121f1e33150a043013871a2f1dc80e0fdfead013a10c50711b852b4f0e938542af9e691faed1d69f7c1379
║  64dfe01f45d1efeda179b2550eee3e39269264894a07b0ea8bfd902b91bcf863db7828b6f2544c267634f3ae18d588abad9c29f06fd24e228bd708e951590c6d
║  c975dc61f2b9958b7ff64fb87105408f2e3a32ed30ccc51ce33018c2b0f3e680b53d493e93063c318aa5c6629f32b2daf155a4cc014ef4f18a0b7a1863b9c171
║  a13b17dac2604d0c793ef07ef104b85c74a6c6e605b18573aafce9f36dcc387fcc638f67c89290303010d8581e0d9c1ce46641656c59d8ed23fecf15a62f53cf
║  f3976fb7ca57f16e099c7b83dccd97d9d18003b72d04913e62f311256eb190f95b0cc1810cb61006cf33c7cfa803461410a2b3927e44f043b94f05589c9ae601
║  147dddf5a0d8003a95c07f90f8819ac7e76c9243343460fba6523863ac388c74c74a23a54543d1791b977ac067aa4e751876960a0fd6430be4e90d9f5c109646
║  d8414df2f2aa2ff22b3169063e1f467fd7363d820301b453d803a6acbaa968d852a47b25388f3ff316a63b9462b804208613256dfa295a968b3827f8ec160ab6
║  600b8ddd517719ea6f6828ab390ef47911ae6733548d0dd2a4e9c2472c3d03e6307bc714094b0370afbc47b5f1c07aaefe56dbbf20af34470044f303687473c0
║  1b24ad0000530ed676ae11a16ea4584c49ace999eaf9592c6a82c354b5ec75348fdcffa362b45708f6384f642304fb3f826ff35271372e65710f99030748682a
║  19fcd0af047a121ae7bdc55906c6fb47990c6e720cce8b78682fbc567fa4afb6fe4652f98826ad53232e5181d98490387e0934d7f8edb4a9a5936269503c716b
║  81627249a6ffd809a492cb8485d050f5de716717abf95868db94e1b58d49cfac8bb971f5045f802d90c16ed1a271c8383238dc0f0403142ad0aa975e87919c63
║  c75f7a1f7b9585d693f090073e28d0ac74b7ac6ad4ab2cb415ea6c0459433a36ed2e9f560068a626694eae64baada5281a9d26ae4baa0a57465d539d68ca8cfa
║  0169946dceb50522e9240afc776c01aace1fc243bf967d066994b493fdb1e34d20d7329b1ba50c65929f55405646b48bbc06b00708a398deb014f37a634f1b04
║  eae27375fd1bb7b68389403943c94f4a48f8a1ad9b461111ec315de25c047cdcf92bc1fa866ce93a09542d0d9f64f3db6530428c01e6123ad1b59f8bfb4a934e
║  0db62804e80425f943fbf5773a97ae279e7e8bc247877d463f6ea6aff42f5baf5d6e218632febfc2d57341ad998b83ead7ecfceb1dbea5d94a36eec866bb4f5c
║  002c39add31672d095e8aac439276a998072d2031a41cf247310f3b729409e478e92d276cf55819e68324aa6ac9de206a073d6bb149fa06a25a04812dfa1ce16
║  a9e0c57ae0b11278201e9893625523743f532b05ef4c0f4424c6262584e72dde5dde781a3e75fe1b882f83d9cc2f30509c94928e63aeb80fc8a7ab2d3f10c6de
║  3f4ff4bbb333ac69250997c8dd9845427e0e83eaac744bed9493ef0e6a8cc45646537ac2ce5ee9b518bbf85a95d69626f5af98bfb8ad48ee5ec4b0b8c32fc3dd
║  3aa1bf106238d2f58790d8a97e3fe82c0a815964552776fdb45761657746d8e0ce3503c02417d0c25a9ae751a3fe3fcde29b8ad7174ff954cb624623deb7505d
║  94344db4a92d5ccd44be20c4bbbd74a9937569342a4ff9db293d273e2446509a988d5a2696650999e62724474d6bd238ffba0b2ab6c1f6fe9c4b8d4b8fd0990b
║  dd9c3fdc94316cd5751ad449334fb15fb0b4d2ec652aa222836ced761d40a81fc7ffb0249f5547a1aa8384dc72380c3fbe56ee945ac89e9027256c84a01dbcf1
║  35f3ca96f1e8a17519b05ac36547b3a3a633aa4d840aadbde55885e3c359b07eb76acad3df58a69c21d6b8c5a1979739799e054612e15a11f275b77bf0f5dc7b
║  6c21689e935b930eb4274c2b89f41ec3b30ab9fb4b4e3f097e771ad24f057362516376e3a2f210088550bac5b5a99705ddb105d478438bed177310df6060e978
║  7e509ea6e174aef17ea2a0504d9f97f2e18f887e4da39955cfa03285c8c541aded5cb34960d314bb922e6657873d93af17d4007784c333acdfa079e7df49ab70
║  7824f593f34e261aef5a15adf6538cb23f79151d3136246647f394df207238c93a6c598a2227e0f9e43edbde1b71a5a5ddad182fb0cea502e3d46f6bcc08a8ce
║  f4ec7366bcae2188685e4eca2b23e2aef38e86a748487b9591d8d997d3fee64660988fb20bb385f78c70eb550a637f126ef3f8a3282881950281d16b6a594d8c
║  28940d22577e9e8f70cd1a881deecdfca3e123f5be3b3286ca7c0b6374a77de281c396387d134a9eb344f8176559d59083253affd655d1509e83aba79df29214
║  f9dce2006b4170a177c7a5b1df379e0bcecfdf75f36fd92a098d3d1c48bd3e91a2234837fca5ee49d55af4e2f203b3a68659d9969a0bbd2c09dc88ab7aa09d77
║  1f701e2c6e07d41c7a2883657c20833ffb0293c811b437f9b737ea5d082b86df80c8bacd399fc2b29ab991d219e535ab0f24d45f75f7e1bb985d76f9abf31ffc
║  85b75a4b67854d780ea8b6d14f905821eed46b49211b5049a4470bce9cfa5bf3fca62df7ff433e8b74bb0e2d7113430a89d2575713c887df150ef05231745ee0
║  cf7a8a279e076459a103fda7c7e4e116d443d3886a12aa9e53c226b644995465ed76d1b9d3d84588025566dd1ef02d16b9675f5d1c196ffa6cfd95902935418c
║  b101d64b72dbf9ce4f90b628d836b821d83dc1491f125b6438a75a7565bc5020c21d457462a28fc414e0d73e8b617c4a296f07ad79ba6bcb3ef4e236861c3f2d
║  5f012cede2b28dadc0af24646454c64fb5e5a45e28944b4bb8f802cf541d1eba4eb3488b3ff83bcc552972f7d147501febdf324338103a489b75667c1760c314
║  cb50e2594266433f78873342fecd05b1ed58043efeb09a03f128d46c53c944a4a9056d8711b27aa6c30f0b664471f279f27343aa45a6a8209667f40bd60f1370
║  5158838de50d191e304354588089ba13225c5e868db2c2d7f0fd6d7083889ea6b50b282da1a7afc7d32c3b414dcce142de0b1223344042448a9aaccc00000000
║  0000000000000000000000050f1a21292f313c
╚═══ 1 ═══╝
*)
