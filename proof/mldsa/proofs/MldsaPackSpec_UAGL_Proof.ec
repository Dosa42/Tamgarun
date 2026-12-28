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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0c8a818d1a7589b4a30a14ecd7e81cc6b5332ff31aad39d2bf1c5efc39c1bed8b4dd64f2c74627078cf4c1be532e4ce2f88ffe0b2880cbe84b818ff186450d08
║
║  7e6c8544b5b176022c96d0e892ef7c75583023ebd9ec2531c57784eac9ca618976909a12a21c4207518ed29a0eba1b19627d28959105d6eabcc3504cfd068ddc
║  a0d8ff212efcddf5f1463e25a75269c1f5aea574b85226a133f7176b2d83e0280d47a771dafb131b3a86f3b36dd0b5bfbd4d86a2f5029f853e6171d5508a2229
║  037a775fabed164a640c95d5534444a9884f3f18fd6296fc73c647dd183022dcf5819c74b3a657a8996d384c63db8d4aa3b72df73b4e6838da841a27ae671ba6
║  4331334ac95b05d8d816a8e217f08621c4167a0b2cb14fff4e51f421cf44ce639ef2c625d97513ca5e029eb466c9c7cea6af132685136b36e2483fd0f68dffb7
║  191a2e09fcf40125d89fad3b4bb6c325c85566897b6875845e40e5e9ed4b4434134876a60d1eb1fcf692bdd011185a1f0d6d27b206e11ae403f8db9132c96d1f
║  7cbca7ffb322e31a3898a3f3bafc4c532170788a8e59325b04f228fcb0226e21440a01fe42aea40a14bdada45c2b960d7e2c3e76dd7adfd2adf3ab87d483c001
║  9dbe4be8973ea0e563a5a145b2a490f4460eebb1412a78b7c53749de50a31622057f0c84936e779e21c885221a420c3e1d6767afe5e166b6e100ed33e1ae2e1d
║  b3a1b377ba02f393211d4ef2c902a64c462d3fcff744b62682edbb5943a4bfc8a124a06dc608c99026f9634c7a8dfd5f9afa3e0a3e7bccf704aea512ac86dd96
║  0c0782d37a95050aab4a4057ce95b86950c8ecab35e0c87d2d24b4b2a8a0baa869452852955270e760ef353dad824e930ab487d3761a6c64524582c3d5cb87e9
║  f737577ec95f672c541bd298dbb76a30672fcc194ea89aba257f21160ad911fdb30685892022fb7551dd02ab1d62caf92b6be0587ec235fb5ee2f0bc55b503d4
║  dfd67f98a0eeb01bf3323967ac518e4b5287f391ab7e9e90de1df70c9a06931154043e06b34b5c13bccb400c8e7805989cf4a592ee9209831d47b50efec9232a
║  adb0f40175acc9d53ec1544aa9787420880fd8af170a4c6ef0d7472a32f251270498940731fcdeb5aa09ca43120a5f148c88fb5094e80d42cd1d0e254e716af2
║  a9d33d21a1f50857af42cb6f6c2dde502921263d184fe66d39379ae92e7934a27e0c4c502be37d80c1d19e5862044f71784efe5cbc5eb7f83308e39482084948
║  ae4bd716c404edccad62a727fa2d7a512e913650594b312bab329e6b445a4de1a548649209c4aa2506f4c780157811bb12f1939c0410795dac67234f609ec1f4
║  8649cd9dc80f4599877d2480b9bb072c437a696a7c1fdcc1db71e4dd7368ec22d1a93cf596b8fda440b41afcc1b96b667b9b19503d2882de9eecdbd75010d8ab
║  562645bc9bba2c5d0ed9ac97af652206fb5f5e573743198208a4590c229eadfe251381df4c02bfce4947dd89d0f11622c4749c9c661028ddc6768536692ca434
║  0c4870d26ef6c8b75a30f70f86232be5beaef7ac46747007b2a8c4dc3b3304d7eadb12d7307b334c41299719d3bb7c11d94edd252a9bbd662844c0e992d1f856
║  99a5665ac8ffbd7b21a0657bb4348c22dba87efdcb09812102cc726ae1c791b24ae20bde6539e299521ed2829fa31b4e97c771c9195b252a8efb3141311c76b8
║  799799257cd77ba5d8faa802886a282dd5447546e034cfdcf4ab7ff51f5d5a8ccef94e0a804fddcc23bd85f1020fd085bdd15d6e85af20708fda23077370f8e6
║  9f4cf6ac87d863f5162db7dce1cf74cc688962b4de4f9e3713b22ae21806b6bfc69eecdd796255fb4d34aa02dc019f73b06ebb62eded78310b35b0396132bdc2
║  702918238fe286751b290d59d06fabc904272378e2e3d921aeabfa06cb38e9cfe0d4ca6813f3273360b51a6391aac38453ecb58e0cb58d1925df3f0e16b1b10e
║  afedd629a0aef8c41fb4d20873423fb0cc996b313d26b16d6dabbea2a40c667aecb655d35b97896c6bfe5bb556b44f3275e63671c2983eb0431d43ae1aca5064
║  cc15db86c04851d38935f4734791aebc710cab3f3329e6fb9645b4d3c7dedde7e28ddcd3938cbc98b157b306c81c07703fe2bb593776cb75a3d2703b978ae152
║  99fdae04bac6d63198e19731992511ed4bb79f67c6b9c9744b0fc451656431eb289cab9505fac2f156a03c65bde3906dfb1db05e962a25aeba8b2c6f7fb37e51
║  bb80c4305a534976252a9a68c106b5d123d16697d1f54a3c0265a12bff493380676460a7f4672339c7233733546bdae7957c018bbd035834410c0ca0f8d5f58f
║  b326a4193b83e27b3e39f05a088dcfcdd547dfca37e15ecb84092ee9ba249afbf5237329d5de2ecbc8bd39ede88036d3ef7291a02b309bc13561fdfb4f437171
║  86b3db731f601ed4a3f8074bcc06f39fd0371b7f5dd7189447c6c6ad50bc61117e1277244a1e83bc7259a9578fc8293b194440f4dcba027dd6e68cb5c324f691
║  7195dbaea9ace0aca7e8ec02441b9e24fd8855fdde7eaf6aef413cba6383ff1a4353d9943a1e9ad596dae577bf9a3a34a3d7c1fcad6c39cb8bcc0ebcec5d1c6f
║  57d13f8e08f02a59e36d3f8a3b3e100e49b0ed7817ffa6f4d453c82e3a75f566c7de944767f7be45dc9069bb3ca8b6de989d13cdf0bba8d84a2ad5b1004c4adb
║  b961a43f4cbb8c82cc9d73d1922622973e7c30153ce488376c9ff5e66202b4aec37b98d568d1c9892975d69b7ed6e0b46a799e33eb29ec249bcb6c2e58c69a3c
║  a951b7cf174cb7dc3318b6c2ee9c4753a5f010316424182f29f37ed5b6a31c97417a48b6f43289254d93dc6880da92d50343b07728e5d3023399914fdf4c0635
║  bcb71dbb4849b56d144d8ad33ed3c3a733d0edeeaedf674c9d8121833c63bc5a3452d317598732b63bca17ccbc0748b1afdc0eef9da077244cc4046cff473ed3
║  f79a3612627d2d55a6180a41d9d073e572da195e351090a85c8c4e4981a67ceaedac143ef1c15ed59ef23fb6f104d97d6c1bfb49069a178e8a7957fea861fab3
║  e3bad9b42d29f7d67c018bcd98ce8ab52532dda4d257f463ce67565040ff004b89a7e317c891811f53c7b8326831c48f14ac6fc4c3b8edcdfef503d799873fbb
║  b6506700c3a496ab0429f4d9498f637173b28139ceea8aa24530effa330e7b7fb7bd841d42b40aa2ff1f1561a7cb40d4bfb772053f25553423071019e1fcc0ae
║  2e7a9381db4545ce099e33f4aa04f1b1a9b2f46e168f5b2f7feef5b52447775db1ff9cca1cec7391423c05abc209358c84a9fa4ed63bdf4207800097102e666a
║  61e8c969ade125c2516d973ce3fbd5026c38ec7aa3142f906a04a978de0d8b3ffb83d0dbb5463f0f0403114bb3a7bad8b8ffb7bbe7a161d4696259cb0e6f5a41
║  36102caf4268d832438fbc0fadd11517f24b651314896992e4ae6e213293f21b0f6772065ed3a6863614e2acadb88b1c5990ef808109965105da11dd742e5f62
║  94cd0df3f15aedff262d424bcac01db634544716f35b907761b233a8cbf614cdf049a05822222fe83e9b5768ac5de93bf98a85d549ba70705c66cbe3c7351701
║  e709c3513f7c04954aa23774a0bfe1d3d6b9e7df0fe35ff41f831b1401a4ed654f00f1ca436654aefc655d3a8fe84b33f93e9ca6aa9933ca799db5eb16f80571
║  8d568fab78eaeffb8c5bcef77c8ec7f8e6330b93b1a292a9a3d68e4c40dcc5c751db1f1d4c3755f3cf24cb6fbb9f9cb738a192c72937a34c6191e9109be09a85
║  b2d7f34eb63d93c101662c4f9fa6c930c5da175948662ceee91ef64cbaf2dcd0f86c3eb54605c854d34cd35b6a8d16008c6c9a757251e313ceb08a049ae1a025
║  dd92c456fad7d1e93e283d6ab1cf92dd6849c13b36d54b928ff776b4103e92c6b36a40dd10033b9a82ee9fd38f2b1e09463ac1c808709471180eac5476009bd1
║  8bce10aa075db45c341560e38103f41ddaf8ff5d94e225e0d15424731e4f848156fb46deccbc3f5e6b6cbcb8371af3db225daadf6e7d1b656069f6e5fc8c8972
║  fe2e7377384b31f37d54331c76fb031c1dec4df2a5559ab8bc380abad2515163458cceb29cb2eaec82535a39da3f4a0ff0a86284a071d319505abfb160ae299f
║  d52627a655544d2bec381bfa688827404e2be08b0ee34423de1b277e555cba86f548bc4465531d2914ce036b15d0bbc75ddfdaf1ae2b5b9ba8afde117c730523
║  9d1155dc53c6ea6c973bbdcb964aeaf8bff3aeb60f388278651374ee539a4a3abf8ac29f0d40f143ee31d4bb8e69ee5d76a1d5574a802df5ea2b4af7392a31a1
║  a1b56e6d6f8b2de169de03bceab554098611c2d231568bb7e9e46d6471166bc64bbe93de9505afbd5503b8a0ec401991b652d74eaf315a4fdd5135b3c66b50d1
║  143eed4a31ae954cf310b73cc691281e68613d689e67893beb559e81f3369b94e1e7bc63e757e8471d26ceee72845a26317123a67ce2f439919d71e9a22390f7
║  48b4c83d1c5e63050185d3cdb7cad337a153a0fdc37ca885e6652e991efbeae6d794e395e807e7064cd3aaef72acc7bd203be3f3d576b9d01437763e8f5f56cf
║  38b3e44ea231779cce42458024b80ab6d353ed27872a384172033c2e48b845362ae615f5e86d36e4838e71a670c04af444f61520c859246e9579b6e6f8728916
║  1eb59b165eb8f2a3358ab0e0bf5e7f45cdc0887652aa67757bd1149fc04109cc593347253040bb5c6227292efa7ba38a654112403eac153fbdbac580fdc6f9a1
║  745afc6c6cb555499ee5b84e4e24438010758281e55d79364ecfc3c47da774e43ca04d6dff9ab5f5d556d513d726e3b16c95d02321e83eddb42ee38576ec2af0
║  8cea97b7ccc47c8b42428bcc341794c4b19dfc9d6d3f7de7cf00522fbf67e0722ea713c92436f06cf41bf5f27bf43fe51a40dfabcb9725a6c11a6a9f86b7a326
║  e509dabc80c7eaf46680be5ab0cfeab96eb99a6eaa3ffbf06120fc7dcf1520f56bd6d2c7c37f6b0d9c4b879b6d2e824803ed71090be31ea108977d870ea3d552
║  8784829d06379a39bc929036d639fadc26a83b650b6d38daa15b228b6c1983ea06997f07a063b4a7c451e725a14b31fef2d2aeff5709e42b23f040007b5ae8d0
║  960d8e5b99e5d3ce33643d03e9e9b36d56089a5a2388f42214b726bbb884b4a732c9ae0e6fe47fa1f88480055485ac819ee8a968d03a9b2f7b080ee1c8472952
║  ca6e60ad6f4222862bbf969a20a29e71087663b3bea4c3b44be6281e517e17edeb4ad2cc83b3810f2c22fefddb1376f9678d6c3c1823c520397f529b5aad4ef3
║  9c52ce64ded03f40f4ced416df64dbda4991eff719fda6a5466ebf475d5129518bc5111e3086f467a27bdab47b190c7f139340c6cea9f84a6d7d8d3edff9375f
║  09f68535b1154a4e07717b793dd05752b101b6be1aceab158e4d671fdfd20eb751cfa6edceb0af2e1ead3dc0b85909dbe7555871b76bfc0832042aa13da83bbc
║  c8a353d5b232a37fa85b2d3685b69b1a597ed978a7a51024a2e6b3c2b02b4ee83507be03ba42e2f3fc0efce4d0d5b32939af68c0f84ad5724f95f78994f6f171
║  17640f210f5e5c2722eead9bd08e6a4711577349c3c6205344087587dabbdfc27ec950864e513fae9b969e5ad550de12ea808a1d95ff645fd2e98ec7d21aefb4
║  e6d4091ab76eb3176506588e5d5b0249157fc0d408fc5bb567d118f2979a8c0400e26eea91f04792ea95da55babfcc285300b5d3350d3d8b1e6b6f4ab733e8a6
║  b2343d815fe652f10d69c0003094794bf05cf8634b847d2809e72625af2dfdb952ba823dfc34820e2dfc0fbfeb7dbd2386fd39ce9c47f18c62e7a15fe1b99251
║  382a75e525737963ed5263d1ebb4dd84f62fae49c4ec4cd7e0217ae6eca3a1b25a0fa04227df7b729709176fcfe05c60f34a5e31613320a2cb35f3b2e7e34545
║  9ae71895d7e90eba96e3d3a68bd2abcc05c42584537bd731bcaa2898b88288a4561e0921ab10235b54591efbe9432c65f916a387b8f8ec8cd5c5cfda1fc2d459
║  6b1c2243ee8f2c80c82fc4a7dbf6e13f5e2510f2e70b9a76b47fdf95d130fcf852fda93f7fdb999128351618569f69f46503bb241ec5b869dab39bef8be29f30
║  75928f637938b383c364b76080658da1b3d8c752848661d8e4d88adc6da3d44f15d64b580a62e3b9b0e709b20f4189059261e19e568340bfeb5927cb029b4c0c
║  3a2f81258479f4c5b0497f49febfa01486874ffed3d88c5e18451e3b40b75b179b77b228d9bac137fbab1d0d11afc336b36939ff471dfd6ef8413194f41e6d93
║  b6f607bcb3ddec214ca03f1760517de07145b621fb1dd49903a65a3a8d37b6670c4a0039a28bc1e2d40cd9b372ee553f59ae6cb6cf2dcb90bec45846fd95abda
║  7a0b9fd3c240ee654c185fa66d4ce18251b19734d8e05cd59c148c02ca7a36171cf954bfb300de2d381b5f9c7704305ca2ae2f234384edf9f42bb34d3ae6ea8b
║  54616369728790f412616595030f1f263d5f6074a8c3d1e4e5fb131c628fc62a81acc56b9cf9327094b6bed03658747592a9b5ee000000000000000000000000
║  0000000000000000000000080c1a1f23262c34
╚═══ 1 ═══╝
*)
