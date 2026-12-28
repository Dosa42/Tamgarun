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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c38222a552edd6c1294d1809b7a131a20b91e27dbac0a7899325567f1f79c03e24cecdb2ecf314fab07bd40389b1a49e8055fbd2cce61735949f9e9f3affb30b
║
║  0dbcd8500186d309f6d9fb1f68421608c44f3e9a1d6e4910cad98c249b83d723c7fa3ca8ae8937654e066ce8911451be828110d9219f2af41f0caa126a730326
║  6abff946c43354486ac608aa7f4a9eb32c32cad25e80d4139eee53ff2f708f91bf6a28988eaf6d944bbb24444609084966ae8215d4c13170350592c892fee31d
║  c6655ffa0f9e32afa7dbb6cdf83e61aab4e59687f9002dc83937aa576c6cba1afd2420d9d4772ca008c30c4f60b9e93e5406e549c146c6826508552990f4036e
║  1e232b597443c812dab1bb16de4be8851fd34f738733eaed1fd6ad11f35b07d7e9ca9ca309a7bb7280d172eb208b221d28e7446b2082042ef74095c4baa12c58
║  dfc4c267597a467098c8563d6e8dd1cf7d31839fa59be611a29daade8de58795d370018cc5ea3e47f14b5ce93732f191dcc342fe6a946f3f2af5ebc76a3385d9
║  4ba021387d508119e60d008c239521cfc504b30fba757647208a80aeb1e38b9b23eb431df0887e9a19e86ec7eec9ac6374d104ba23117bc2afdb772c37a20474
║  ad76ace31180b096fd0e8bce56a41e15fe5e345a9e2f28a9ebc34d4c4c147ae2ef5a430419411d7e9a328ccc958d4ee6d03a05014450e943b6fa7600933ceec7
║  8d45057f968965b6ad32f3148c42c716899361e9a887a2347586554f388604b11194f3de25f8835a5abae4cfdea7c6ab8d8b9519165bc406bb06c8aec870e8d9
║  6e74bba6b77c3461800b891bd7b6d0f32e685c0ffeb478d4a90b8447f4e2d40ab4c26ce3c46cc1156980e5146cc76432a95c4ab6c816611882743269fa606dd4
║  f9063a662c578bed7b69d22e17caab91aa2b76847c94d2ceda37c720936c1fbc20e8a3d863ca3817d99e6ef417164d17ebb97603135ba2426a0679c1e86fa07b
║  5567f2e9ba1433978e85b828eac2e25a71f97ad4b853ad68abf31261257f0f46541b78bed27a613fb86a2b33c02afc745f03be6c0584dacdb553fa55db00a435
║  e64004cdaa79f9359ea4b2c8b2d164a22bc8b8229358176d6f01c8ab0b3d3a51264965432c168e0f4ccc90b3884e231f9ef6b7f7bb261d6994a625cf3ebe55a9
║  78910a38b1b7a30b3c30effd1705575f7cb18bfaa93f3eaf1b7f99bc9cee21744f912d307e13ec77b9ec11267eab78eb2d6f3452a9116a285599c732107cd582
║  7c24f0aaccb455c47c463f8086bb3234c3724ae05d44dcc455dce78062cdf24f91a08691d953c9fa37937ca59ecb7528aedd17f6ee58c12dbed92c0dcd63d6a5
║  a46a015c8a2ccb3e061303e53e151e01d43b29723bf00f14b9d03a3659325efa4e0438b86f827ba121eb4e01d2df5cac741f39903d99c8300131b3621be7d1f2
║  3e1d260776ee67c516e84b653098e1919d387bac4d91dc80dda33d0dfa58e88823ac7e6cd4e80f90b211988e409893cfc6a72c8962bf7cc4b63e67a0e78d4260
║  e6861f53ec494905e9cf9635709cb5a8eb5e8dd39bcddf79a36d0c7e83e7e80053267b0b457a056defedbc2dc09ecf44e0973669f37034e43dbe308ae840e41e
║  419b7697a3bb69c8571e8829bcdb7909beaf0bf8fe0b14f85c7052ad22890ca274af68a9662195f9e4f10d2a8367175077ef7907048867549accbd70d1984433
║  209f915548f7b5ee6ec4e3ecb8366a01bff53ab3f0bdd098b59d27925e3e4f608638512408af7df6c7ce7da6baef24d870064ce21660198f152dba15dc8faa5a
║  0e545ca45abdd0e9bcaeff7dd2bd005be7c339309a121039d4e3f867d1ea2c4e088928ec09e00702eac452befa4047d67a05695e5a32ab771a3065f22a238788
║  78e3dc5951d1f6afb0f64032e29fb8b35db6b3b45adedc1bf10ba03e614d88b1a2d6a972bbb1e43405bb918a1cc72897566ed17fd38fb400e9942539971936f6
║  b4c3becd6db97cd620a6c7363003624ef753252ad2a7d4c622b9ca22393ba2f1145527668b032b6d2ee07a1cd29d7833d6b5d6698f83ea39365f24cbc2176faa
║  abb807112225ff4c8385d37fce8d311e20b53ab3cd4039e51cc0172c7bd61b0b1401a329546ac536c5343e1966351cdc11adc77c08f711357a22766221227019
║  725b6008447a193668768c93fe1278ca4dbbd68c67403d3e0e68594232059bfa6101a7f68f2771a7e5da3db61c44a0c2eb6c4bc749fd3f5361f87f2392b0ab98
║  947a425e0214aedaeda23838a78befc935be9661df558b56a70bc4b690488ae16d7a6f1f220bcacd9852227bfd869d7640d585b2034906cf425b5de0a0a02b81
║  609e275def457f4c6f106f59ba6089d9a404807d4f9e136574ceac9817117afc1197a2345baacaa51f18ee9832b2013632a49547f98fb8a24f8d91447a00d04e
║  4e5344b602b3b423f203c8e4a43700e58c236f73914570289611b20afd46ce103a933d19e432fb07a95a7ceddd1b76fa966573637e1a6a2a3e57cbbdf3df8c43
║  8f812a5c128b99a2f7957f226d1b6e872234b63b5a65c63cd0f10085d4a5937ada7c823e10b2769d79bff8f735e1debb0116061a9e9a79cf34b1957f94233bf7
║  f4c3a1909dfc097ea87f8ba91ed53ab066b3b0a8028c1d4c2516732cc3dc626ac24ee336dfb6f8489b7105c43a4dff98b74b5fb41ccb4c742c500ba6c2f4823a
║  c7ad989602a391ebf2eb3af4754d2a8f05f10a90800f951c032bc9b58856f41e17cc52dfe4b58df569074ea471688c9e9acf947a11c9f63b674222fd2b997cb1
║  94bc422b22e75853979193cd8ff6ad773f690908edf83db80bed4e27f28bfaedd50527ec03cb68ae2cae8390b80fb99316a9ebd18c49f0a1ec2e5fb10cf2ad33
║  7e5ca4a75d624d1f8a881e07b40bfb94aa1319060a8869981bd73e0c8ee7026c564abbeb993e069c081f740c9faa6f939c3beebbb533d85648e6ee4dbca083ea
║  6e5d0162a2798a99de48aa3c40cd13aef6c55d22f96cd18f2d29856550030e0d8b4190977281e04626427a1b4135caff1be54866a1c2e0c1cd361447c15dab1c
║  7e126d002fa570e2b0e4da0b0a0b11cbc668774769dbcff8c5ce123b06b85946403a5cd1b314bfdf249d31790b6eb2f4cea6ef8915dea7ed7aeee8cac316d85a
║  6b775554a07046ca1da62433be4c1f4159762397a5eb0fc5064a4af30610328661c9d67d0227f357784d2170662fb4f5013553af0504d87801811630392de22e
║  4290547157d5554118d8ba1d7ef7126f376721af0eb3fa912b5c207c9b51b0eba95df4a9895fa996f3f05d717bf1d65b67f8bbffb32a358255c828b7edf020d9
║  93915dbf6ae73c2564415d934a32b659562f4a2210451e56ff4ec9028f261614a6ab2e1cd3414747f6e6bbf71cc35ecb474f780ea672fa26a26d1a0da29d8106
║  0453497cc0cd31aed8e00e1a5e49b96a42b72639b2d908c066582f445d3a231c62104093dd6ba55cf11afeaa04add4f65366600c6b33e1ee0967704a78037d5d
║  a775345a31d8049977294c8d64c484273b1e3836cb1aeaf06d8ec054f5276ae65cf169105a56b686c273287c48c63cf6e6dbd9722b09783630239a17236ea6ca
║  2074599fbce0e9f32511d4d2206416283f0fed9c9abeb1678bbc4c011fd65e0712bdc8e4979f5422c65ea9716beb1d6a589e8da267b6dde77f0729c7d144677b
║  688bb9f70826088228580dd1261bc3476f40c10046c8812697a74aa09839d4c2c874f10e12da0d999f03df05b4ec6260bf3de22e685080716a6e722b6417f4d8
║  21e7e728dd8b757a0ba2ff9f5fdccbff604db680cc2acf3a5e95fa59595e7d9c55644026c447ebf0a74bbc425468f138dadefe22eed575019b24ed17451f96bb
║  f6fb96f5cb1d4b06d664e5fcd581102b905caf34576287d7bc5650087264b689290791e6256cec3f20be9475feb4e8534a18a2eacea4cb770b5cd5b7e3374178
║  186835773a65ec74cec11f7c2eba05a3abc5f3c314600d7698ab5e08afdca1970757562b55c7a056f23e388bf331c37bba361e376cc6455e19fd11989bade2f4
║  ae0a4651fcd0a433d84bba3cbb1dc606579f8acb26561bd4731f5468b7e93466321a2d358ead119866e1297ab65a91539b37a895b0145d9f141a5a09ce9497fb
║  ec8d1ed897a179261dbaa2f082396f2817c6b082255c40fac5fd37d6b4cc6e6ed54d621c727fcead0d128e0086abd61f069ce3c904e354b866a45bea06d3da4e
║  bb4b3953dda3c59fcd52b1351aab6c9e1cec837dd5c83817d608f3297712cbddee919fb736f9c22458b96abdb92367c6177267fd5e42f6ab1a9f29daa7851931
║  639d3c6540287ebe0aa20e40f74bf353a938541226aded6f806713e0feb4e397927f77aef7916a902ead412f70f41dee93774bcf1c28612e87869ed0ecb11942
║  df5750e79fc6a499ad567e453cd31b65511310cefce8d4132c907592c269bc631fc0195645d63367e9fc2591bc658fd50235c7b83101ca06accae0dd809cfea6
║  2c869e199e2b1d46a294bb81350cfe44e994143069b663dd6e7d9d479376421591e9db20da3c1972ffa9e97d9437093ad471c11ad7a2abd8ecba5fa3d1a67049
║  b7a274be9787d0de36a903d983a6f8f89b70fc2ad09a8ff8697c8fc864759981d14d3d0bfc81b94cae4160c58e772444cb357c7eb102750fce8c73f3f3e986de
║  a847cd0f4ccbaf5e447b6638d9ab2d47cfdd0c93aa576a9d5d81ba9ef6ab5ea7459639c7b9290a1f0c8795788ee31044126205f04dbb3c497d7448d7c278b63d
║  a8282c65b50ae1cc04deb518c43fe584fe7ed7a4c87ec37e3571a2ac0ec4373cb3845d601f59c13122ff4339e946b01aeb94aff6726fe48d98293c1861e99d32
║  1230e65f530d1009fb1ce46da7c049a4cb6dfa94c67fa3fefd388fa4584d8215176dbaffb73b37ed4d96510dfacada99c8e985df1deac82a099d5cc90e0df47a
║  9fd6d514b98f21ffa32a99a13fc813912c549d713965ca3082bddfa8d327cec72183d86545fcffb36b15f49edeb13937db801cdf320d77eea59e014d54b4ba62
║  48869428a91cb4a8d776599dd7f96cfbd5305a81f61c42e7804f25b243f7382fb77607004e70610e87b49c83eaf31ee3811e5eb0761d0002e5ccc6f143a6313c
║  be6b4c6affdbf570620550cd0830de0ccceaf9421bcd3a4fcd709b0a736a68714930e3432004be2a8a1081c17870837d026fed905e78a0c9a4ae48b95c66efb1
║  86f94e77efef6a1f7dbe76452f498b24e512d3c1c40eaf423159deecfdd5b4b0b8ad35533ba241702f38cc4ee6f34af65be292fbf37bee20e6ea1e287b9c9982
║  8a2fa16e27c8471e03a962ac16e419d400fcbb4eefede253392abafbdca1a92b26509b85264bfa5f7272afdc7d52efb6282114244278a6246bb63c9b920002f4
║  49c13c9cab85bbfff72b1eb0091cb803378d9cf4ce59bb3e4778c29cd7f6af93796a5b72d63b758429bd0e572f24725fcaa60a377ee6f0d9061a53f9e3fb72a0
║  bc2396f2186116f4d08b5e025ed7ee25719f1e602fc5c4405df0eb6f3f3016349f4694f07b86ea0d90aa75002127daf81e3511686d2fc2876e6a3915eff6b237
║  5ea1ee85ad5205c5dc1d84598cfe41ae7110649251467f1476bc551810b8b0cb298f6c0d0fb0c2bfaf2b351fd58afe79d1a10511875c822d75b5e07fb05b33a4
║  7a576cb42f170a8b81a75c600d2ea705912dc324eee76f1b2b269294d4c22752b5e174388d32dd575f919402ee26f05d27d6fff7a29ece64b5dae698c9c1bf37
║  6c43779451325444bf8e4cf66770a78a7468490a29be93acccf2d1fd0db36183d132e87472a1cf72e8b623069d424c3b4d380604e559bc45fa2eab991aa9b5c3
║  a3461b68816a31d7d4becca8c353dbd7b0c447d7f883cc2a6fcbc02d324e1be22b30fb1df2b430011e2dcde7e5295b7b1bf2a3f310c6dbed96e63ed1eaf6560f
║  b635fca9c37c8836882f283bcc51a74c475b44e228832a9ebfd9534d991f9705bab2a605556701e5523f971de916c3b18408aa290f131de8bef43ae4cc34c5ff
║  63ae72395d3e788ecf2eee4ce5c0b055db7a9651f2b1f268050e5b762c9cc002882f833aad5dec72fee2a12ea74f5f1f6aa9e5be8b1bd020159142c1afa0ecdd
║  5483fa94d29f214ec81039d3212196afe92aff331714b0b0e3c5a06277e742f394adfeddfdde5ec49e7a3168dafe31a568343fc70b2fccb902eb8aa567db8c29
║  2819e456ff13c4edd401baae2c91c32d949ba792c8f1f3507da9917da94942954e88f60a31c7dd110b7f633a0d2fa8cf2b9d949f53a01e65b0de84fd7922318b
║  62f9f2547ebb1f7ccca9433d3494c413c11daddfc1123bfa5327db8a025d250d6de4c95ba06a13ed0eb39ca4a06538a10d458f09fb22f3f0852386c1e8fbeede
║  5d9af03adcc457a31fe1c743523022509da84fe6a613ccb9ed3643ca8f3056513d0d0a842c112a449d85aced0ac95d3732f6be6e0e3a07aa5228d2d21fa96802
║  13191c3b4548585e86c7060b1432b0dbf3304f69d3dc1db4b5bdf2fd194585a8fbfd0e15303a9cf1011e8bea161986aab0bdbede000000000000000000000000
║  00000000000000000000000a11161c22282c34
╚═══ 1 ═══╝
*)
