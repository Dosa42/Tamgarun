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
