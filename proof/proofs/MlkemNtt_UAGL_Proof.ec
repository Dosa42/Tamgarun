(*
UAGL ─ MlkemNtt_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_poly_ntt against the FIPS 203 ntt of Spec/Rq.ec, through libjade's
   Cooley-Tukey theory NttTreeT (core/ntt/NttTree.ec), instantiated with 32-bit
   coefficients and mlkem_fqmul as the twiddle product.

   zetas_ok           mlkem_zetas[m] = 17^br7(m) * 2^16 mod q, centered
   ntt_link           liftw (reduce_tree p 1) = ntt (liftw p)
   poly_ntt_tree      coefficients at r: P becomes map reduce_coef (reduce_tree P 1)
   uagl_poly_ntt_h    liftw r = ntt (liftw P), |r[i]| <= 1664
   Condition: |P[i]| <= B, B + 6 q < 2^16. *)
require import AllCore IntDiv List StdOrder StdBigop BitEncoding.
(*---*) import IntOrder BitReverse BS2Int Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256.
require import NttTree.
from Spec require import GFq Rq.
(*---*) import Zq BigDom.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof.

op cq (x : int) : int = if 1664 < x %% 3329 then x %% 3329 - 3329 else x %% 3329.
op tw32 (x : int) : int = cq (x * 65536).
op mmr32 (u : W32.t) (z : int) : W32.t =
  W32.of_int (mont_int (z * (if `|W32.to_sint u| < 65536 then W32.to_sint u
                             else cq (W32.to_sint u)))).

lemma cq_cong y : cq y %% 3329 = y %% 3329.
proof.
rewrite /cq; case: (1664 < y %% 3329) => _; last by rewrite modz_mod.
have ->: y %% 3329 - 3329 = (-1) * 3329 + y %% 3329 by ring.
by rewrite modzMDl modz_mod.
qed.

lemma cq_bnd y : -1664 <= cq y <= 1664.
proof. by rewrite /cq; smt(modz_cmp). qed.

lemma cong_ex (x y : int) : x %% 3329 = y %% 3329 => exists a, x = y + a * 3329.
proof.
move=> h; exists ((x - y) %/ 3329).
have h0: (x - y) %% 3329 = 0.
+ by rewrite -modzDml h modzDml.
by have := divz_eq (x - y) 3329; rewrite h0 /=; smt().
qed.

lemma mmr32_arg (u : W32.t) (z : int) :
  -1664 <= z <= 1664 =>
  let v = if `|W32.to_sint u| < 65536 then W32.to_sint u else cq (W32.to_sint u) in
  `|z * v| <= 1664 * 65535 /\ v %% 3329 = W32.to_sint u %% 3329.
proof.
move=> hz /=; pose v := if _ then _ else _.
have hv: `|v| <= 65535 /\ v %% 3329 = W32.to_sint u %% 3329.
+ rewrite /v; case: (`|W32.to_sint u| < 65536) => h /=; 1: smt().
  by split; [smt(cq_bnd) | apply cq_cong].
split; last by case: hv.
rewrite normrM.
have ->: 109050240 = 1664 * 65535 by done.
apply ler_pmul; smt().
qed.

lemma mmr32_val (u : W32.t) (z : int) :
  -1664 <= z <= 1664 =>
  let v = if `|W32.to_sint u| < 65536 then W32.to_sint u else cq (W32.to_sint u) in
  W32.to_sint (mmr32 u z) = mont_int (z * v) /\ -3329 < mont_int (z * v) < 3329.
proof.
move=> hz /=; have /= [hb _] := mmr32_arg u z hz.
pose v := if _ then _ else _.
have hm := mont_int_bnd (z * v) _; 1: smt().
by rewrite /mmr32 -/v W32.to_sintK_small /=; smt().
qed.

clone include NttTreeT with
  op q      <- 3329,
  op s      <- 1,
  op zeta_  <- 17,
  type w    <- W32.t,
  op sval   <- W32.to_sint,
  op wmax   <- 2^31,
  op ( + )  <- W32.( + ),
  op ( - )  <- fun (a b : W32.t) => a - b,
  type tw   <- int,
  op tw_of  <- tw32,
  op mmr    <- mmr32,
  op isub   <- fun (a b : W32.t) => b - a,
  op isgn   <- 1
proof *.

realize gt1_q by done.
realize odd_q by done.
realize rg_s by done.
realize zeta_half by done.
realize svalD.
proof. by move=> a b /= h; apply W32.to_sintD_small => /#. qed.

realize svalB.
proof. by move=> a b /= h; apply W32.to_sintB_small => /#. qed.

realize mmr_cgr.
proof.
move=> u x /=.
have hz := cq_bnd (x * 65536).
have /= [_ hv] := mmr32_arg u (tw32 x) hz.
have /= [-> _] := mmr32_val u (tw32 x) hz.
pose v := if _ then _ else _.
rewrite mont_int_169.
have [a ha] := cong_ex (tw32 x) (x * 65536) (cq_cong (x * 65536)).
have [b hb] := cong_ex v (W32.to_sint u) hv.
rewrite ha hb.
have ->: (x * 65536 + a * 3329) * (W32.to_sint u + b * 3329) * 169
       = (x * W32.to_sint u * 3327
          + 169 * (x * 65536 * b + a * W32.to_sint u + a * b * 3329)) * 3329
         + W32.to_sint u * x by ring.
by rewrite modzMDl.
qed.

realize mmr_bnd.
proof.
move=> u x /=; have hz := cq_bnd (x * 65536).
have /= [-> h] := mmr32_val u (tw32 x) hz; smt().
qed.

realize isgnP by done.

realize svalI.
proof. by move=> a b /= h; rewrite W32.to_sintB_small /#. qed.

require import Listred.

op [opaque] zetas_int : int list = [
  -1044; -758; -359; -1517; 1493; 1422; 287; 202;
  -171; 622; 1577; 182; 962; -1202; -1474; 1468;
  573; -1325; 264; 383; -829; 1458; -1602; -130;
  -681; 1017; 732; 608; -1542; 411; -205; -1571;
  1223; 652; -552; 1015; -1293; 1491; -282; -1544;
  516; -8; -320; -666; -1618; -1162; 126; 1469;
  -853; -90; -271; 830; 107; -1421; -247; -951;
  -398; 961; -1508; -725; 448; -1065; 677; -1275;
  -1103; 430; 555; 843; -1251; 871; 1550; 105;
  422; 587; 177; -235; -291; -460; 1574; 1653;
  -246; 778; 1159; -147; -777; 1483; -602; 1119;
  -1590; 644; -872; 349; 418; 329; -156; -75;
  817; 1097; 603; 610; 1322; -1285; -1465; 384;
  -1215; -136; 1218; -1335; -874; 220; -1187; -1659;
  -1185; -1530; -1278; 794; -1510; -854; -870; 478;
  -108; -308; 996; 991; 958; -1460; 1522; 1628
].

section.
hint simplify bs2int_nil, bs2int_cons.

lemma ztab_eq : mkseq (fun m => tw32 (zpow m)) 128 = zetas_int.
proof. by with hint +listred (rewrite /zetas_int /tw32 /cq /zpow /bitrev; cbv delta). qed.
end section.

lemma zetas_list : g_mlkem_zetas = Array128.of_list witness (map W32.of_int zetas_int).
proof. by rewrite /g_mlkem_zetas /zetas_int. qed.

lemma zetas_size : size zetas_int = 128 by rewrite /zetas_int.

lemma zetas_rng : all (fun v => -1664 <= v <= 1664) zetas_int.
proof. by rewrite /zetas_int. qed.

lemma zetas_int_ok m :
  0 <= m < 128 => W32.to_sint g_mlkem_zetas.[m] = nth 0 zetas_int m.
proof.
move=> hm; rewrite zetas_list Array128.get_of_list // (nth_map 0) 1:zetas_size //.
have h : -1664 <= nth 0 zetas_int m <= 1664.
+ have := zetas_rng; rewrite -(all_nthP _ _ 0) zetas_size => /(_ m hm).
  by [].
move: h; pose v := nth 0 zetas_int m; move=> h.
rewrite W32.to_sintK_small //; smt().
qed.

lemma zetas_ok m :
  0 <= m < 128 => W32.to_sint g_mlkem_zetas.[m] = tw32 (zpow m).
proof. by move=> hm; rewrite zetas_int_ok // -ztab_eq nth_mkseq. qed.

(* ------------------------------------------------------------------------- *)
(* FIPS 203 ntt; proof after libjade's NttKem.ec, for W32                     *)

op liftw (p : wpoly) : poly = Array256.map (fun x => incoeff (W32.to_sint x)) p.

lemma liftwE (p : wpoly) (i : int) :
  0 <= i < 256 => (liftw p).[i] = incoeff (W32.to_sint p.[i]).
proof. by move=> rgi; rewrite /liftw mapiE. qed.

lemma incoeff_sum (f : int -> int) (a b : int) :
  incoeff (BIA.bigi predT f a b) = BAdd.bigi predT (fun i => incoeff (f i)) a b.
proof.
elim: (range a b) => [|x xs ih]; first by rewrite BIA.big_nil BAdd.big_nil.
by rewrite BIA.big_consT BAdd.big_consT incoeffD ih.
qed.

lemma incoeff_zpw (e : int) : 0 <= e => incoeff (zpw e) = ZqRing.exp zroot e.
proof.
move=> ge0e; rewrite /zroot exp_incoeff // ifT //.
apply/eq_incoeff; rewrite /zpw /=.
by have := zexp_modE e ge0e => /= @/coeffcgr; rewrite qE.
qed.

lemma bitrev_br (j : int) : bitrev j = br j.
proof. by rewrite /bitrev /br /bsrev. qed.

lemma ntt_link (p : wpoly) (B : int) :
  0 <= B => B + 7 * 3329 < 2^31 => cbnd p B =>
     cbnd (reduce_tree p 1) (B + 7 * 3329)
  /\ liftw (reduce_tree p 1) = ntt (liftw p).
proof.
move=> ge0B hB hbnd; have [hb hs] := ntt_alg p B ge0B _ hbnd => //.
split => //; apply/Array256.ext_eq => i rgi.
have [ii t [-> [rgii rgt]]] : exists ii t, i = ii * 2 + t /\ 0 <= ii < 128 /\ 0 <= t < 2.
- by exists (i %/ 2) (i %% 2); smt().
rewrite liftwE 1:/# nttE initiE 1:/# /=.
have /= h := hs ii t _ _ => //.
rewrite (_ : incoeff (W32.to_sint _) = incoeff (nttsum p 1 ii t)).
- by apply/eq_incoeff; rewrite /coeffcgr qE.
rewrite /nttsum E_leaf // bitrev_br incoeff_sum.
have -> : (ii * 2 + t) %/ 2 = ii by smt().
have -> : (ii * 2 + t) %% 2 = t by smt().
have hbr : 0 <= br ii.
- by rewrite /br /bsrev bs2int_ge0.
case: (t = 0) => [->> | ne0t] /=; apply: BAdd.eq_big_int => j rgj /=;
  rewrite incoeffM incoeff_zpw 1:mulr_ge0 1,2:/# ZqRing.mulrC;
  rewrite liftwE 1:/#; do 3! congr; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Levels: len = 2^l, l = 7 .. 1                                              *)

op lg (n : int) : int =
  if n = 1 then 0 else if n = 2 then 1 else if n = 4 then 2 else if n = 8 then 3
  else if n = 16 then 4 else if n = 32 then 5 else if n = 64 then 6
  else if n = 128 then 7 else 8.

lemma lvl_cases l : 0 <= l <= 7 =>
  l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7.
proof. smt(). qed.

lemma lg_pow l : 0 <= l <= 7 => lg (2^l) = l.
proof. by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>. qed.

lemma lvl_facts l : 1 <= l <= 7 =>
     2^(l+1) = 2 * 2^l /\ 2^(7-l) * 2^(l+1) = 256 /\ 2^(8-l) = 2 * 2^(7-l)
  /\ 2 <= 2^l <= 128 /\ 1 <= 2^(7-l) <= 64 /\ 2^l = 2 * 2^(l-1)
  /\ 2^(7-(l-1)) = 2^(8-l) /\ 2^(8-l) <= 128.
proof.
move=> hl; have: 0 <= l <= 7 by smt().
by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>.
qed.

(* ------------------------------------------------------------------------- *)
(* One butterfly of level L, block jb, offset t                               *)

lemma tree_bnd (P : wpoly) (B L : int) :
  1 <= L <= 7 => 0 <= B => B + 6 * 3329 < 65536 => cbnd P B =>
  cbnd (reduce_tree P (L + 1)) (B + 6 * 3329).
proof.
move=> hL hB hB6 hP.
have [h _] := reduce_tree_alg P B (L + 1) _ hB _ hP; 1,2: smt().
by move=> i hi; have := h i hi; smt().
qed.

lemma blk_bnd (L jb : int) :
  1 <= L <= 7 => 0 <= jb < 2^(7-L) =>
  0 <= jb * 2^(L+1) /\ jb * 2^(L+1) + 2^(L+1) <= 256.
proof.
move=> hL hjb; have [f1 [f2 _]] := lvl_facts L hL.
split; first by apply mulr_ge0; smt(expr_gt0).
have ->: jb * 2^(L+1) + 2^(L+1) = (jb + 1) * 2^(L+1) by ring.
rewrite -f2; apply ler_pmul2r; smt(expr_gt0).
qed.

lemma bfly_step (P C : wpoly) (B L jb t : int) :
  1 <= L <= 7 => 0 <= jb < 2^(7-L) => 0 <= t < 2^L =>
  0 <= B => B + 6 * 3329 < 65536 => cbnd P B =>
  (forall i, 0 <= i < 256 =>
     C.[i] = if i < jb * 2^(L+1) + t \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + t + 2^L)
             then (reduce_level (reduce_tree P (L+1)) L).[i] else (reduce_tree P (L+1)).[i]) =>
  let Q = reduce_tree P (L+1) in
  let lo = jb * 2^(L+1) + t in
  let hi = jb * 2^(L+1) + 2^L + t in
  let M = mont_int (tw32 (zpow (jb + 2^(7-L))) * W32.to_sint Q.[hi]) in
     0 <= lo < 256 /\ 0 <= hi < 256 /\ hi = lo + 2^L
  /\ C.[lo] = Q.[lo] /\ C.[hi] = Q.[hi] /\ `|W32.to_sint Q.[hi]| < 65536
  /\ forall i, 0 <= i < 256 =>
       (C.[hi <- Q.[lo] - W32.of_int M].[lo <- Q.[lo] + W32.of_int M]).[i]
       = if i < jb * 2^(L+1) + (t + 1)
            \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + (t + 1) + 2^L)
         then (reduce_level (reduce_tree P (L+1)) L).[i] else (reduce_tree P (L+1)).[i].
proof.
move=> hL hjb ht hB hB6 hP hC /=.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts L hL.
have [hb0 hb1] := blk_bnd L jb hL hjb.
have [hlo hhi] := reduce_leveliE (reduce_tree P (L+1)) L jb t _ _ _; 1..3: smt().
have hq := tree_bnd P B L hL hB hB6 hP (jb * 2^(L+1) + 2^L + t) _; 1: smt().
have hm: mmr32 (reduce_tree P (L+1)).[jb * 2^(L+1) + 2^L + t] (tw32 (zpow (jb + 2^(7-L))))
       = W32.of_int (mont_int (tw32 (zpow (jb + 2^(7-L)))
                               * W32.to_sint (reduce_tree P (L+1)).[jb * 2^(L+1) + 2^L + t])).
+ by rewrite /mmr32; have ->: `|W32.to_sint (reduce_tree P (L+1)).[jb * 2^(L+1) + 2^L + t]| < 65536 by smt().
have e1 := hC (jb * 2^(L+1) + t) _; 1: smt().
have e2 := hC (jb * 2^(L+1) + 2^L + t) _; 1: smt().
do! split; 1..8: smt().
move=> i hi.
rewrite !Array256.get_setE 1,2:/#.
case: (i = jb * 2^(L+1) + t) => [->> | h1].
+ by rewrite ifT 1:/# hlo hm.
case: (i = jb * 2^(L+1) + 2^L + t) => [->> | h2].
+ by rewrite /= ifT 1:/# hhi hm.
by rewrite /= hC //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_ntt                                                             *)

op Qt (P : wpoly) (L : int) : wpoly = reduce_tree P (L + 1).
op Rl (P : wpoly) (L : int) : wpoly = reduce_level (reduce_tree P (L + 1)) L.

lemma zeta_word (k : W64.t) :
  0 <= to_uint k < 128 =>
  u_sext32 g_mlkem_zetas.[to_uint k] = W64.of_int (tw32 (zpow (to_uint k))).
proof. by move=> hk; rewrite /u_sext32 zetas_ok. qed.

lemma lvl0 l : 0 <= l <= 7 => 2^l <= 1 => l = 0.
proof. by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>. qed.

(* the middle loop (blocks of one level) and the inner loop (butterflies)  *)
op [opaque] mid (P : wpoly) (B : int) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st : int) =
     r + 1024 <= 18446744073709551616 /\ 0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B
  /\ frame32 m0 m r
  /\ 1 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) <= k <= 2^(8 - lg len)
  /\ st = (k - 2^(7 - lg len)) * 2^(lg len + 1) /\ 0 <= st <= 256
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < st then (Rl P (lg len)).[i] else (Qt P (lg len)).[i].

op [opaque] inn (P : wpoly) (B : int) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st jend j : int) =
     r + 1024 <= 18446744073709551616 /\ 0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B
  /\ frame32 m0 m r
  /\ 1 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) + 1 <= k <= 2^(8 - lg len)
  /\ st = (k - 1 - 2^(7 - lg len)) * 2^(lg len + 1) /\ 0 <= st /\ st + 2 * len <= 256
  /\ jend = st + len /\ st <= j <= st + len
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < j \/ (st + len <= i < j + len)
                            then (Rl P (lg len)).[i] else (Qt P (lg len)).[i].

lemma pow7 l : 0 <= l <= 7 => 1 <= 2^l <= 128.
proof. by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>. qed.

lemma mid_base P B m0 r m len k st :
  mid P B m0 r m len k st =>
     r + 1024 <= 18446744073709551616 /\ 0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B
  /\ frame32 m0 m r /\ 2 <= len <= 128 /\ 1 <= k <= 128 /\ 0 <= st <= 256.
proof.
rewrite /mid => [#] hr hB0 hB hP hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC.
have [_ [_ [_ [f4 [f5 [_ [_ f8]]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma inn_base P B m0 r m len k st jend j :
  inn P B m0 r m len k st jend j =>
     r + 1024 <= 18446744073709551616 /\ 0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B
  /\ frame32 m0 m r /\ 2 <= len <= 128 /\ 2 <= k <= 128 /\ 0 <= st /\ st + 2 * len <= 256
  /\ jend = st + len /\ st <= j <= st + len.
proof.
rewrite /inn => [#] hr hB0 hB hP hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hje hj0 hj1 hC.
have [_ [_ [_ [f4 [f5 [_ [_ f8]]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma out_mid P B m0 r m len k :
  r + 1024 <= 18446744073709551616 => 0 <= B => B + 6 * 3329 < 65536 => cbnd P B =>
  frame32 m0 m r =>
  0 <= lg len <= 7 => len = 2^(lg len) => k = 2^(7 - lg len) =>
  coefs_at m r = reduce_tree P (lg len + 1) => 1 < len =>
  mid P B m0 r m len k 0.
proof.
move=> hr hB0 hB hP hfr hl hlen hk hC hgt; rewrite /mid.
have hl1: 1 <= lg len by case: (lg len = 0) => h; [move: hlen; rewrite h /= /# | smt()].
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts (lg len) _; 1: smt().
do! split => //; try by smt().
qed.

lemma mid_out P B m0 r m len k st :
  mid P B m0 r m len k st => 256 <= st =>
     0 <= lg (len %/ 2) <= 7 /\ len %/ 2 = 2^(lg (len %/ 2))
  /\ k = 2^(7 - lg (len %/ 2))
  /\ coefs_at m r = reduce_tree P (lg (len %/ 2) + 1).
proof.
rewrite /mid => [#] hr hB0 hB hP hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
have e256: st = 256 by smt().
have ek: k - 2^(7 - l) = 2^(7 - l).
+ apply (mul_cancel _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2.
have eh: len %/ 2 = 2^(l - 1) by rewrite hlen -/l f6 mulKz.
have el: lg (len %/ 2) = l - 1 by rewrite eh lg_pow /#.
rewrite el eh /= f7; do! split; 1..3: smt().
apply Array256.tP => i hi.
rewrite hC // ifT 1:/# /Rl -/l.
by rewrite (reduce_tree_step P l) 1:/#.
qed.

lemma mid_inn P B m0 r m len k st :
  mid P B m0 r m len k st => st < 256 =>
  0 <= k < 128 /\ inn P B m0 r m len (k + 1) st (st + len) st.
proof.
rewrite /mid /inn => [#] hr hB0 hB hP hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hlt.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
have hjb: k - 2^(7 - l) < 2^(7 - l).
+ apply (mul_lt _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2.
have hb := blk_bnd l (k - 2^(7 - l)) _ _; 1,2: smt().
by do! split => //; try by smt().
qed.

lemma inn_mid P B m0 r m len k st jend j :
  inn P B m0 r m len k st jend j => jend <= j =>
  mid P B m0 r m len k (jend + len).
proof.
rewrite /mid /inn => [#] hr hB0 hB hP hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hje hj0 hj1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
by do! split => //; try by smt().
qed.

lemma inn_step P B m0 r m len k st jend j :
  inn P B m0 r m len k st jend j => j < jend =>
  let Q = Qt P (lg len) in
  let M = mont_int (tw32 (zpow (k - 1)) * W32.to_sint Q.[j + len]) in
     0 <= j < 256 /\ 0 <= j + len < 256
  /\ (coefs_at m r).[j] = Q.[j] /\ (coefs_at m r).[j + len] = Q.[j + len]
  /\ `|W32.to_sint Q.[j + len]| < 65536
  /\ inn P B m0 r
       (storeW32 (storeW32 m (r + 4 * (j + len)) (Q.[j] - W32.of_int M))
                 (r + 4 * j) (Q.[j] + W32.of_int M))
       len k st jend (j + 1).
proof.
rewrite /inn => [#] hr hB0 hB hP hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hje hj0 hj1 hC hlt /=.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
pose jb := k - 1 - 2^(7 - l).
pose t := j - st.
have hjb: 0 <= jb < 2^(7 - l) by smt().
have hC': forall i, 0 <= i < 256 =>
   (coefs_at m r).[i] = if i < jb * 2^(l+1) + t \/
                           (jb * 2^(l+1) + 2^l <= i < jb * 2^(l+1) + t + 2^l)
                        then (reduce_level (reduce_tree P (l+1)) l).[i]
                        else (reduce_tree P (l+1)).[i].
+ by move=> i hi; rewrite hC // /Rl /Qt -/l; smt().
have := bfly_step P (coefs_at m r) B l jb t _ _ _ hB0 hB hP hC'; 1..3: smt().
have elo: jb * 2^(l+1) + t = j by smt().
have ehi: jb * 2^(l+1) + 2^l + t = j + len by smt().
have ez: jb + 2^(7 - l) = k - 1 by smt().
rewrite /= elo ehi ez -/(Qt P l) => [#] hlo0 hlo1 hhi0 hhi1 _ e1 e2 hq hnew.
do! split => //.
+ by apply frame32_store; [apply frame32_store | ] => //; smt().
+ smt().
+ smt().
move=> i hi.
rewrite coefs_store 1:/# coefs_store 1:/# hnew //.
have ->: jb * 2^(l+1) + (t + 1) = j + 1 by smt().
have ->: jb * 2^(l+1) + 2^l = st + len by smt().
have ->: 2^l = len by smt().
by rewrite /Rl /Qt.
qed.

hoare poly_ntt_tree (P : wpoly) (_r : W64.t) (_m : global_mem_t) (B : int) :
  UMlkem.f_mlkem_poly_ntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = P /\
    0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _r) = Array256.map reduce_coef (reduce_tree P 1) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
ecall (poly_reduce_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
while (v_r = _r /\ to_uint _r + 1024 <= 18446744073709551616 /\
       0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B /\
       frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe /\
       0 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
       to_uint v_k = 2^(7 - lg (to_uint v_len)) /\
       coefs_at Glob.mem (to_uint _r) = reduce_tree P (lg (to_uint v_len) + 1)).
- wp.
  while (v_r = _r /\ UGhost.safe /\
         mid P B _m (to_uint _r) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)).
  + wp.
    while (v_r = _r /\ UGhost.safe /\
           v_zeta = W64.of_int (tw32 (zpow (to_uint v_k - 1))) /\
           inn P B _m (to_uint _r) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)
               (to_uint v_jend) (to_uint v_j)).
    * wp; ecall (fqmul_h v_zeta v_b); auto => /> &hr hsafe hinn hlt.
      have [#] hr hB0 hB hP hfr hln0 hln1 hk0 hk1 hs0 hs1 hje hj0 hj1 :=
        inn_base _ _ _ _ _ _ _ _ _ _ hinn.
      have hjlt: to_uint v_j{hr} < to_uint v_jend{hr}.
      + by move: hlt; rewrite ltv //; smt().
      have := inn_step _ _ _ _ _ _ _ _ _ _ hinn hjlt => /= [#] hj0' hj1' hjl0 hjl1 eA eB hq hnew.
      have ej1: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1.
      + by rewrite uaddc //; smt().
      have ejl: to_uint (u_add v_j{hr} v_len{hr}) = to_uint v_j{hr} + to_uint v_len{hr}.
      + by rewrite uaddv //; smt().
      have azl := addr32 _r (u_add v_j{hr} v_len{hr}) hr _; 1: by rewrite ejl; smt().
      rewrite ejl in azl.
      have az := addr32 _r v_j{hr} hr _; 1: smt().
      have lA: loadW32 Glob.mem{hr} (to_uint _r + 4 * to_uint v_j{hr})
               = (Qt P (lg (to_uint v_len{hr}))).[to_uint v_j{hr}].
      + by rewrite coefs_load 1:/# eA.
      have lB: loadW32 Glob.mem{hr} (to_uint _r + 4 * (to_uint v_j{hr} + to_uint v_len{hr}))
               = (Qt P (lg (to_uint v_len{hr}))).[to_uint v_j{hr} + to_uint v_len{hr}].
      + by rewrite coefs_load 1:/# eB.
      have ez: to_sint (W64.of_int (tw32 (zpow (to_uint v_k{hr} - 1))))
               = tw32 (zpow (to_uint v_k{hr} - 1)).
      + by rewrite sint_small //; smt(cq_bnd).
      have [eb hb] := sext_sint (Qt P (lg (to_uint v_len{hr}))).[to_uint v_j{hr} + to_uint v_len{hr}].
      rewrite azl az lA lB ez eb trunc_sub trunc_add ejl ej1.
      have hz := cq_bnd (zpow (to_uint v_k{hr} - 1) * 65536).
      by do! split => //; smt().
    auto => /> &hr hsafe hmid hlt.
    have [#] hr hB0 hB hP hfr hln0 hln1 hk0 hk1 hs0 hs1 := mid_base _ _ _ _ _ _ _ _ hmid.
    have hst: to_uint v_start{hr} < 256 by move: hlt; rewrite ltc //; smt().
    have [hk hinn] := mid_inn _ _ _ _ _ _ _ _ hmid hst.
    have ek1: to_uint (u_add v_k{hr} W64.one) = to_uint v_k{hr} + 1 by rewrite uaddc //; smt().
    have eje: to_uint (u_add v_start{hr} v_len{hr}) = to_uint v_start{hr} + to_uint v_len{hr}.
    + by rewrite uaddv //; smt().
    rewrite ek1 eje /= zeta_word //=.
    split; first by smt().
    move=> mem safe j hn hsf hinn2.
    have [#] _ _ _ _ _ _ _ _ _ _ _ hje2 hj20 hj21 := inn_base _ _ _ _ _ _ _ _ _ _ hinn2.
    have hj: to_uint v_start{hr} + to_uint v_len{hr} <= to_uint j.
    + by move: hn; rewrite ltv; [smt() | rewrite uaddv; smt() | rewrite uaddv; smt()].
    have ee: to_uint (u_add (u_add v_start{hr} v_len{hr}) v_len{hr})
             = to_uint v_start{hr} + to_uint v_len{hr} + to_uint v_len{hr}.
    + by rewrite uaddv eje //; smt().
    by rewrite ee; apply (inn_mid _ _ _ _ _ _ _ _ _ _ hinn2).
  auto => /> &hr hs hB0 hB hP hfr hsafe hl0 hl1 hlen hk hC hgt.
  have hp := pow7 (lg (to_uint v_len{hr})) _; 1: smt().
  have hgt': 1 < to_uint v_len{hr} by move: hgt; rewrite gtc //; smt().
  split; first by apply out_mid.
  move=> mem safe k st hn hsf hmid.
  have [#] _ _ _ _ hfr2 hln0 hln1 _ _ hs0 hs1 := mid_base _ _ _ _ _ _ _ _ hmid.
  have hst: 256 <= to_uint st by move: hn; rewrite ltc //; smt().
  have [#] h0 h1 h2 h3 h4 := mid_out _ _ _ _ _ _ _ _ hmid hst.
  by rewrite shr1.
auto => /> &hr hs hB0 hB hP hsafe; split.
+ by rewrite /lg /= reduce_tree8.
move=> mem safe k len hn hfr hsf hl0 hl1 hlen hk hC.
move=> mem0 safe0 hC0 hfr0 hsf0.
have hl: lg (to_uint len) = 0.
+ apply lvl0 => //; move: hn; rewrite gtc //; 1: smt(). smt().
by rewrite hC0 hC hl /=; apply (frame32_trans _ mem).
qed.

(* ------------------------------------------------------------------------- *)
(* Main results                                                               *)

lemma reduce_tree_spec (P : wpoly) (B : int) :
  0 <= B => B + 6 * 3329 < 65536 => cbnd P B =>
     liftw (Array256.map reduce_coef (reduce_tree P 1)) = ntt (liftw P)
  /\ forall i, 0 <= i < 256 =>
       -1664 <= W32.to_sint (Array256.map reduce_coef (reduce_tree P 1)).[i] <= 1664.
proof.
move=> hB0 hB hP.
have [hb hl] := ntt_link P B hB0 _ hP; 1: smt().
split.
+ rewrite -hl; apply Array256.tP => i hi.
  rewrite !liftwE // mapiE // reduce_coef_sint.
  by apply/eq_incoeff; rewrite /coeffcgr qE barrett_cong.
move=> i hi; rewrite mapiE // reduce_coef_sint.
by apply barrett_bnd; have := hb i hi; smt().
qed.

hoare uagl_poly_ntt_h (P : wpoly) (_r : W64.t) (_m : global_mem_t) (B : int) :
  UMlkem.f_mlkem_poly_ntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = P /\
    0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = ntt (liftw P) /\
    (forall i, 0 <= i < 256 => -1664 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] <= 1664) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
conseq (poly_ntt_tree P _r _m B) => /> &hr hs hB0 hB hP hsafe mem safe hC hfr hsf.
rewrite hC; have [-> h] := reduce_tree_spec _ B hB0 hB hP.
by split => // i hi0 hi1; have := h i _; smt().
qed.

lemma uagl_poly_ntt_ll : islossless UMlkem.f_mlkem_poly_ntt.
proof.
proc; call poly_reduce_ll.
while (0 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)))
      (to_uint v_len).
- move=> z; wp.
  while (1 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
         to_uint v_start <= 512)
        (512 - to_uint v_start).
  + move=> z'; wp.
    while (1 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
           to_uint v_start < 256 /\ to_uint v_jend = to_uint v_start + to_uint v_len /\
           to_uint v_j <= to_uint v_jend)
          (to_uint v_jend - to_uint v_j).
    * move=> z''; wp; call fqmul_ll; auto => /> &hr hl0 hl1 hlen hst hje hj hlt.
      have hp := pow7 (lg (to_uint v_len{hr})) _; 1: smt().
      have hjlt: to_uint v_j{hr} < to_uint v_jend{hr}.
      + by move: hlt; rewrite ltv //; smt().
      by rewrite uaddc //; smt().
    auto => /> &hr hl0 hl1 hlen hst hlt.
    have hp := pow7 (lg (to_uint v_len{hr})) _; 1: smt().
    have hs: to_uint v_start{hr} < 256 by move: hlt; rewrite ltc //; smt().
    have eje: to_uint (u_add v_start{hr} v_len{hr}) = to_uint v_start{hr} + to_uint v_len{hr}.
    + by rewrite uaddv //; smt().
    rewrite eje /=; split; first by smt().
    move=> j; split.
    + by move=> _ hj hv; rewrite ltv; rewrite ?eje; smt().
    by move=> _ _ _; rewrite uaddv eje //; smt().
  auto => /> &hr hl0 hl1 hlen hgt.
  have hp := pow7 (lg (to_uint v_len{hr})) _; 1: smt().
  have hgt': 1 < to_uint v_len{hr} by move: hgt; rewrite gtc //; smt().
  have hl: 1 <= lg (to_uint v_len{hr}).
  + case: (lg (to_uint v_len{hr}) = 0) => h; [move: hlen; rewrite h /= /# | smt()].
  have [_ [_ [_ [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts (lg (to_uint v_len{hr})) _; 1: smt().
  split; first by smt().
  move=> st; split.
  + by move=> _ hs hv; rewrite ltc //; smt().
  move=> _ _ _; rewrite shr1.
  have eh: to_uint v_len{hr} %/ 2 = 2^(lg (to_uint v_len{hr}) - 1) by rewrite {1}hlen f6 mulKz.
  by rewrite eh lg_pow; smt().
auto => /> len h0 h1 h2 h3.
by have := pow7 (lg (to_uint len)) _; smt().
qed.

phoare uagl_poly_ntt_ph (P : wpoly) (_r : W64.t) (_m : global_mem_t) (B : int) :
  [ UMlkem.f_mlkem_poly_ntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = P /\
    0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = ntt (liftw P) /\
    (forall i, 0 <= i < 256 => -1664 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] <= 1664) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_poly_ntt_ll (uagl_poly_ntt_h P _r _m B). qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemNtt_UAGL_Proof.ec ◇
║  kapsam ─ 27723 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c769ea5659fcb037d2f8670a5ad3aa59781abe3a30ba9291af60d0807df74fd8f66b37a379930182e752d9ee5cebca16904800a07c1d9cf7a03e42a61b6e040b
║
║  e8901326fedaac46a062464872c03fe7041051d7eb22b2e2be6de8c0c66299afd9b26f5af1539a8caf0efe5cbf48f2578c0309c8db814b3fac92ab251430861a
║  26743477bbb584d84c6c4dbd5c36240b611f78fd29129b27dcd055105571ddf76906cea18b4134be65d4ca2c044775d9b6589863117a905c6eb2582318ea227e
║  a1e71274456323fb0ed9d616e74bba8d824950e2e491f3f13c549773cd3b07b17e89ce2e9f6ac9d774a4a4f789f80e91e8a9ff2dbc2f82363a7deb3701fdf28a
║  0cfad18a83c699de9ef20259200fb86c89351274cc6769ce4c722a54d322aa264bdbadff059bce2c11008253844db4cd81025302b7e6f27997dc720e543a5c04
║  da01aea4e3fcc1467c8603fad50a50bb4a249517b2c9cdfed7417f1df82248c3d6bfb7f189a98031c6efa97df6401abeb294d8c3c3984073c1ed0892d6b64da5
║  bb89005af0bf852299c8df36f13f99cbe24c977a3274da71500d9c014297542f45856ec1f735d61dd10c5b39b5d229f5e236ec7484699eff5393433dff739b55
║  66925855af87a61f864f35e56bd03c4aca0272595f3d38126776c5ad88b531fa29cd60cee486ee35dc389e3e72a88283e949685667667e9709726505f888d81d
║  b17ab25f6cc4ad09de433f08625324b1db54fd83804b5df4a2d4c3ea64125e3cd6b34ec1a792d26dc83efdf5c92aa4ba2e7702620b52f5c0efb1d023a8184c46
║  b051fda2971e07a786a21e10e875f0cb0fbfc571a12f1429ea2b84d59700c473f56f70dbc79fc6c6a95269c772cac0f573a747b26d5dbc92062cef9685dfc3b9
║  5fc27f434c4a6f376449edba190b337c9304d0b7e6c20692ae5440880a88c25efcb1763270419c9c660b68bb7bbd8d9b48ae8ed8de6ec63e607309c3605cab54
║  f993c116e491f83752d6745f8ead1755d8beb518576e3dfdae7c856219700926cd90e0a80892b5b548ba28564aecf029dfb7b20b5cf5817d365fccbe12075333
║  63eb2e76c97968aa10fd99a787b27e745c46096596f7a2008e518c7e85cb4a4b32bf5f304864f8b44d2730b7b0931d0ef167ef2f33de647631cfc5e5a6bfbc4d
║  65f84c5b30d1fd3b0f152d9405d98893eb8076a7eb91989b90072c108957c6ff0b8e63fa4a2c4b5da068368811a723b296f0980b1b6a8367825f2ab5ec235f6c
║  8cfe8820707801790b5e749b48c3cdeba0866ffc4d0b0e0fd076a58af685cd2838a24b10a087bc1c484792b66eb44c291607db08d6178edd3b25175c232b2532
║  0bb6c8699a680261f51efcb723db5003e212f55abce3b15024c24bb894006cf14201d27a2cabf1f49817a450a4f2e847dd8c0d0da741f6485f5fffd462ca49d4
║  277254c6211b3876b95274b50ea51c7a83de500d266eeb7d211f9536f2de823d7d0d29040d9ce51799d4b62e113915474f8efd5e57fa923659e7eaf75e9bee73
║  1f65d388387df62f03f0800827b33dd813b891264cfe060937acb805bb8dabdd627fe41ac3ebe44429bef92f8f6567217d7511228c827bb2f01129c5d93f0a82
║  e33870d816bc6fcc31c8e3331365d4266816f899d4c0abee22a017ebe6280a513e69180d139750475e90d62eafd5e54a4d62370af15389e9673df03c59acc3fb
║  d6666e35d730aebbcc486be302ea74213567081c89fd694a3afd14e141bfa94b56d948c1de95ed55df51e381fe4d639a2dbf926a3ad02bd2a7e46bebdc663c61
║  29124250cc95dee1eddc7ed1785f436491428d6b46f1ddf2c5490153025eecb43bcb42b8d48f573fe22bf5afeba26dc9891426c95f4298f5b7750ca5d78da416
║  aaf721fc8d9c35779e3f00593163d09d14b022802687c31fc26d81d8f87a53118051e9926b8eb4ea6ca660c70ce0af9901a30dc69aaf2497f1fe54a50b2200c1
║  78aabbe02c8616db5628a3282b9c99442d9b83b58e73a06e00ee88d109aefe97212289e49f9cc5514416850c426d05eeb67bfb540841044f7b7a66c2e7870e40
║  26198fe98c1b5261a0fbde8ade248f484bf968e0c0a4ab8864eb08e88bf9e2393308daeedd36cb14612c27374229f867c6ab02151c83a055f6df260758a776d2
║  32c7294b0072138d3c0559b40768a7b3e19cc40630adf0237020ff942162ff8b4c9a98beac82ee1b6c5608a0ae24a076530a51b9e1b8e8cc3b364d88ec96778c
║  4738d06afa2ca74267d61bbd5d533819f271aa405ebe362fea1ea1b16bee18214a65994249ef25c6fe2433b1dbb3d011c0fba80e69da0b5f09d687e2ba5e9ba1
║  3db29158053ebfe60bcff12b1a634087aed626426984516cb73f6cbb4868d0fbdf1b8f48e06ab09b8645fa74b9e1f9e0534a7e2532478ed77360a7dcdffb2986
║  dd2ca28cfd3704e2e4bf5a3a89ec388c99234fe976044898dd4e6a3903670143eade0ac46727c248f910ebe8a257deb44bb4958539cde9562154e78651b3552b
║  7d56a7062c51802a715c24ae2847b6a9bafb3b6312b0ee90d4b54180954d79c8f8c06777d7b65f5f3df1be0e9ce3d3976758cf5f98f634b185f84265828c400f
║  c98548ce0d3d858dc95d73f503f507abaf0914e34ce1dc76ebb9378e38d3a92332e3cedd829184e8ae51037eb85b248210569023325ef1077ee9db03d50e39bc
║  f7e9af64ff62fd31ba298bb9eda8dfb4fb0ed316b5f490451ee56dcdfc0307886aef4a678600a9b623a3c72adf47f296d65bb844a79509ba491edcacc05eb8d9
║  e29da695e713d43aedfcd9fae9183174012a01ec1ffb3fd145499323faea5f532917cddc6c6e02ea1e836e254be4e1391ba02d0d527fe2276bd5f421a2f1b2ce
║  0764b3b64040140fb064f4589b4ec74aaf4199eae0fdaec7828ffe4a9c7aaba61ab98dea042c3f8d406720ac683b57319b02f6c3eabcbc41d4496ddb87dcb890
║  e2dffa261be546a7bb07ce642e118954cd2841dec1a6c397593c3907af701f59363159b8fd2b944439508179fe730aa0fa10133b4f2e7ac9c332b77d5e001a4c
║  a1c65aaabbb2cc68f11218274e10ce0f69e6d09098437d960d03254ff9709a383e82efc1a0008575e51fc6cf4fc90b46f901dbede482028ce7e685fedd5ef482
║  130e55f85362bf32cd71adb49c9f3e7b7223a5449514205c085f0311dd24a68f16ab3e1bcf205d1d70e11205a86d4878883d34ab135af7c690e58ed71c2aa236
║  fe1297bcbe0c1f064a99a04048fd1dde037b746ebae9ebf454138c9685f14bdc426c1c8e093dd8bbfde7ec0bed1a485d4f639c499e2a8fa2f91bc609ca5100df
║  e178b6190620ca445f9b6e943af66a12b47f5d3e06ddb0cebaeec7f60673936bf83113d69e6bda82ff341e3812ec55e3ef023a32caf249b596d745b8e7209eda
║  0178f83f01ee5ceea5800470b73579e1d332982bdc369d6a91521a2de0682297d1f0fce9708e05e0b1b7c8cfb15b55c5a9a8636eb0d39488965b8c1c8c68d905
║  7f6ded81be08ba427e5e8d6a0b5e733953ccaba8cc77838cdd958e0ae8103a6d4706ead1e46bd4726335d02406cfc69b1a0e5f101e7c5a728ae230d9595c8527
║  93e6c1a2e760a4da76555a0213697c7dfbfa08e79ec334b0d9216743063b73e27fe2673d00dfded1fe03d911ef0d809c6cb654be8d2e1260c197a5df01d42bd9
║  3de84bdab60b9ee4cd4aa92d3bcbd5144219145b62afcb7bed731488ddda1b7db2eb47ed6e9b08d1d8a27cff03fe391e0823aaf2c33be2f9fa7c4ceac5bfb32b
║  d110cdb6ee2625296f03fd5dd0f0134b7e1f3ae0d82ecd604f27ab3551f5fac95209cd6882485e0c2eab7e80a65da4c6cb97b839b91a8562c4f80a3d36d7cca4
║  89a2ba22fe9c769383c4446b9785a1dae04008806c77041518d23775a38d8969541f6e0cb29249a946ff1c0acd4c2adf8ecd2e455fdd22145036614694ba92a3
║  3de029c35f66436b3ebebfbba461fbd866b42e233b489b836dea15e97299e5d690f85eb7ec754ad5e80aee358a2c3e5cfd67c94a4e5418a8a6f008ea1455f6c2
║  7a0a6ec4b7e3e357ca06cc7971fceeee6a822818c0ba7403f539568e91d503019f1a8b151757de0659c040a313f7872a52f4cdeba8536e22246c9e1cbd8aa196
║  45b7012bef98008ac8d072238abcfbae0c800aed56d257490b3d1a005ea7226d3c4462faf988f4c2458bf14ed2d816fe5a1ffecea01b567036a2c02a69040554
║  183ed86071de761f86ea0910a9194262b792fcee755f356b344de96812615d58a3ff0a6e2ab00d43dc64a61060ff3570dd23344d7618df51ba51e40c1afe5572
║  2a31aa3163787ee79174625c07704a58541010126468f41398c7ab497be641c1eaaf65dab1341214882239253a01b607be459ea33c7b3035393132fe386c5d7f
║  55ea789c61f1015314e1fffe1b97ea6ce1f147ef64c0c94e9a35276ae5f16150fed9acd886f9b0cdec853901b0716eb1f720b8da80675189692b5d66c98a17f8
║  e84fee0e556f5930eab1a908fa563c80532ee34c53f0b77967732d3306dccca4b7a5fff1af2d4c134c5ad5b831e835f21ab49901b9398e7340145dcf2e8da82c
║  0d4353f0763d6520c4fc4fb7bc17c9f01eabe90b84476c51d860f8b82ee0400521f055570c25e9aae3685d2ae238f1fd8ee70a1dbdd68f8db1553b2f8769e0e8
║  af5b5a56b404dd1a313a043370c5ab5282791f2fcee854aa8cc9f615e8a064abd07098f7395d87994576f61183f5e94e936bfa53c5f9ebe1758bd086d9d3686a
║  ef4864ab4edd1112eb0811db7e85957a3b648447000f19ffffbedabf9e092830219b40b2cc74debdc759ab4831a6beb9f3bb590eacb7c87ff47d56dd23858177
║  02f6951750a4b955d431123eefe4460d03b4c8971c28d853057f63492f29edee4e11eb20306723c35d72fee979c01bf057dc0d0d13aec61292f7fdf94dc68203
║  5fff0dc14e95e478eeeeec34df932d5a5372ce51868c5b67ed039ca57cae6ab9fd3ee2738cb49677d7844d50fa043fcbcdf44f91f3bea9f1ffb28afa4adef0ce
║  b0f7873a4e45fb8077f479c27914896c50775fa93a89875334562bf27148fa5b5c37edb90c0720118e85a48f12417ae958dff87440927675f8384d59c20389c1
║  17fce4bd616659e73b903f5d70fa3dd38a162c2542bafbda293719390cef373bc5c3bfc91f9de2fde8e65bde00484a6ce6c07d97000b562671f1c697ef1fa820
║  f84903f200807657765e01c94601e61a685e2415b4bb02e5cdd954d3902dca73f45ad706608d82dd9ce5abe12d985ff84ad77f73757f9898eb137ee49f7d9f89
║  b70cb1e9604f352e32289e75018f2cb1790d32abaa82c08e20c2ead0f05bb612e2d0e8edbf174d56cf08b90086dd4ffd7b5afa54fb5cd2feccc50af20f29a74a
║  135da5cb3fe322058a4cb9f8680f704db2b454a42e36e5211eec204f676ada070ef15150794bf206956536dfa294e7bcfb0193a7bed29527f03cc0270780bd7d
║  4eed709459abe3724741d116f03db3edaf33990b8eb099498ed8a921b64e1b58c04ec459f5c175b7acbc26b60f9b351fed16565d20118596473ef6d1ed3c594d
║  4894c84c0548cf1930870453315928cfb138aa3e7e1a57762ae4e4f30e40688f24bf0cef80bdb405ba7dafba7761616c4cf19e8df0be512957ff4616a8c6a1e7
║  e626be37a5e624b97374c2e80cc91e5638850f013dda1498052d4b7c3f6db19cc082fdaf3b59d57070f8f7ba8cf43f44db98278038188a2330e2895c7c4bb884
║  8056a585187ffa2c75ce38a8237661dffd96e2d2b1d7a01ea4d1aafa8a38cf85e1883caa363b2b2a4be570090c9d55b1da60c44069ea3b291c0efc0afbb23525
║  e8e2034c184ebf2c965cddc48090b711e5c120cf4f66f0930d1e25a307e11e4720ed3e4985bdfa4d5ca96149d67ba53321117a545c97036842944836032af8c4
║  474ce47b8372ad7b479b4582c3d3d08d0f1cc0447ad1ddcb98c68eb6439a9141759781680da6871b198b71c271288b201548c0db7e0506542f16818da6c94a8f
║  cc409104d4d97687522abda84556d0c7b98e3f45a075db37f439b0f7864dbc1564be4be05f67f3b2bbf663361c59586227b0fac4a8ba5e38cabe5e3a236d5294
║  c3b6ffdca07898ab7b06a4071f9d08b2c933f1d20fe40eeffa021e82f93621cfd443d551970763ba6b8234420b33876b2ede0bbc9439ea74838fbebf5a98f166
║  3a44197e748e1c64a7bef017c47e04517635229da3e49eee41f4c71ce47e9ee7d2255430f871a665dd4de830bb79533829be8ec56c3c2bbcf1038bf66990b206
║  cddee258edf7d08cfda57d348bdc7809c93e89ef1d3b5bff5ff3c018c02e49a9d8b20a23b1426711d923c51d841e2ab1d1ecba336a7b0e5225f6a1c92f64fba3
║  e73832f80069adc4efe660d16740fb8f25ec48a8ee575f86b639a1a0a80ee5042a8448bba2589437f09ba5ad98f537d8b185d1b49511313376bf3ba14a4492d6
║  83c3c5c7ced7f618757e81a1afeaff1a1b29608ec1c5eff2000e3055a1afc0338ba7c81a2d555e6495c7eeeffb292c3558aabccbeb223141435a7d909296c5e3
║  0000000000000000000000070f181f232d3540
╚═══ 1 ═══╝
*)
