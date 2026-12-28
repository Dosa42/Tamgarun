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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e383799d4d491b545002f8459f763b2dd290447764b895dce41a66449419b987acaaea1c0dd142a463cfb4e02aeecaabd55f21d3426988521358648cd524d50f
║
║  628a5b672be33c1a18dcf8bc8195bf89e311db0e8f1c409a4be97dca38ccdcec9e9f0e2806b99beb08d72ca1c6fc21bafa509db07ef742e56329637b9204ce66
║  f65befd262c8cd0ff62a6cf3fef6e3bcfe289d26d9eda3a9962969bba561785fca0b59f37593ee6abc76fc8476244395b9f54d2b071b5e4af6c1ac099b2dcb0d
║  c879a0e5e772cd6398e4ee6996dc899ae9633565b2be096453d8625c1b5eb6df2d09c172a23bd054fe2366a79e4f3420916143a6f87a10c4ed9199a7335472be
║  f319ee16d5a7328952089c2bba647bd69ff91cbe293e980dabea535d86a6146b3f2600fdc8f0124b844a1d5589e6917754b24e17806cf5f98bd2781419ac08e7
║  75aab9ea594daac622b22de179fbe6ac60cf3a6c11006529cf3d38717ecce0cef392822e99c380ca44df2547115c6ef2d0d89913b7972a1d65ea3f7d5934542b
║  6de6e2e125682964ebd064626d7ba2cba7d88faae5b533ec8fce3b9a9f1722289a99ef68234b947d76db465610952dcb6bf83492e3b844086c4938a43e9ba814
║  3429ff607a142ab80e0e87f715780b1a680950247963542f98b101675cf2b159598ba6a4142e0ba58ba8eb8df12df557db079bb66231e4a05959177701618542
║  f70081dfdf3156dd203222df5680108827c898f95873baf220ef52a58528611f9d7b20fe0e5a7181801150c43239c49db75b777c0973d24144de328b7586cd18
║  9dc1f2e397ba4eef383d83016edab0d9d1b1049222706a7c91b59e5a87bdd98b50d665c0e80bebbce75bdcc84046e0db5ca2698458d95a78042295f86849ffa0
║  251f59372b2da297b471c55c7ac4a24180ee332e68c7fa4aaefc46bb8d6a511b418a3f82b6c374dc3c583019aaff9c989aeb5289e1e11b4e6e3f8352fdfac2be
║  570c83730956405aaeeabb2e4a674b22784e3a6293271db85a45162d526b26a503d43ee3b5516aa7695543123ee59270c810952f1072bb67d69361144a872ebe
║  2530dbdda8ec5114c3e4b9e847b169b52ca1f2274f97efe1a8c4e1dad17d41965c0299b4ae129738a0bf5d142764f269aed526a8d2509c0d5afb066a58c08fae
║  aa7dad26e9a31c7e9d1191a9e549f27f732eefcaa0ee7b2c696f63d3371ffb72e88aece729243821335de3b9ca13bee569e643d35503ddfda27763f772d3bc02
║  c505a3e58f5c1243b33fa4b40ff62149eb368cf938e16b36da6173b09548bdc962ecdfc83692baa10fbf3788752ece70f029abc5323baac7eebfe71619b8d49b
║  d259419fbcba93e0444217a28d6b56b87a934caf930417d5d52fc8c08c8180a99bdcc230d625532545ed4e6eb550e438db2ea4c072f201c23d9787433cabc564
║  e83fcf5a81c9046994f540e863ecfe4a3fd95ca29260b94c09f320ee25a9e56891c96649284940540f4c38893425aaecea377cff638093269eab43d6cbe90f82
║  e1764a9fee8effbed04f924bf1f59d26b335db13d5d65efc29b67c7eb32aade1b88d0be35ee44c688a21ce06cbd19ea8d642297b8b1af2fd23f82fb17bfc6f43
║  7957ab1e5a64767246421a326d239cb10e86269a9e9370dd04a165c18e1b37cb89e89893993973a81e7914ff610db18bcc4cf140acf44bad12eb03593f7f7e4d
║  2d101f25cfe67c323312dacdcee540578cb0e5e80b4e52d8374b74864777e77e3b1bdfa546aee09f051251cf8f5f828a2e2fca99b97d84cea940d95c66a1e754
║  d43882bc446778d68fdd83ea2a8585ee0348e8a5b0d36ef36f1281bacfaab85eaa08942096035bf873945bf6b505d37353483cb1e957a27d6e2eddddf496627f
║  74c66b35dd7ac9bec2ae8aa9b92dd6bbe78dab0d9c6846aa80d6375cf519506bf1f96b133e607fe671e8d5b62471789c7b924b5470bfb5aea0515d445bcf536d
║  f20f30b654b716a78930caa50ec3b5b3be2ffdc917246c32d65b1dae767871af896457fd0c0a09d418f7e6f02b10cde7c8d87ac40ca7efac0e7551e14e189005
║  f072956ba662fa44bdae95945d7b5df7f16b548f9b75fef03675c72a5d929f58cdd4d0c29118ab07342981a3f1204df7431f9e313bfa74f511b688391c577b31
║  687201ac8432c0359e7bb22a4727f27a8cbc7de9b0e7c295688553fd7d3c6d3ba49a21f7f79ad549f878e3ae73865820fd94991e2b3aab3e49b4ad4572f9c0fc
║  af7a3259d63357cca2c0965ae2aca7d901b30e04b19fd335f857cce458b9af0706dcb9935496af0fd29fb5f6c22c7802d3eefc29deccfa446824d358f4f6d422
║  4f3174e29cfe4b93b66a1d724b5e255daa87e767f99bf607c1e52e7bc7c45747dc87eff229e72ec2ff5512379bad2bfeb448301d8532ccc45d736dfb02152ce2
║  92ba11de2f92677d15ae566dd2075f5dc097190656492cbe4fc6409c934719fa4015866d0842109fdcbe38a9344a366a6a560cd8080b506ea16dadbd7ff70cf9
║  805424b5a69e77c8150811dceee21b1ef329e6b987915ff7783c9c26eac25863371310ebafdd52533c274ddbf0bb2d8fd76bbe9086b92fc65bd1a90b897986fe
║  9671a0010bad2284f575458e3b2340c8c7fc95984dcc0ba25f37e6354fe4af34db22c7db028b132b25b311775c0d07b40dc1a6a0f0250de1e70a8a5fdfea7eac
║  5e73ffd24b9050f0f59f00e0cf37b7099a3c498d70203f4be46c1f0bf653e9ef8cd7c81dead42f1a4b52bd24f1e088b17c7fd8eaa65f8a9ca933a001b68b1f56
║  a189f449953b49e03510d59315f709af629270b2082d41864b193bc7d76eb7da198052cb8ccc92f40668ab3f1e177088e448708906d1dd841826bd0d65e3c639
║  9393d410bc0f616f95704b601b64ca07922d07bb839fc04c1c2cc9ecf41b624d929f497dbdb628c5ad36accd0df2a60eab2ea871b26006c82560d28feafaff49
║  61ada4b3c362608731d1547060ce5b49c8ef25b71bf8c4987ba11776ba4d05ca813f42ea867b0525668e3dd52849c7b804dd10936cc80bcbc30212ca231a74f3
║  b13ccc276b7ae864cf159663a04920307097b9e222ed7288cf637ee9f77cda330cfccb919ff5917729f1217aacddfbb00291929f6e17611af7c2fff70a1d2256
║  4774e3f102d85857d1c31bd767073e7483904f1990c980759eb18ff6ba8411de2b22e1446592debfb4f472868598955882bd98d482c01eb2665d8e72eaed570f
║  5e505d3892ed7e449ae846568ddf91a6c2851d80b6c296b8185e78f5bf0de88795bb22f64a4791efa82b77d9630944c521678f80c28a0bf7cb504040917bab0d
║  0dccf0a85efa6449e262a291cca37731e1f43ecb0597a2b71b696bc6738e1b9b67c5f45ad69edc1e615c8e598aa84edda549df9daa943b997bf424dd1bf1b6df
║  56ccacde37e2ae713d117bef761cd90a591b1be89fbeb69ce440fcd55af83b2cca6b84e436e54564b2cb0fbf17cfa6e69ed0415dd6648101622a7a7c6489ef29
║  e1165298734e6a20061214abb2609d5c2972ebf798aa7ff42351efcb7de29e9af74df1d9e1299886c6367219a004ba8e31c83343ba2d8dcf124fcf714a41d89d
║  26adc76aa14ee8ad04bb1598eaf4554b6bd2aa572a6b80007e4bc3f9891155bd02aaab437241a56211ea8106782c20b7ef836dc6615d81683b2050046696f023
║  6ffdbd9193b59b690776bdc3cd49501d47d2665fee4a1d914dd1060245dafa60e53c1e042f885677d1ac8ad1a68fa2091673b3c5907b0b4603dc13bc8f190e56
║  59bafffa58bad183a16967e165118f7ca7d69fbcf9edfd3c61c3e285bae7b730f1eaae49a6eea759a73f5fe07fc403c7ee803b0c19ecafee2612ff86cafc6977
║  10073d1bd1d827f5fb7198cc86bcbbd0f2c40214629af7a34d31d1189f978fc89cd1ee00ba670f13e5f5fd0d8a9668405f59aef5d2701f4b0e8339b052532ad5
║  be6f683f6d4f666dc1d2b7d5e995ad5f933d5f985c852094ad329186fa8e6df88011fb21829fa56921cf895d10b5b418789986cc30aa4c37a57497e17a0db880
║  46feda87e2728c25dd7e1123ca45aa0b127d6b98f2a1bde31120aca4d79c683df78953e6f5eb5901a513cc1b05ab461a2abf7c71b9f1743b6e8d781bb4fa1f94
║  6a2ae09c522c240148e4e20aa9e47ca73b3d752e1d86208e3a76c25d8d19c077eebb6413e89e969c12bf9b43803d73c1f3ad1bd23b93f2ba6543d9b66b50e86e
║  78dff983ff691d4bbdfa4be7a9617e0e57f08d11e52a349e9235abd93a906dacb31c439fb5e27729028e4a1e9faaabdd121d2f3935b79386c2d11aeb4163ee90
║  243c4c0284348f5a4c7b00f931030831633428ea846f3b61d4fb1443dada877dd9bb80fca805da5a3dfbe4d110f638a71f4e707f8ad151d7414125e69b6a3e89
║  08278b8ee282905fabbb53c2161fee17ce2827e65ab6610cc56e653f7ec545680eea2ccdbfc42212517cabd18696d65b8faf29e10d6901964a81a84ae7d150ec
║  2b78d148c9391898b71855961a5085d565aa3e778ebadca172b2ae192b20cfb7b2febe121c99e2185993c25840e0e1350b13060950e8647642a9a68c2d976d89
║  a3a90f766a260e2097f7df602e094fb55b324a6bf127e0bcde9cbd03a0e9dc2a0c6707931c2fed0695b17a427fa80802ef3a45e5b0820703e11c5dd44b9be8d7
║  471993d76eb026b1a9df74f8cb99adc0c21217297942cf266fb2530ce2cdbb6c91ea31bce2393910299fdc7384ae8e4fff4399bdd97907af57baa1d5848b9987
║  f3bb0f240616606dbe67fb3e856c7ec796e5d6cd511754ed6b75ddb971cd43f741e67c18acca9f3380cb612428ece917a7b54cfbe9cbf04d2a86fae8e2787ea2
║  886015bc319b95f6474d16ce61feb29ee2a6552f50297360188da3686f17b3162ce5406fa6faf430230ee010d339c8c52adab08baae1f9ab8e92dc912a75f290
║  aa9c4f289f278629ebf9574126d8eefddc2b430ce479f31003880af18bcd7dc2b4fea98494537bf12e07796fe9e271dcfd05cdfa66162a4a8d172449a119ce03
║  b1696505cdbabe31c2c28ca74ac352909f634f6ebea738c72fe62b1df0c342bab50c3dea15335d48763513c7c3a153580e6ce7a8bf396fef39d6d97ac25be438
║  7c4138235083e91c000b4f36aa4b26d5aef053ce137a6115fd40734c3869a43055712df8af4aedb112e47107d6482c8b655cffa3664bae0de95751de01cf7770
║  da16990740cee6b10508f1b804e90bb3804a5d6c7d5b97c3df040b05d60cdba65b3b426cc7a5f878b1f0bdf204d3b3a2fc93524d03d421295116be22046f7f94
║  a80684b62ad5710cb033cd214c0d1efd2cb6750a66ae061122bd546fce842f74a614aabce8c838803631a5537cf2611868970018a1c6b3467bbd7f94903f3f01
║  79d42217f4e286faf4cfdc3308b9c96dabd23b73af71b03bb89f3f1b51ff27f247dbe3aa9b5374e309a819122ff5dfdc810f1223426803eb6f57f5c29e52800b
║  4189e39eed957525302ab1c95a8ac4e4f4465f38526a60946279fe38cc0e2e2253416634a18b23a31e8618891f2ab5be8abbf19bc0c0600f57dd75e63d682675
║  37cbaec40b4c2991a2e4025715f470a69329d36eeee1a39f7cb4521a71eae8fa2bed9a3b259f5b82b19cfe78c954b54f352591cefaecb911a6393f7f507aa818
║  dc39880f9c0202aa06eef35efd703607ec4e83e8afedf5958020d978222dc350cf5e26ac4dde0e9032a100a51c194f3cd74d0360fa56d181fd83060d18124fe4
║  725c4110455d34c39678ecf206da6c65eedb12a518d329d85d9a3b50d287c78603fd2d0b9e58f4bd3dea843c22f435dd88809c485e6d3c118c10463c7c1a8f8f
║  d8f7b87825ed258e03a7ee17023df6deb43282b916cc15c905d7d8cdc1bc4994babdf5662193c6612fee8c9f940493e77e62b2f433951150c55afabcd6c6622e
║  8c186b0fcf119912f55699eabc9c3c579c0001c8f59e59b268a4dfc2e1be3c0e567d3fca3fc64fd183ba9335da32a352f738db300a9a202c50d8aee18186caf4
║  ef1ddd9a1914382db09b51ed8594d50ec9a0b4bc4cf32bfc8677efa7a44c828027778ede5e176a15e6831e9d41977174f3627802ebd14d241ffe3c68d02de5bc
║  b9d074b0162e9408e267f0dacb400df7673e798bf4df88232a847fa50f7bd00ed2f7bccea2a7b8d05829f8e45b93ab1716e219435c1d551637158ba4376db6c4
║  b5dbd11023d9c87a95544a363c6debbb15497ee3368a0ac80d77db3880ea253771ac752ac2c434c3c8d28cbab566ce2eacd05d0799380790c11dea39d2dc7c24
║  31363b1ca14bb854d0d9edd873a8169bf3f6399348e6dbfa45d66540224bf3cd7a10f1e8406f7626748dc6a23aeba91f064c691a09f4bc481c8a1d9bd7ffef89
║  41ba72bf3fd4790946f6d69557bdece922ee33aadd3a8fee7de0110f226bb850485842bcdfce8400ca2ed17c0ad2adba6817f5b60b08049af0e79df3b3d08aa0
║  303970d7e61524334a76b5d7fcfd0d205c6177c2c8e9f2fc0f304a944a568ca2d2f743637f9a9cabd2de066d88ae161fa4fb0000000000000000000000000000
║  0000000000000000000000050e181c222a2e32
╚═══ 1 ═══╝
*)
