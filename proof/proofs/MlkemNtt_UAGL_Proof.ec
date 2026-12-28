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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e0c5e98c46a21b77eb5c469fd79f8adac27dcc32420f5db281a1083e58412d479cce53b5616faba0d3749c3da32e212d0329064d238811d3a89ae75867e3d60a
║
║  975e4e0a5575a353d979bbb715f884e53f692da08751b419ce3bee22d092d3433670dc9db65b07be1228d732b70f8b91359e0c7b056266168acfd8ce5f2ca15c
║  d53540337059f170d095d0999f723fbf96280648ec5ce15618509bf6f7fde8bd27268a316960535c669167279ecbb029125e3bddb7f767636bf48ff5290d13ce
║  a10d0681662b86b37138dd3c4e23b834599f8a8ed83a53d5ba2ce2eecfd387ea712404ab070c11ddde4642a566284a38b059e465726b35ba0e1f1a147361184e
║  1436936811223c28153479e963d2db2a86954a1999d66109eb1f4f53aa9190cfef7c55ac6f64c4a75c22fb6c5cb3404af4d554cf18b3daa1d25f0ec4c7371b16
║  260e3cc0d4939a2a714e3259d4a8497e0bd667e6506fafcf44e8615ee8d40b4014561b62e9b22fcf6b4bbd4ffb7cdddae7fb7a6f24d8e450b7ef592269017cc4
║  3a39c7c2dd53bdd767413ecef61e4f36603d927080efff22e27a645a38965cb2fca9d4cc49b0fa8a4ad15a1a871c5a05856e37150b1494d536267a0a10776376
║  e825a6ec96c5e779ce5e7c3fd2665c8c3a3b11076517fbade449c10b17c407e58506dee4577de8d07fcd075294412ca5a1d5cded86555db8bd527a125ed47ae7
║  acf88b7b54ab31301a6220f7ff4e52a28315745b39d4302520d44a255293501d234b5c446036f57852c75cf1945c7725c5720728c096108a52d7faae5dff1369
║  6172cfcd58c621b260ca1a929bac5c87ca81260253941b90884d8d2c3823876a71f3d00f6368e4751237aa74520ab1edc6fb9c141c756558d5ada0be4f94444a
║  9a6a3cd3004ca024ead698e3d7be41fefa5cb047b6bd01aceccdbbbf66606d8ae43b506cd85a5266b47239a1f40f44dfc252645a439a7b5ac593f2678035f349
║  c498c7ae87184379446c3ce26912f9a7e4c697cd3c94485d44ba7e1595c60090796f1c9f53608a45a95f693c97e2e5ae5c5545a929444203bddbd0da8e24863c
║  4f06c10e7a6bc535278e010ea56ec96b5e680a99c1f54d7cafdbde2c9d2b65b4c29f448cbcef702b78f202ad1337ed363c61d228d62384b0acfe7fd4a8c58b4b
║  8ac5b13d622a9417e8c0422542de93b55536e2b4fc7baf9e757f7c801d0381361dbd195bef0fb73a69917d4e373d04256c28697b5c92bd087531952161d52820
║  6f4dd5b56881c1abdab2fa586e015b71d93547906e35858a6f365bca5e63ce0f73635192c31d11e9b8c7b55054bc0c2d2c7bf7fa111399328abcab3f6e3dd06d
║  2c2a595025f7f691eb8dfc68157051d525953c7233ffbf6d9158c39f65c6de28b64b93421ac362b1d1d9129a00a77d9d6d60fbd762d7e50e4767d4719f018ec5
║  425542f973eb0491c24423375c2c35b8bd23993afabe55d44a11d6cdd4664d6e9a76d8ea49265b0e16b5e637bfef6978762a14117b95ad452c0e6739a3283bf1
║  50abf19320c40c28f220768b949ec8e817e1e2e45ce4e2939230c31c9bf21da14c1dfd7b2488a6d5d0d1df644dceeba371aaac690630269a724ae46cc9bdad3e
║  bd87c482751d26f2e8ac8a19b3f71ef4ae4ccfd9e4e2992cbad72e8d7fe5cf8f89c8ead0ba60a99421222fa1836e4ec58e949e970b9a9ecfd50c4b2426152cb1
║  d9dc7dbee8c74922ffd6b25eb7bef06305351f250d6045092e59caacfac2c37865feaa3712ea591257b4f2c897a13123777e1babb0f0a14e79a93c9cedf64cd3
║  bb40ab2fbac200241165766078e6aee7dcf632bcf622738c740ae41cebbf1c09515b6d8a743b5e6dfaee11e88e74bfd5fc3a8b2125b8ff5652ccf58850274734
║  e4cc38239c224e7558aa63a1af771dbe2b2c0a957850fd6ba837470c2f427d1938340370415e2ac6827c7cb443b8cd3d6bd6c1a5f0792ee0faa4c65254e0be8a
║  3d6fab1ddda3d1e1c97ec5b7f092e25566c51ebe6cb3e9291aa432a7e0d094c4ad3127df1b557f9f91ba6ce3b0d18f0dd8131b462a4b63f720a3a8b0b970d53b
║  595dc635eb35eb2f2c7c53f4f77b7a749193da18d7ff7e082aec4bbf65a1ab1c545316c85da11c30a1e0f559789a7a9f6b99fd97425c411fb411c950fdb89228
║  f23d06783518d24e95a277dcbdb356b12dee8a73ab96aa877ba988f3d46f59c7cc108d21d897d2b7e06d03c041cc8c77d65677386aa165c9055ff969c83c7221
║  6bc661c8bb5d2d93b77dada8fe4a41e7573d33cb28ecf8aedebbb1a0befa11d96414f43ee4255fc2cf5d81c31bdc82cf9cef69904074042faec5ea67de91a040
║  cd03710be3a391256d0c5a3771d53106d20fc565f0fa9ebc6140c5d78193a476d5d6d828e713fe6d3e121aeaa8e2e5218fae5764830b21e83d7251a116dc6219
║  f9acb054dd8992badb6bc39298b917928731aed281c5f4332ec5922fa083572698b5880edc60060b795eaec04c1fd9adda87b36db4e94d60bf702e90d3e56a9b
║  626a3f2bfa5e60fdb65610a903df4ce85d4966f35adb4015acffca0cfcff5a5a89e51165d790be3c6af658d272006f4a767866bb5b606cac918a2066b1695afa
║  dd82faec274aedb99e3c4a00871e203f41dcef39de22c0430df80a4d3d5ab1d7abc736c84ed7b32901d9e08546cb9b6e41c1d00a8d68549150b5d10d0de2a32a
║  ed73d545b96fac2a577c042a35fa68a1c5df5b3951a4b376625aa2917b1851670fc82879ec1a70b736e8c35a62a1e7e649ebe0dfcb0ea74864204677e47da806
║  c3c2c26dfa82025892dcec435bf9458f78a937a6e139fefd3209b2dcdb639403f6def724f9a3800b0a37dcf6150d2a9fb814d50793b965a061ea27781bb6def3
║  fc95851e6c7c11dd21d5a8ab8b8f209a15440e96c655bd8730f88de89043d4560587b2f57c5f52b897f07124ec1a7d01cc7e2f9d07770325d330959721a47101
║  1c7b9b650b1b5d089b224a357f991f14956b76ec3c31dd8088a9d710045652295620b162da4d345a18157b23cdd46e93b896277018cd28f831abfab6d4c25f55
║  d9f877991d4bc2a61655ccdaa65e859bdbb122f1a53679af1d67f46695f846a5374aac8dd76cab40ad5dff05b6dbb5cc0eb1ff8da2fac2dff1d417fcd0023289
║  eb7ef985f2b06c9fe2b7150432a6b6827432c71275afc7e1a49263212db2c36b961bbc798988cbf9675c2edc215c160780e880acdd5db64aa9677825e46d95b3
║  1b3bb515de33cb3c326baafb4f9864b30f8c07816e7c9bd97bd584a7a2860f361867659569f92c12548a0861788ab32cbe4c8760e543190f857ef42eb6e4215f
║  48420336241838a4fbf4362c713c5c49b42d8313376d1ac33c83755d1f75edc12729350484188fc0d2ce5fe6899a3f0aa1646e42992fc3ef365f736bd192e151
║  da75ca60ddcb31450b21a18da8b5bdb9ba572cd006db16edd0253ca0d2d464a79853299159eb29c1d8b750d5c291fce71c5001a59be5ca60d0f12c947657538b
║  ff3f48e47fbd9cfd1079e083220abc299bb0bba9bc3369d1228a33b3f40db3565695c94d47c37f09b2c98275735799c0acdc21a14e3b8c95f7214de6b516ae9f
║  19db0dd761888dddf9f5c7e05428592f16438cd4a5c7da5c6c63dd57b237f062c9f95220f17a9343ee053ca6d613928d7689bf57ba3d246bc234bd8d540c73c1
║  27db62ae45485574121150e0f3fa6aec5f4daa238d969cebb2c3aa394fc4c74285826291bcd52ad4cfe2a96b3c3f85ab492c2393cfaff858bc293af3acba7c02
║  4dc927d1ba1145bc554a078a3434991979cbd7eb8a70e4c9ce0ea0d94d650f7b2be9c0f498d0890ea8fbc717c98ab47ad88e0c39f953e0674a3fde6d8e371ffb
║  f3c8cb18e21cb78a93b6674b7cd1e4895382687be75f1e3244d9b3557f5156bd8f8cdc1302c7220e43357757a2b345eb84743da6eb31bed7c1e4912b6b854dab
║  0e18e2a466c91012c4c5a4bab2a3a383ed0c821969eb1e3cd6ea936f5b9c835da6209746eb995d5d423820bbb9a933fe07465a0a9d3d93624aeebb5f11e4895d
║  ddbe83301c8364ead058f9dd2ddc50749e12f4b6b5d57d997d47a482ffe50268ea2353ad36f88a6c8aecd30f4a81983d9be0e74aa0c6f7b17672ed98d9663e2f
║  dca23b534aa0ae159825e4413b8bdd240c2f3fb930cb2deaed10213f080b889c5ce8c2faf978caaece5dd13d42ae043859d2d93aba408e7a2430eed54b1966f6
║  68adab10bb1414917e7a68e1199e3b894636201e6fc8b70e5a6366188203bf9d517559b77810c68c715a01be6af56471b86a83a1875d4ebfb9fd1086f6087ff9
║  13b0c7b55bc709ead407e81b606628e3ee2f3924e7cc3fe7d10dc59817a9a5a52839aa1ced08570504db4511872c6c9a358e54a69f9ac9b70c88b5e324c87e40
║  f920baded6e2f8ec77fe4b468f16d4f95621b009af800b398af268e3fa52e4de49e8714235f66b8fa94109157f4bbb0f07abc28fa72426be71bba03a13446d1f
║  7a3dafa807242c10a4c9e2594e5e78804a18384f512f32daa80c4dc2bcdd3e8f02278a24b41e03498395d7a51dba87fde9814c821f936ca68b127cb4ff736039
║  fbf86263cdd568dfb929788332d47bff33c689e0e7bb8ff3a96fe5c1d46888ac43e38933380666d02be22f11cda3f126863daa0820028b10254e18bf4192fc8e
║  ebfb0d1016cc2a85a607e158c0cdb63a211bb9d5c47c71f95723a9ef11305351bc60d620277dbe1ecf2dbd2c9e0160135cc6667e1a90d6642b99dd3c6233c74f
║  f05f96742329cd001cbe43b814a6b3475d637926477ee77062b69eaa1b99d0f6cda60bc6c5458b2928d3e164687566876467a4e924bdc2b28f266c6caeb9de1c
║  87b71d3884e6f293f11d8fade3b88d3d08e7364388c16941b6f33f0cf3e435102005b67182ded05d4a6c0d13479295c5c2fedac9d848c8ddb4b677873916ff37
║  d6771004424ef31c03fd6dacb828c683f7a895f97209268a230d825a8c3e47756db70d22c4a3bd0369e809d261d974d4ecce86ada5b8516b6dca5ca28f465b4d
║  478126d6a3abf8c559e5b90022c77cf84a516c4b84f82889ae8a620b311542f57a5ed44c5ee25f2b47b88ec97a915923fed9eadb44c9bda521315bdfcd53fcc2
║  92fc96e0513c5195e125ac5347aeba7a67d73c877bb5230fef0a9f48c5be52ead235110c0188ba6f8cc2aba43a94ed96a21c7c41ea849716b69dc85cdbc0e8d9
║  8a2e007fc3bfae453b3b64fb69e58fd3c6cf778d09491923283f36ecdb72bf63e1e8d238f6d7e73279142a21f54938a94f167022fcc3cc51ba74b5517eba961c
║  556d338890ac6f565093da9cba4faf1bb7322ff77c41ca79f87396f3b933e9880e237222cbf1e83110d22d0b33177fcb514bbff9cdc6733c8078ab7829a0d505
║  089106af64bb85bab130509363d47619ab244970c6cf2b259f756b637ec9ce298939c4b746345545d63b1944ac066571f7dd81310088870d6cbd965ec4f3ab27
║  1d1f58e1ed5cb85cc6889b35f8e1817d8dd4a53c12d4ffdd6400188bb06a8f33815671b4996acbe665c718efcce8573b3ede5c6ea2bf8570f9cf72746e4b9d01
║  31d59a92c156341e08b08dfe092a968d09e7f830117063425e2602337af895d74f00858096618c2d24357d5c3272da124b755fc4679a895f7cad12ee1d56b5d6
║  728fb705448408e03293930f251eaaa5e6ee06a26b2daffe73cf97cbd9a8425149ef141c7b52d004df184e75825b7c0b22d5534ca22ee7bb65ced2db1222efe1
║  3bc667ba7ccb93343053b49845d093e7e9f7cc7d1c35e6f9eecd97fbe4375ed5b019c891ec3b51bdfd3db7406d2a4c6df448207e403225903dedf8df9fac6542
║  986c032dffe4491061b6b853cfec613c15e098f5bd92376ee46390d23a32afe2756603de273b39b3123940f7528364024a0d6ca6a334e96c25a300956c286bec
║  43d466593b350690442ef977b70bec14ec2d3475c5021e227fd6b90c0d374647ebeedc12d219980bf23c2d5b4665a37508ba4180d507d0a090d7f61ab4716a35
║  fe92ba0c90104f05b1637b591c8a33d605f6457027019625cb6339e2b786aa6020b9e1d109b4570a9707ae7f2ade24f3f63d931eb2cf6129fe0ad6caac450644
║  63e09185ff02c70184a9a4fa5131026d03e752bd2c97bdf3d579b50d1ff249401776b7d961b97cba80305bd174e7194e4681c4399534c86f27925ac65cbefdf5
║  fc1f50a04289c450d15885f190d6d8a6e52feebc4378f9d0053ac036614c569ed89112507adc391b275291c0cbe22c75a932a95a401ab9a732c1364c9e675a94
║  8e61af40e549f864e68c8d027fbe5379766bc0a06c70ad2b2dc11411b7584bd01b01f646ccbd025ee27a669c4f6e07abf7f37dc1df66208c28549b4ac76e4683
║  686e89714d57e2127f0589dc05f54f74db8b7b699ff322e8fa51093016d58a5d9dbb201d40d0dcae5f6a6082619cbd3530f7fbae57fffbbb704a4d949bfcdbc5
║  18223079b1b3b7eff6010c1527353c3f53a5accffc12adaebdd404161a1f373b455e919da8adc9d52b375270dbeefe3d586a8294d1ff3b6478acb5c2caee2630
║  373c9095a0bae40000000009151a282f363e47
╚═══ 1 ═══╝
*)
