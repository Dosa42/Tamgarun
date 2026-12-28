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
