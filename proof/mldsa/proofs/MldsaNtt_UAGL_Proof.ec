(*
UAGL ─ MldsaNtt_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* ntt of ML-DSA-87 and ML-DSA-65 against the FIPS 204 ntt of Spec/Rq.ec, through
   libjade's Cooley-Tukey theory NttTreeT (core/ntt/NttTree.ec), instantiated with
   q = 8380417, leaves of size 1 and montgomery_reduce as the twiddle product.

   zetas_ok        DILITHIUM_ZETAS[m] = 1753^br8(m) * 2^32 mod q, centered, 1 <= m < 256
   ntt_link        lifts_wpoly (reduce_tree P 0) = ntt (lifts_wpoly P)
   ntt_tree_h      coefficients at a: P becomes reduce_tree P 0
   uagl_ntt_h      lifts_wpoly r = ntt (lifts_wpoly P), |r[i]| <= B + 8 q
   Condition: |P[i]| <= B, B + 8 q < 2^31. *)
require import AllCore IntDiv List StdOrder StdBigop BitEncoding.
(*---*) import IntOrder BS2Int Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
require import NttTree.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep.
(*---*) import Round ZModQ Zq PolyReduce.BasePoly.BigCf.BCA.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL MldsaReduce_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* The instance of the tree theory                                            *)

op cq (x : int) : int = if 4190208 < x %% 8380417 then x %% 8380417 - 8380417 else x %% 8380417.
op tw32 (x : int) : int = cq (x * 4294967296).
op mmr32 (u : W32.t) (z : int) : W32.t = W32.of_int (mont (z * W32.to_sint u)).

lemma cq_cong y : cq y %% 8380417 = y %% 8380417.
proof.
rewrite /cq; case: (4190208 < y %% 8380417) => _; last by rewrite modz_mod.
have ->: y %% 8380417 - 8380417 = (-1) * 8380417 + y %% 8380417 by ring.
by rewrite modzMDl modz_mod.
qed.

lemma cq_bnd y : -4190208 <= cq y <= 4190208.
proof. by rewrite /cq; smt(modz_cmp). qed.

lemma tw_prod (z u : int) :
  -4190208 <= z <= 4190208 => -4294967296 <= u <= 4294967296 =>
  -17996806323437568 <= z * u <= 17996806323437568.
proof.
move=> hz hu.
have: `|z * u| <= 4190208 * 4294967296 by rewrite normrM; apply ler_pmul; smt().
smt().
qed.

lemma mmr32_val (u : W32.t) (z : int) :
  -4190208 <= z <= 4190208 =>
     W32.to_sint (mmr32 u z) = mont (z * W32.to_sint u)
  /\ -8380417 < mont (z * W32.to_sint u) < 8380417.
proof.
move=> hz; have /= hu := W32.to_sint_cmp u.
have hp := tw_prod z (W32.to_sint u) hz _; 1: smt().
have hm := mont_bnd (z * W32.to_sint u) _; 1: smt().
by rewrite /mmr32 W32.to_sintK_small /=; smt().
qed.

clone include NttTreeT with
  op q      <- 8380417,
  op s      <- 0,
  op zeta_  <- 1753,
  type w    <- W32.t,
  op sval   <- W32.to_sint,
  op wmax   <- 2^31,
  op ( + )  <- W32.( + ),
  op ( - )  <- fun (a b : W32.t) => a - b,
  type tw   <- int,
  op tw_of  <- tw32,
  op mmr    <- mmr32,
  op isub   <- fun (a b : W32.t) => a - b,
  op isgn   <- -1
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
move=> u x /=; have [-> _] := mmr32_val u (tw32 x) (cq_bnd _).
have := mont_rinv (tw32 x * W32.to_sint u); rewrite /q => ->.
have ->: tw32 x * W32.to_sint u * 8265825 = tw32 x * (W32.to_sint u * 8265825) by ring.
rewrite -modzMml /tw32 cq_cong modzMml.
have ->: x * 4294967296 * (W32.to_sint u * 8265825)
         = (x * W32.to_sint u * 4236238847) * 8380417 + W32.to_sint u * x by ring.
by rewrite modzMDl.
qed.

realize mmr_bnd.
proof. by move=> u x /=; have [-> h] := mmr32_val u (tw32 x) (cq_bnd _); smt(). qed.

realize isgnP by done.

realize svalI.
proof. by move=> a b /= h; rewrite W32.to_sintB_small /#. qed.

(* ------------------------------------------------------------------------- *)
(* The table                                                                  *)

require import Listred.

op [opaque] zetas_int : int list = [
  25847; -2608894; -518909; 237124; -777960; -876248; 466468; 1826347;
  2353451; -359251; -2091905; 3119733; -2884855; 3111497; 2680103; 2725464;
  1024112; -1079900; 3585928; -549488; -1119584; 2619752; -2108549; -2118186;
  -3859737; -1399561; -3277672; 1757237; -19422; 4010497; 280005; 2706023;
  95776; 3077325; 3530437; -1661693; -3592148; -2537516; 3915439; -3861115;
  -3043716; 3574422; -2867647; 3539968; -300467; 2348700; -539299; -1699267;
  -1643818; 3505694; -3821735; 3507263; -2140649; -1600420; 3699596; 811944;
  531354; 954230; 3881043; 3900724; -2556880; 2071892; -2797779; -3930395;
  -1528703; -3677745; -3041255; -1452451; 3475950; 2176455; -1585221; -1257611;
  1939314; -4083598; -1000202; -3190144; -3157330; -3632928; 126922; 3412210;
  -983419; 2147896; 2715295; -2967645; -3693493; -411027; -2477047; -671102;
  -1228525; -22981; -1308169; -381987; 1349076; 1852771; -1430430; -3343383;
  264944; 508951; 3097992; 44288; -1100098; 904516; 3958618; -3724342;
  -8578; 1653064; -3249728; 2389356; -210977; 759969; -1316856; 189548;
  -3553272; 3159746; -1851402; -2409325; -177440; 1315589; 1341330; 1285669;
  -1584928; -812732; -1439742; -3019102; -3881060; -3628969; 3839961; 2091667;
  3407706; 2316500; 3817976; -3342478; 2244091; -2446433; -3562462; 266997;
  2434439; -1235728; 3513181; -3520352; -3759364; -1197226; -3193378; 900702;
  1859098; 909542; 819034; 495491; -1613174; -43260; -522500; -655327;
  -3122442; 2031748; 3207046; -3556995; -525098; -768622; -3595838; 342297;
  286988; -2437823; 4108315; 3437287; -3342277; 1735879; 203044; 2842341;
  2691481; -2590150; 1265009; 4055324; 1247620; 2486353; 1595974; -3767016;
  1250494; 2635921; -3548272; -2994039; 1869119; 1903435; -1050970; -1333058;
  1237275; -3318210; -1430225; -451100; 1312455; 3306115; -1962642; -1279661;
  1917081; -2546312; -1374803; 1500165; 777191; 2235880; 3406031; -542412;
  -2831860; -1671176; -1846953; -2584293; -3724270; 594136; -3776993; -2013608;
  2432395; 2454455; -164721; 1957272; 3369112; 185531; -1207385; -3183426;
  162844; 1616392; 3014001; 810149; 1652634; -3694233; -1799107; -3038916;
  3523897; 3866901; 269760; 2213111; -975884; 1717735; 472078; -426683;
  1723600; -1803090; 1910376; -1667432; -1104333; -260646; -3833893; -2939036;
  -2235985; -420899; -2286327; 183443; -976891; 1612842; -3545687; -554416;
  3919660; -48306; -1362209; 3937738; 1400424; -846154; 1976782
].

section.
hint simplify bs2int_nil, bs2int_cons.

lemma ztab_eq : mkseq (fun m => tw32 (zpow (1 + m))) 255 = zetas_int.
proof. by with hint +listred (rewrite /zetas_int /tw32 /cq /zpow /bitrev; cbv delta). qed.
end section.

lemma zetas_list :
  g_DILITHIUM_ZETAS = Array256.of_list witness (map W32.of_int (0 :: zetas_int)).
proof. by rewrite /g_DILITHIUM_ZETAS /zetas_int. qed.

lemma zetas_size : size zetas_int = 255 by rewrite /zetas_int.

lemma zetas_ok m :
  1 <= m < 256 => W32.to_sint g_DILITHIUM_ZETAS.[m] = tw32 (zpow m).
proof.
move=> hm; rewrite zetas_list Array256.get_of_list 1:/# (nth_map 0) /= 1:zetas_size 1:/#.
rewrite ifF 1:/# -ztab_eq nth_mkseq 1:/# /=.
have h := cq_bnd (zpow m * 4294967296).
by rewrite W32.to_sintK_small //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The FIPS 204 ntt; proof after libjade's Nttlink.ec                         *)

lemma incoeff_sum (f : int -> int) (a b : int) :
  incoeff (BIA.bigi predT f a b) = bigi predT (fun i => incoeff (f i)) a b.
proof.
elim: (range a b) => [|x s ih]; first by rewrite BIA.big_nil big_nil incoeff0.
by rewrite BIA.big_consT big_consT incoeffD ih.
qed.

lemma incoeff_zpw (e : int) : incoeff (zpw e) = ZModpRing.exp zroot e.
proof. by rewrite /zpw incoeff_exp modz_ge0 //= -zroot_mod. qed.

lemma lifts_wpolyE (p : wpoly) (i : int) :
  0 <= i < 256 => (lifts_wpoly p).[i] = incoeff (W32.to_sint p.[i]).
proof. by move=> rgi; rewrite /lifts_wpoly mapiE. qed.

lemma E0_nttexp (j : int) : 0 <= j < 256 => E 0 j = nttexp j.
proof. by move=> hj; rewrite E_leaf //= /nttexp /br /bitrev /BitReverse.bsrev. qed.

lemma nttsum_link (p : wpoly) (j : int) : 0 <= j < 256 =>
  incoeff (nttsum p 0 j 0) = (ntt (lifts_wpoly p)).[j].
proof.
move=> rgj; rewrite /nttsum /= incoeff_sum /ntt initiE //= E0_nttexp //.
apply eq_big_int => s rgs /=.
by rewrite incoeffM incoeff_zpw lifts_wpolyE // ZModpRing.mulrC.
qed.

lemma ntt_link (p : wpoly) (B : int) :
  0 <= B => B + 8 * q < 2^31 => cbnd p B =>
     cbnd (reduce_tree p 0) (B + 8 * q)
  /\ lifts_wpoly (reduce_tree p 0) = ntt (lifts_wpoly p).
proof.
move=> ge0B hB hbnd; have [hb hs] := ntt_alg p B ge0B hB hbnd.
split => //; apply/Array256.ext_eq => j rgj.
have /= hj := hs j 0 _ _; 1,2: smt().
by rewrite lifts_wpolyE // -nttsum_link // -eq_incoeff hj.
qed.

(* ------------------------------------------------------------------------- *)
(* Levels: len = 2^l, l = 7 .. 0; lv len = l + 1, lv 0 = 0                    *)

op lg (n : int) : int =
  if n = 1 then 0 else if n = 2 then 1 else if n = 4 then 2 else if n = 8 then 3
  else if n = 16 then 4 else if n = 32 then 5 else if n = 64 then 6
  else if n = 128 then 7 else 8.

op lv (n : int) : int = if n = 0 then 0 else lg n + 1.

lemma lvl_cases l : 0 <= l <= 7 =>
  l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7.
proof. smt(). qed.

lemma lg_pow l : 0 <= l <= 7 => lg (2^l) = l.
proof. by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>. qed.

lemma lvl_facts l : 0 <= l <= 7 =>
     2^(l+1) = 2 * 2^l /\ 2^(7-l) * 2^(l+1) = 256 /\ 2^(8-l) = 2 * 2^(7-l)
  /\ 1 <= 2^l <= 128 /\ 1 <= 2^(7-l) <= 128 /\ 2 <= 2^(8-l) <= 256
  /\ lv (2^l %/ 2) = l /\ (1 <= l => 2^l %/ 2 = 2^(l-1)) /\ (l = 0 => 2^l %/ 2 = 0).
proof. by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>. qed.

lemma blk_bnd (L jb : int) :
  0 <= L <= 7 => 0 <= jb < 2^(7-L) =>
  0 <= jb * 2^(L+1) /\ jb * 2^(L+1) + 2^(L+1) <= 256.
proof.
move=> hL hjb; have [f1 [f2 _]] := lvl_facts L hL.
split; first by apply mulr_ge0; smt(expr_gt0).
have ->: jb * 2^(L+1) + 2^(L+1) = (jb + 1) * 2^(L+1) by ring.
rewrite -f2; apply ler_pmul2r; smt(expr_gt0).
qed.

(* ------------------------------------------------------------------------- *)
(* One butterfly of level L, block jb, offset t                               *)

lemma bfly_step (P C : wpoly) (L jb t : int) :
  0 <= L <= 7 => 0 <= jb < 2^(7-L) => 0 <= t < 2^L =>
  (forall i, 0 <= i < 256 =>
     C.[i] = if i < jb * 2^(L+1) + t \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + t + 2^L)
             then (reduce_level (reduce_tree P (L+1)) L).[i] else (reduce_tree P (L+1)).[i]) =>
  let Q = reduce_tree P (L+1) in
  let lo = jb * 2^(L+1) + t in
  let hi = jb * 2^(L+1) + 2^L + t in
  let M = mont (tw32 (zpow (jb + 2^(7-L))) * W32.to_sint Q.[hi]) in
     0 <= lo < 256 /\ 0 <= hi < 256 /\ hi = lo + 2^L
  /\ C.[lo] = Q.[lo] /\ C.[hi] = Q.[hi]
  /\ forall i, 0 <= i < 256 =>
       (C.[hi <- Q.[lo] - W32.of_int M].[lo <- Q.[lo] + W32.of_int M]).[i]
       = if i < jb * 2^(L+1) + (t + 1)
            \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + (t + 1) + 2^L)
         then (reduce_level (reduce_tree P (L+1)) L).[i] else (reduce_tree P (L+1)).[i].
proof.
move=> hL hjb ht hC /=.
have [f1 [f2 [f3 [f4 f5]]]] := lvl_facts L hL.
have [hb0 hb1] := blk_bnd L jb hL hjb.
have [hlo hhi] := reduce_leveliE (reduce_tree P (L+1)) L jb t _ _ _; 1..3: smt().
have e1 := hC (jb * 2^(L+1) + t) _; 1: smt().
have e2 := hC (jb * 2^(L+1) + 2^L + t) _; 1: smt().
do! split; 1..7: smt().
move=> i hi.
rewrite !Array256.get_setE 1,2:/#.
case: (i = jb * 2^(L+1) + t) => [->> | h1].
+ by rewrite ifT 1:/# hlo /mmr32.
case: (i = jb * 2^(L+1) + 2^L + t) => [->> | h2].
+ by rewrite /= ifT 1:/# hhi /mmr32.
by rewrite /= hC //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The middle loop (blocks of one level) and the inner loop (butterflies);    *)
(* k is the index of the last table entry read                                *)

op Qt (P : wpoly) (L : int) : wpoly = reduce_tree P (L + 1).
op Rl (P : wpoly) (L : int) : wpoly = reduce_level (reduce_tree P (L + 1)) L.

op [opaque] mid (P : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st : int) =
     r + 1024 <= 18446744073709551616 /\ frame32 m0 m r
  /\ 0 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) <= k + 1 <= 2^(8 - lg len)
  /\ st = (k + 1 - 2^(7 - lg len)) * 2^(lg len + 1) /\ 0 <= st <= 256
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < st then (Rl P (lg len)).[i] else (Qt P (lg len)).[i].

op [opaque] inn (P : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st j : int) =
     r + 1024 <= 18446744073709551616 /\ frame32 m0 m r
  /\ 0 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) <= k < 2^(8 - lg len)
  /\ st = (k - 2^(7 - lg len)) * 2^(lg len + 1) /\ 0 <= st /\ st + 2 * len <= 256
  /\ st <= j <= st + len
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < j \/ (st + len <= i < j + len)
                            then (Rl P (lg len)).[i] else (Qt P (lg len)).[i].

lemma mid_base P m0 r m len k st :
  mid P m0 r m len k st =>
     r + 1024 <= 18446744073709551616
  /\ frame32 m0 m r /\ 1 <= len <= 128 /\ 0 <= k <= 255 /\ 0 <= st <= 256.
proof.
rewrite /mid => [#] hr hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC.
have [_ [_ [_ [f4 [f5 [f6 _]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma inn_base P m0 r m len k st j :
  inn P m0 r m len k st j =>
     r + 1024 <= 18446744073709551616
  /\ frame32 m0 m r /\ 1 <= len <= 128 /\ 1 <= k <= 255 /\ 0 <= st /\ st + 2 * len <= 256
  /\ st <= j <= st + len.
proof.
rewrite /inn => [#] hr hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hj0 hj1 hC.
have [_ [_ [_ [f4 [f5 [f6 _]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

op [opaque] out (P : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t) (len k : int) =
     r + 1024 <= 18446744073709551616 /\ frame32 m0 m r
  /\ 0 <= lv len <= 8 /\ (0 < len => len = 2^(lg len)) /\ 0 <= len <= 128
  /\ k + 1 = 2^(8 - lv len) /\ coefs_at m r = reduce_tree P (lv len).

lemma out_mid P m0 r m len k :
  out P m0 r m len k => 0 < len => mid P m0 r m len k 0.
proof.
rewrite /out /mid => [#] hr hfr hv0 hv1 hlen hl0 hl1 hk hC hgt.
have hl: 0 <= lg len <= 7 by smt().
have hv: lv len = lg len + 1 by rewrite /lv ifF /#.
have [f1 [f2 [f3 [f4 f5]]]] := lvl_facts (lg len) hl.
move: hk hC; rewrite hv => hk hC.
have hk': k + 1 = 2^(7 - lg len) by rewrite hk; congr; ring.
by rewrite /Qt -hC; do! split => //; smt().
qed.

lemma mid_out P m0 r m len k st :
  mid P m0 r m len k st => 256 <= st => out P m0 r m (len %/ 2) k.
proof.
rewrite /out /mid => [#] hr hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 [f8 f9]]]]]]]] := lvl_facts l _; 1: smt().
have ek: k + 1 - 2^(7 - l) = 2^(7 - l).
+ apply (mul_cancel _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2; smt().
have elv: lv (len %/ 2) = l by rewrite hlen -/l f7.
have hpos: 0 < len %/ 2 => len %/ 2 = 2^(lg (len %/ 2)).
+ move=> hp; have hl: 1 <= l by smt().
  have e: len %/ 2 = 2^(l - 1) by rewrite hlen -/l f8.
  by rewrite e lg_pow /#.
have hC2: coefs_at m r = reduce_tree P l.
+ apply Array256.tP => i hi.
  by rewrite hC // ifT 1:/# /Rl -/l (reduce_tree_step P l) 1:/#.
by rewrite elv; do! split => //; smt().
qed.

lemma mid_inn P m0 r m len k st :
  mid P m0 r m len k st => st < 256 =>
  1 <= k + 1 < 256 /\ inn P m0 r m len (k + 1) st st.
proof.
rewrite /mid /inn => [#] hr hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hlt.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts l _; 1: smt().
have hjb: k + 1 - 2^(7 - l) < 2^(7 - l).
+ apply (mul_lt _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2.
have hb := blk_bnd l (k + 1 - 2^(7 - l)) _ _; 1,2: smt().
by do! split => //; try by smt().
qed.

lemma inn_mid P m0 r m len k st j :
  inn P m0 r m len k st j => st + len <= j => mid P m0 r m len k (j + len).
proof.
rewrite /mid /inn => [#] hr hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hj0 hj1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts l _; 1: smt().
by do! split => //; try by smt().
qed.

lemma inn_step P m0 r m len k st j :
  inn P m0 r m len k st j => j < st + len =>
  let Q = Qt P (lg len) in
  let M = mont (tw32 (zpow k) * W32.to_sint Q.[j + len]) in
     0 <= j < 256 /\ 0 <= j + len < 256
  /\ (coefs_at m r).[j] = Q.[j] /\ (coefs_at m r).[j + len] = Q.[j + len]
  /\ inn P m0 r
       (storeW32 (storeW32 m (r + 4 * (j + len)) (Q.[j] - W32.of_int M))
                 (r + 4 * j) (Q.[j] + W32.of_int M))
       len k st (j + 1).
proof.
rewrite /inn => [#] hr hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hj0 hj1 hC hlt /=.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts l _; 1: smt().
pose jb := k - 2^(7 - l).
pose t := j - st.
have hjb: 0 <= jb < 2^(7 - l) by smt().
have hC': forall i, 0 <= i < 256 =>
   (coefs_at m r).[i] = if i < jb * 2^(l+1) + t \/
                           (jb * 2^(l+1) + 2^l <= i < jb * 2^(l+1) + t + 2^l)
                        then (reduce_level (reduce_tree P (l+1)) l).[i]
                        else (reduce_tree P (l+1)).[i].
+ by move=> i hi; rewrite hC // /Rl /Qt -/l; smt().
have := bfly_step P (coefs_at m r) l jb t _ _ _ hC'; 1..3: smt().
have elo: jb * 2^(l+1) + t = j by smt().
have ehi: jb * 2^(l+1) + 2^l + t = j + len by smt().
have ez: jb + 2^(7 - l) = k by smt().
rewrite /= elo ehi ez -/(Qt P l) => [#] hlo0 hlo1 hhi0 hhi1 _ e1 e2 hnew.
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

(* ------------------------------------------------------------------------- *)
(* ntt                                                                        *)

lemma zeta_word (k : W64.t) :
  1 <= to_uint k < 256 =>
  u_sext32 g_DILITHIUM_ZETAS.[to_uint k] = W64.of_int (tw32 (zpow (to_uint k))).
proof. by move=> hk; rewrite /u_sext32 zetas_ok. qed.

(* the argument of montgomery_reduce and its result, read back with LDRSW    *)
lemma tw_word (z : int) (u : W32.t) :
  u_smull (u_ldrsw (W64.of_int (tw32 z))) (u_sext32 u) = W64.of_int (tw32 z * W32.to_sint u)
  /\ to_sint (W64.of_int (tw32 z * W32.to_sint u)) = tw32 z * W32.to_sint u
  /\ -17996806323437568 <= tw32 z * W32.to_sint u <= 17996806323437568
  /\ u_ldrsw (W64.of_int (mont (tw32 z * W32.to_sint u))) = W64.of_int (mont (tw32 z * W32.to_sint u)).
proof.
have hz := cq_bnd (z * 4294967296); have /= hu := W32.to_sint_cmp u.
have hp := tw_prod (tw32 z) (W32.to_sint u) hz _; 1: smt().
have hm := mont_bnd (tw32 z * W32.to_sint u) _; 1: smt().
rewrite ldrsw_small 1:/# /u_sext32 smull_of 1,2:/# sint_small 1:/# ldrsw_small 1:/#.
by do! split => //; smt().
qed.

hoare ntt_tree_h (P : wpoly) (_a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_ntt :
    v_a = _a /\ to_uint _a + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _a) = P /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _a) = reduce_tree P 0 /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ UGhost.safe /\
       out P _m (to_uint _a) Glob.mem (to_uint v_len) (to_uint v_k)).
- wp.
  while (v_a = _a /\ UGhost.safe /\
         mid P _m (to_uint _a) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)).
  + wp.
    while (v_a = _a /\ UGhost.safe /\ v_zeta = W64.of_int (tw32 (zpow (to_uint v_k))) /\
           inn P _m (to_uint _a) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)
               (to_uint v_j)).
    * wp; ecall (mont_h (u_smull (u_ldrsw v_zeta)
              (u_sext32 (loadW32 Glob.mem (u_addr32 v_a (u_add (u_ldrsw v_j) (u_ldrsw v_len))))))).
      auto => /> &hr hsafe hinn hlt.
      have [#] hr hfr hln0 hln1 hk0 hk1 hs0 hs1 hj0 hj1 := inn_base _ _ _ _ _ _ _ _ hinn.
      have esl: to_uint (u_add v_start{hr} v_len{hr}) = to_uint v_start{hr} + to_uint v_len{hr}.
      + by rewrite uaddv //; smt().
      have rj := ldrsw_u v_j{hr} _; 1: smt().
      have rl := ldrsw_u v_len{hr} _; 1: smt().
      have rs := ldrsw_u v_start{hr} _; 1: smt().
      move: hlt; rewrite rj rl rs ltv 1:/# 1:/# esl => hjlt.
      have /= [#] hj0' hj1' hjl0 hjl1 eA eB hnew := inn_step _ _ _ _ _ _ _ _ hinn hjlt.
      have ej1: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
      have ejl: to_uint (u_add v_j{hr} v_len{hr}) = to_uint v_j{hr} + to_uint v_len{hr}.
      + by rewrite uaddv //; smt().
      have azl := addr32 _a (u_add v_j{hr} v_len{hr}) hr _; 1: by rewrite ejl; smt().
      rewrite ejl in azl.
      have az := addr32 _a v_j{hr} hr _; 1: smt().
      rewrite azl az !ejl.
      have lA: loadW32 Glob.mem{hr} (to_uint _a + 4 * to_uint v_j{hr})
               = (Qt P (lg (to_uint v_len{hr}))).[to_uint v_j{hr}].
      + by rewrite coefs_load 1:/# eA.
      have lB: loadW32 Glob.mem{hr} (to_uint _a + 4 * (to_uint v_j{hr} + to_uint v_len{hr}))
               = (Qt P (lg (to_uint v_len{hr}))).[to_uint v_j{hr} + to_uint v_len{hr}].
      + by rewrite coefs_load 1:/# eB.
      rewrite lB; have [-> [-> [hp hm]]] := tw_word (zpow (to_uint v_k{hr}))
        (Qt P (lg (to_uint v_len{hr}))).[to_uint v_j{hr} + to_uint v_len{hr}].
      split; first by smt().
      move=> _ _; rewrite hm store_load32_neq 1:/# lA trunc_sub trunc_add ej1.
      by do! split => //; smt().
    auto => /> &hr hsafe hmid hlt.
    have [#] hr hfr hln0 hln1 hk0 hk1 hs0 hs1 := mid_base _ _ _ _ _ _ _ hmid.
    have rl := ldrsw_u v_len{hr} _; 1: smt().
    have rs := ldrsw_u v_start{hr} _; 1: smt().
    have rk := ldrsw_u v_k{hr} _; 1: smt().
    move: hlt; rewrite rs ltc // 1:/# => hst.
    have [hk hinn] := mid_inn _ _ _ _ _ _ _ hmid hst.
    have ek1: to_uint (u_add v_k{hr} W64.one) = to_uint v_k{hr} + 1 by rewrite uaddc //; smt().
    have ez := zeta_word (u_add v_k{hr} W64.one) _; 1: by rewrite ek1.
    rewrite rk (ldrsw_u (u_add v_k{hr} W64.one)) 1:/# ez ek1.
    split; first by smt().
    move=> mem safe j hn hsf _ hinn2.
    have [#] _ _ _ _ _ _ _ _ hj20 hj21 := inn_base _ _ _ _ _ _ _ _ hinn2.
    have esl: to_uint (u_add v_start{hr} v_len{hr}) = to_uint v_start{hr} + to_uint v_len{hr}.
    + by rewrite uaddv //; smt().
    have rj := ldrsw_u j _; 1: smt().
    move: hn; rewrite rj rl ltv 1:/# 1:/# esl => hn.
    by rewrite uaddv 1:/#; apply (inn_mid _ _ _ _ _ _ _ _ hinn2); smt().
  auto => /> &hr hsafe hout hgt.
  have [#] hr hfr hv0 hv1 hlen hl0 hl1 hk hC : 
       to_uint _a + 1024 <= 18446744073709551616 /\ frame32 _m Glob.mem{hr} (to_uint _a)
    /\ 0 <= lv (to_uint v_len{hr}) <= 8
    /\ (0 < to_uint v_len{hr} => to_uint v_len{hr} = 2^(lg (to_uint v_len{hr})))
    /\ 0 <= to_uint v_len{hr} <= 128 /\ to_uint v_k{hr} + 1 = 2^(8 - lv (to_uint v_len{hr}))
    /\ coefs_at Glob.mem{hr} (to_uint _a) = reduce_tree P (lv (to_uint v_len{hr})).
  + by move: hout; rewrite /out.
  move: hgt; rewrite ldrsw_u 1:/# gtc // 1:/# => hgt.
  split; first by apply out_mid.
  move=> mem safe k st hn hsf hmid.
  have [#] _ hfr2 hln0 hln1 _ _ hs0 hs1 := mid_base _ _ _ _ _ _ _ hmid.
  have hst: 256 <= to_uint st by move: hn; rewrite ldrsw_u 1:/# ltc // /#.
  by rewrite sar1 1:/#; apply (mid_out _ _ _ _ _ _ _ hmid hst).
auto => /> &hr hs hsafe; split.
+ by rewrite /out /lv /lg /= reduce_tree8.
move=> mem safe k len hn hsf; rewrite /out => [#] _ hfr _ _ _ hl0 hl1 _ hC.
have e: to_uint len = 0 by move: hn; rewrite ldrsw_u 1:/# gtc // /#.
by rewrite hC e /lv.
qed.

(* ------------------------------------------------------------------------- *)
(* Main results                                                               *)

op qB : int = 67043336.                                   (* 8 q *)

hoare uagl_ntt_h (P : wpoly) (_a : W64.t) (_m : global_mem_t) (B : int) :
  UMldsa87.f_ntt :
    v_a = _a /\ to_uint _a + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _a) = P /\
    0 <= B /\ B + qB < 2^31 /\ cbnd P B /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = ntt (lifts_wpoly P) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) (B + qB) /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
conseq (ntt_tree_h P _a _m) => />.
move=> &hr hs hB0 hB hP hsafe mem safe hC hfr hsf.
by rewrite hC; have [h1 h2] := ntt_link _ B hB0 hB hP.
qed.

lemma uagl_ntt_ll : islossless UMldsa87.f_ntt.
proof.
proc.
while (to_uint v_len = 0 \/ 0 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)))
      (to_uint v_len).
- move=> z; wp.
  while (0 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
         to_uint v_start <= 512)
        (512 - to_uint v_start).
  + move=> z'; wp.
    while (0 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
           to_uint v_start < 256 /\ to_uint v_start <= to_uint v_j <= to_uint v_start + to_uint v_len)
          (to_uint v_start + to_uint v_len - to_uint v_j).
    * move=> z''; wp; call montgomery_reduce_ll; auto => /> &hr hl0 hl1 hlen hst hj0 hj1 hlt.
      have [_ [_ [_ [f4 _]]]] := lvl_facts (lg (to_uint v_len{hr})) _; 1: smt().
      have rj := ldrsw_u v_j{hr} _; 1: smt().
      have rl := ldrsw_u v_len{hr} _; 1: smt().
      have rs := ldrsw_u v_start{hr} _; 1: smt().
      move: hlt; rewrite rj rl rs ltv 1:/# uaddv 1,2,3:/# => hlt.
      by rewrite uaddc //; smt().
    auto => /> &hr hl0 hl1 hlen hst hlt.
    have [_ [_ [_ [f4 _]]]] := lvl_facts (lg (to_uint v_len{hr})) _; 1: smt().
    have rl := ldrsw_u v_len{hr} _; 1: smt().
    have rs := ldrsw_u v_start{hr} _; 1: smt().
    have hs: to_uint v_start{hr} < 256 by move: hlt; rewrite rs ltc //; smt().
    rewrite rs rl; split; first by smt().
    move=> j; split.
    + move=> hlt2 _ hj0 hj1; have rj := ldrsw_u j _; 1: smt().
      by rewrite rj ltv 1:/# uaddv /#.
    move=> _ _ hj0 hj1; have rj := ldrsw_u j _; 1: smt().
    by rewrite rj uaddv //; smt().
  auto => /> &hr hinv hgt.
  have hlb: to_uint v_len{hr} <= 128.
  + case: hinv => [-> // | [hl hlen]].
    by have [_ [_ [_ [f4 _]]]] := lvl_facts (lg (to_uint v_len{hr})) _; smt().
  have hpos: 0 < to_uint v_len{hr} by move: hgt; rewrite ldrsw_u 1:/# gtc // /#.
  have [hl hlen]: 0 <= lg (to_uint v_len{hr}) <= 7 /\ to_uint v_len{hr} = 2^(lg (to_uint v_len{hr})).
  + by case: hinv => [h | //]; smt().
  have [f1 [f2 [f3 [f4 [f5 [f6 [f7 [f8 f9]]]]]]]] := lvl_facts (lg (to_uint v_len{hr})) hl.
  split; first by smt().
  move=> st; split.
  + by move=> _ _ _ hv; rewrite ldrsw_u 1:/# ltc //; smt().
  move=> _ _ _ _ _; rewrite ldrsw_u 1:/# sar1 1:/#.
  split; last by smt().
  case: (lg (to_uint v_len{hr}) = 0) => h0.
  + by left; rewrite hlen f9.
  have e: to_uint v_len{hr} %/ 2 = 2^(lg (to_uint v_len{hr}) - 1) by rewrite {1}hlen f8 /#.
  by right; rewrite e lg_pow; smt().
auto => />.
move=> len hinv hv.
have hlb: to_uint len <= 128.
+ case: hinv => [-> // | [hl hlen]].
  by have [_ [_ [_ [f4 _]]]] := lvl_facts (lg (to_uint len)) _; smt().
by rewrite ldrsw_u 1:/# gtc // /#.
qed.

phoare uagl_ntt_ph (P : wpoly) (_a : W64.t) (_m : global_mem_t) (B : int) :
  [ UMldsa87.f_ntt :
    v_a = _a /\ to_uint _a + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _a) = P /\
    0 <= B /\ B + qB < 2^31 /\ cbnd P B /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = ntt (lifts_wpoly P) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) (B + qB) /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_ntt_ll (uagl_ntt_h P _a _m B). qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the same code and the same table                                *)

lemma zetas_65 : g_mldsa65_DILITHIUM_ZETAS = g_DILITHIUM_ZETAS.
proof. by rewrite /g_mldsa65_DILITHIUM_ZETAS /g_DILITHIUM_ZETAS. qed.

equiv ntt_65 :
  UMldsa65.f_mldsa65_ntt ~ UMldsa87.f_ntt :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
proc.
while (={v_a, v_k, v_len, UGhost.safe, Glob.mem}); last by auto.
wp; while (={v_a, v_k, v_len, v_start, UGhost.safe, Glob.mem}); last by auto.
wp; while (={v_a, v_k, v_len, v_start, v_j, v_zeta, UGhost.safe, Glob.mem}).
+ by wp; call montgomery_reduce_65; auto.
by auto; rewrite zetas_65.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaNtt_UAGL_Proof.ec ◇
║  kapsam ─ 28517 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ffbffc8a040f3bcb7f13cfdec4ec43ae889fb253126af274c478c5e338833c2c91de74954b226b86e19501afd4ab70c5e79af6751adb0951e63511efd68d270c
║
║  ae6b617fb81b8f187b390f9e250db98f9363ae696af10a396aa0e2233594452ab1fc96184efd4dcc1bb3719cb94d83ec79b30f4b36119f592a55ce975089a30e
║  c8335635e57b3f5157aaf3712c1aa92a08981a5d32da7301c85bb67f306b21aa4dafb12447fe3aeec38503df2f9c1a571ade21d7504d1bfa1bb955c53424776e
║  ed51588c0a55d9cc5c30916a6aed9ce288f5e9614c5d8735275a5363d19632ab64bdc62ff19913778f11134897d49ac3fedff5a869602cff98816718ce988efc
║  a00091bce3143413eca02e9e4a4bf152833c3e10652f17032f5cf4703945b6a3b4a3bc81858c9667f72da02ab8c55861a520405a28d3995f393f205c9f55653f
║  f45475fed452b92fd7310391280c581d1f5030ec01c456f2be3992fa9a7bad33f38876cd93354c32e89687de48276ffee54dc281aade32709b687094517dbcf9
║  6590180611850cad91e06ed24bf8f87dc17523756346c1fce268c8aa91b8a13541eb2de8b3af17e14832ea54f836e15ae76da587336cba2c99102b4a85456e9c
║  3e3efd6eaa33c1c173ac586a02636bd2e2775dc91c1363015f748c8a4a56db32525b56d18b42970e8648fe2a438367046a008ea2515efb0847b98c6241cba01e
║  e018b0ae17fe90cdef6333ee3525a8bc62d2878d1b521739fc3de2d72c74c2d640dc2b65e12b3bd52a660206d043980648528db153014d0f89355a436c61996a
║  e7fc85b78989101d89269d4058fadc9024a9e4bbb41addea415eced606acd1689d94b8a08733e9c0012efb43de27f54953d4619fc56079c481e39fdb6b909259
║  abf5f673ae217a000e063e672470ba6c8f73a2514ddb65e691ea8228e36788aab827304ce19e14632aeb5eb545c2ffea9f850f83b0d705c26ef31d9ec2ccd2e5
║  d863179082cc837bd452144c1bb23ebb19d2903015476435bf3b3ccd5c2f98bd6b1b6cc4ec0a66e469b1d413be00809cad5939d9e3e4b4a4e741a2c107db0caa
║  d89e65d66e4ca34f6964e9714b249418085077043ca288b0fdb8c0e91d0ff2befaf6fc1ad1cc4e9f4415384cf114287327b2acf00dc9b91c636feccb0467c854
║  2180642dd842fd388776e28008f2c3dc1009eb685b7505365842cfec5816ce2b5c4da3e0476ba041f9076dc77ea5827d91f13bc51e9e45e94c3a4dfd53bbca96
║  573059c5bf9314aa052596aa98511dff3a1691cf370f93f4f85b2ed04f4ddc89bc97b7f4dd1757947e8aa74505234f05eb204524a2d607d92b8e2c0e0f015687
║  7c0f472dad1586b04a0438ef7010845d4b2b61e22a94e6bea86b234a0cb82b573eae5a202b53d3c2d6574ae534eddbbcb5149b3e5187a790915b09b360ce2d95
║  c9f26fa0c1bd4125bbf887f7ae2c7fe722a82e8756dec7ad58129d6028449860f25eb0dd5846bdf72d70002b2d73d577a7e28bdafa10137352ada81df971a4ee
║  1e083870253cf7c78a747eef261d4a0e8e6f4fa019fd78a8e5be37eecc648e43fd4a39a5fe714e68175842406605b5dd843c0704fad727ce7ccedeba5aea8c5a
║  70e25e999a36fd2cb957d084c4737e1a4410941b3a7f5ee2be5f59e15a788c4038434a5740b314760a75250a3fa8b6153b2cf1f9cb84c42123c06aab4b491eef
║  2a189718db26b04e3993517815e6eebb158a09910fdcd4fa41742d0ab56189e84a04a6246aaa6575e0845bac61461e190e7f02f039012b8c80f012e80d3a1b7e
║  c26d84fbab9c9748760a2ab81a662e9f0894b8c988d42d3e55b4229f8f49d4bfdd25bdd62325229abc6b6957b5f32093d5255db329dec4253c50b39e54e194fd
║  538e0e095eb2ce811d1e9e57ba8c1ee8093bf20b70503b2a01eb4a58ba4847f3849afa167023913e3d6dcac93e6d2685abe27373441b35ce77a96de32beedf53
║  7fb29d8bd4281790f5de1906846a30b78cbba512c427f52f80a8c9cf974287b0d846486c0ce72bced731ce10034fbbc78f4dca04278aa22ee378c099bb11d4fe
║  6448199770ece4d1b9145a6b50176fcd6c1a970c37ebf785316f423e4c05f8c5d69aa16d72925121af19dc40341cc279abc2b4efcbb9dbc6b80f4a2b70316ec3
║  c7ab8d4aae0a634a00fda926488b81590baf78b67cdf25f6303af8c0cf69802c378956157c872b5b1107037ccf20cfd5dade472d1917b1f7046bca0953e65082
║  bb7708a2f4095d9539dd59ebdd05ff665f285bcab575990f13fe80a6ef3a3f2cf9e0cff782b1f2c48b897e87acd270b75fcace026754ad50214cc71400cc9df7
║  1dd0eaf01690516208ea6677d7c8742e2ce45fb4641bd5b56b3da85a369b7377342aba007e3f556725fca77f6cb62fbd611fed816199ac25f3294fd5774532eb
║  d3c9d5e4c863dbc02ebc2c26dcdbb677d4f83639d11586fc5c193ea91fa92213d3693f21ce482441c92e124c5e66cbc0e122c4682f97401c95e1b553c5479e8d
║  ed66de7808bdbe984c27f82eb2737a107ee5d0b6639ba403562b8ed797b7138ea469d23e8824b896108a7dff0449e27c1b73c85cce45c887399403ea58b9d189
║  9c2ffe17f108e9173ac10cda22236c5debbf74203bb08b0f4996e53bc308a91f6ff014dafab7e7425245cae395bc269add882fba0bd96e4d27596b8d7fd20856
║  e17dcb719a91245acb92c75b25764c39fceb0245bc7835d89d7c4c289eb85b686c6471b4fe1e78cc8b55bfd9586c12eec22ab780bda973a08bac603a21b269d9
║  d576af457f3949a7e8ae64e504395f51da524b46e22bf27476c9abc75a5da0ec0888465a0edb4797c12b7d2dea5d529108f60fffcd686dc5cd608ff3ba055e68
║  450d2c2ca0fed65f81008eee3b475e93871a3f162d560b403569760896b401c004706f4019a2a76b62c0c03b884c513f0e04909d3537c2059c39550d478d3a15
║  4e333fad124de5d6679fdbb962c60be2d96da8001c23d2a645c336ea5aecbce6691fe3d4bc1999c0198b05d4a3414a48ca6e69604243d98e49f5a9ba84439103
║  1b76b7e6867d9532982943a71913c937c52bde0292b4a408c443e570e612f8c8c7421fc100cb59a947f998e9569230be2f92278a87b818392b6c97aa851e392e
║  cb9052f8fdf3fc9b4489894b481ab8e24a66ef4a92c4bf1d987d8a4754e6bc47dd37ec03cfcc2faad7ab44c38ca838d632db8fb5db9894baf3f5c2f4a876c30a
║  b47ef3f82f5c03e8167e8822a59795f8a9ece6364998c87d6df50841259a39cc27692be2cfd70802242e9de913a3be09638231f70246570c3677af8b5ba2b673
║  cdc1e33b221603cacdb6e4c3cfd6ebb56a683fad44c0177afe747a8785660da37290aed1ba2b50c83239bd3a93f6872e66255ba5a2080385784194f33137b8d5
║  69910b6e15cbb812b7b85eeb6b86ba3b24b44abcc5f923df80e86e3319203f70c84df5350553825a7e240224a56008bb6401bcb641574bc2e7bf3ff3bcd5e0fb
║  8d28c6569b787d8700146036125874ebbab70dc7abe4564a9903a8ac44c1b958a0317a5eb7dfcf842f026c934504213baf2d097aee0ba443b8ff6148afde6253
║  9465b0c29d84cb84282a7f203b70c424d5c5ee21cf3861b301392c3cb5c93c0965d24b20646ee3f98b4b522e2880f6d3b3f7bd634760896a7009fd91ef7d7e96
║  05ad164b4b1d449e2f80acecbf745c288821a4a6fce0f77d97165f6569379d8fa06e471ba31baa8a2797c9df627c635dd02debc44fa561dce21c82d5b8ed1cc4
║  24aa38949b6c2e33344619653671d90c9c1c22b56e1f5c8d432c388b98e1a306896a1d81ed8959bca3c173bf8bc17e00849a08836eed36023e8581e0d445986d
║  1ae019571204a7a780346b7d4fa80705ed143a90ac5b584dc03e37c1ae737e8421ddb57c411dddd0ef6dc73299d28fb5f9d03d09565a84b35fac81754e9230eb
║  cc6b91c6cae2ff021966fe80b5021eea688ea8284ab657d53cf934fe25b31095a75eccaf7639a95b1003ebfa1c42a95b4ffa256fa8c57f46f59a233499f6d617
║  77249994ad3c798569571d0681a4bbfbcb17a57236c62e181521edd081b88e84dd32649157503d55b0e52be0adad3323ee468ed7b30d1b0f0a8a2c907d013465
║  cc1019188656a7dfe14191d26f1e04defadb0f2c9ee4b78ef604bcb74d1aea4dd46b6dc0d12722c5a63b00f8405c7f51fa779d82ca4d64ab25b396baeb2e88d8
║  38b837f2478779b63299892e8e026c971540bffae7cc2c5043bc430ce0557b6becd345b15a8d17c6e8ee3606f020cc5d4251b40872412921af0dbd13ae05fc3c
║  6c4136865e9c47bfab7d226f9135e022341a07d717175929b8205743451bd8d894d03fa1672e55abf2579b6119d6f56727b8b7a0fff798dab62457b377100d25
║  cf99a9c2c5fce89c70903b094811ebcc9a759cc607d051d02eeabc9c9942e2c795bfdf64e15850310befb2cd2ef1fa7ea3846bcf952f0377f46054d7ecbe529d
║  202a75aa5dbb845f231846037ea1a64c5b309c066d88687390c56087b97e6da01bc380bd79659edbd5564e468dbe7bd54eff73c826b6ca778d9911b224bc867a
║  5c8cf27cafddd639ef4980a40f9b759f8eb212f30a53d6f366fda397ee019c1f3c0f8a6336e3dd08958b22e898c7f273da3c43432279a9202481ed6ebdbec0d6
║  4ac34ae39c137d3b04a8da4c1987b873c5eb28452d40ed96ba58597ecc022234f28578503cb7b4661c45dfacfdd22d2ce99a7d68d8dc69b60e28e3d536284ab2
║  695b7afccc040b4d5e1e439d9f2cbcaf32fb3821f8407476cf0d205a88f4ff5df05bc676580ec347f93b098dfac69b3054c39b8ead7c734723900dd36c3b1a32
║  f5da82346c95b877b6a54121d405edfc74e9d5b2c7712519c94399e9d5504d22869d246c49bf94c88d436e34305f122569a2d471142cce98c1b365d0d91d54af
║  0ed20c35b0b0cb95f929facf8c0664bbf573bf761e0755dd9a08a34a375c117d9e2a6a27c5a4dc639b54cda44c3d9bf26a900dac828d84ff45a1f9b47a029059
║  1dd7bf41767a2b2a84453e708df182d9b614a4bc04356694c54b2c16d342ca2c296dafb6ddea0a49555a97f7d63e794190d36d2719cafd45bda090d0c4d1b350
║  78e5fe06d0fe8d82aa5a9ee38c367ea5b8db107821af25a4d3df34e54e68c81c513a77d9fc842b7c6aaf3e910b1afead8ff5fb5c8b5eaa1a5d3d066205fe0604
║  fbe219d6e7fa233fdc9aee48b10f462e9a2d89ec9196d8e1615ba230f80222a9e8a19ea39a75e9e3b36d584a35fa1d3ab3404fe9b1be69a6937dbf9e8b73082d
║  c87bf532294211af993a91cf8ee966b34ffa75fe03ad45311f6a57c444cf157a531fcffef984a8d1ea6deffff613867ea54a49c59f4e1a556fdb65220f211dce
║  4e64b8b375e6f55122f597750bbcdaf2d7be29c1e440744fd3a8fe519e1e0707b25b84de27b69342b1b80e316c8aaa6d523fa5289b2df3008db6703ec974e8e7
║  9a832fbc3554faa5d95847bfd60e3c8a7040a1c71cd1193a1eec3f47029cfc55b2f834fe53b82de12af0b599cf228881b6c1807773c7299a1ae7d5496e091491
║  de1071fbbe4be4bb62edec0dfc5f16ab947af244756788b8c8b248125fa9f171d6871dbb0f67b98b92a8f3011ece81bbf5172623089f1e6ab3844f7377a58e7a
║  6f0b4d58d1de137981760294f6d5d5794a860525025bf2b4fa5bc2aee832a1b6d82a1bcb5d11045660ccb6bbe5ae02030c6a7d102e61c7b60aca4542aaf5b7ca
║  0270ef37d8fc602cae44ecfb90be21fc09339199130ebc2f50b213a6d076814dd74e6ece62545340a66acf82821fa2b9794c7f6cf70e8a3c10b4e70d5c607243
║  a55a929c352b4977dfde7b0760a8078b5dccf8b2e4b4bbcf3cdd060685c3ae016d6200d1f013edd6036f27a52b8563c110c752e6b145aa573b1647f8db132cf9
║  4c777adbcad191f1181845c25e35cd3f27589a90e140c3c48f9ea30859878c200884a2d6cca0f377b847e0d942ac25d6a983260452d9d21b89c476418c582ebd
║  c37ea2b20d930e82c43ce1a612eff2c0cfe0597f15f6f7aaa943885165bab00977e2ae8966c841d695f7941c859b4d023e0c3eb9bb2db8b8e0fc95b542fb2105
║  9426ab58b72574df5ce84708d56e0dc55e6150e34c58dc62859b20307ee19db7c4b0fd5ac3869f63ecc032b963453a27a98d0f5ee52eec4aebfb501103eb87d4
║  b8b5466371ac8181e638058217c4881dc39163ed1db1d918b8cc06accd32cab897b78ada80c38e202b686b5026ad11aa853d704d8af02772373a01d91d93d63b
║  028932621445c87ae8cd7f08fa02c451a76de842aa895ca6a03160c2e14a1e670918a9dc96a7b3dfd90e1af60110e58aa6ac85595567cdfddae15ce91ba3f19c
║  093fcb3ad7004b1edebdd474783fc88a8aff0543569d3c95f719997c26bb2dca6592aecf19ec998252a2ee94ce67fde4910bb8fdd85bf8e15061c79f3e0372c2
║  434c60babbf31e272f5e75767debf20784a2bdc0f11e4090a9c11d213485a1a2adc5c7f0587283b9d4020b1a222a305a688dcfd6eff4050b164a81a3ace2e8fb
║  0000000000000000000000060f151a24293640
╚═══ 1 ═══╝
*)
