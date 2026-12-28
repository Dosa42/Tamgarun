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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d8281456db15633190e6d139181775f1cb5fa4ac3f9084ff9fb08c657d85cd75bc7ec4af8d47ae1f6f0a49f266e694c229a81409145b3eb91ff9cecb4286c70d
║
║  7c3ab9eae6df5104eacdfb9b7e9ff891657bb2781cfd3e801fd0fd8ae19c1827429925424bbafd5ce1db0716ed2478a2c6c01788e3ce6524e1ffe19af14a5667
║  c746a6ac4ebe2b1a2a022da813a5beebd999acf94864cda132cf3b5037d001ad28bafd18f66a47a54cd907de3fd5cd3dd9acba25d6ebae848fcc987203b838aa
║  a735ebbba1f24120198e42d587946f2e424c0eee5c25158bf4e27bc657b86fd5f31e1ee69232a9c4d4ea224e27d5899fad75eb63411fed2f32115d6f499a2113
║  2d9056e7bb82271710eeae68ee57f4fcdd34f54c94096ecd6bf8bf039d793ee6ca96d317de322439f68ed919ee0b574041412bbec95a23051a1a0e33a7f8bfc8
║  567c4426ca8be46e4fc5e7ba879f95cb6293381696b35dfcde0786a5f67b669d5724c47b92fdfe7990bd0e30fa9e7b56e99a9764087b14771b6eb3116d0d0744
║  855a8dcdeb24fe50b71d0148876d103029af83ac5b2c86216b45a1507d7a80e6c09010beb45ac9f77c5f8cb8092c4692d7a0caeb07d24290e831e08447e05c54
║  990d20b5f2d96cbb123e3e8ccbe7f8dcaaad4c2ea3856043b15efaf6bba7c1a6520e9722bec569ccd900865ab7e3d85dd676383eea33d79856b73388ae8722cc
║  62f2d904806e32cee13cbadc2e21ab60f81929dd12a6c6bb78bc7ad349fb17fd82db4de39acc32fd2d5df5e918847aad65cd7f323d671f46f90e3e92389549b7
║  cf3018b1a94f96242ca27813a001f8b2dbf2de868576f18c22d98826ba2cdc92a57ff8f0dc0d5a65e321649ba6ebb80c838c4be3e54791fa38346a6f97f179c2
║  62cd3fdb9246956fdd957b26d5c4ae053ac327525e08fc018eb5f05cbc5fbe5a21b2945e518ee0cfc17a3d8bb856a7dcd803aecdccc4ab2e0be108f2d51e8bc6
║  bd4b56b1ed2fe52a70cec78517c5b0a5416bbdc8704b567c41f3ea6bc67c6ba2788f463b3176ece0aefa52251c1c054fe5ac6edff8604237b7332103040645c5
║  026df55936bc35da0f8b60f650bbbdf8349a0681473b779dbd5c65087ae01032d73b2b42412c936bf980280bd77e08156b73e108095f85331a7145fce01c4715
║  a8a7d4c8cfac39535bf5bf60b176dae44cbdc78b678cda383ffeaf78becdd533ab6b4de615881eb4927fc9689df67b816cf8383b3d05e185e18c53f64f87362b
║  42a9a2413f3b49c2c6f93681751cbc78d42943c5f436ce44e7b43463bbaf14c37d8c19b63f17f898e9901c32576e4f2f3525060102165b43ecbc228cd4e33a1d
║  e82d51df582700af21d3068a4cd46c1b97d14276fa2f5a5d6704c01d8d1bea83fe28a4fd4a2815e9868e389893824726b79fbe8ce55f3a2d37e3fb046e079212
║  6c59cc90334593d940514dac8f696f2cd6a5d9a39c351cac8daa263ee5e6985e765e9fbb6023a3a83658ab6aa93671ded1606ac9b6339b4a672b804933f2bac9
║  bf8edd3d5eaabfcfaf6b0ad5a0fa0956a41838510327bfa582c551a7cf2ef48a822c84bdf5832d56a32a3fdeea6a359e32416f07b6999b137a2244a07725960b
║  2f8ec603c78c593cb04cbdb13c6b4d89c861bd0eff52635515f35e6a291175c4581c040b069dae4df55002b3eb5c82f7989e459af85dfb0e5859daa384ce32b8
║  4325bbc7f9365973276c0aa972a3602c53a462dcfabfafe083d767d0fea2b207649b4560a7a268c55a5f1f500b5a3daa367efe26be4c27eed43faddddce042db
║  05a3a5f3a17fa4367baea336a106a49c6606c5333df24a4c3c2843a6cc918afb8c77c13d363c764573cb8b294ce9dc4fe3997dd5da097c80fd155b9c3ac2e2a5
║  1d7804bcac56e40355368fd92d31dfa1d39eb9451cf17c251882acffe4208b9cb06b729cbe20d9b7e6f50325ee3210f7b79c510d2bdca51a446f431995063a60
║  303f38ad026c1fde2491b955c01833d7bbc37b0ae057526f98a7432582dffff864c900b9388b80575bc75d0b1d205df2c4f9703bf9f6f750d6ef906118b93a1a
║  3da15080bf6fbce57be2107af5d26acd90d487278fe4140ab781a89a76b45bf9068381934c0935b5d6ea11a1b50559a2a42a532ce6591ac7a7bfe3ec184f1586
║  325854707ad1ffb26229e7d54b167dc4ff1c831d8bab90b5b52bd27fc85f6a9b823a4074a1da19935f09bfb94a51f20ab87a52a6af4af6c89c67374ca0fe5a61
║  3c29f41f816bd77feb1e4667ba7b4ec15c287e45d1f5479ac85ae5d9802cc1b8e3f437e27ace1b12b5d61b2a1e1cd17274cf0305a81c0caa9cb150caff54e5f9
║  9c4881f34e135b898b0cfe4abd96c65f12caf376631e507964a1256761b66aca3912c0ed1782acfc09f7b2126bfea73bc7c1d503cdeec441736bfc4fd87cc1f6
║  7281366533b13f47607388fd9ba678f27ec6692999df146ec53fefc0eab92672b3deacbcb08d68e8c44eeb3051e0ec789845450785255e224ea632af624e5f45
║  07d891760cfbcd06eb7b74253d2a15a2d195efa11177be7ad1222a200ec606267352b1e5cd9a24a1e7ea0a9dcc88da921a3aec08a5b0b982ba25a6b62ab902da
║  dd8d5358cb4b986a7d8231f63bddad872cb5e5c404d6f0aeafb5e0ba6a578ec750128927e0987d06f395dae2be0b73a37b9a5e27bb592c15bb1b99515da68f8b
║  870359d1eec916a1601c5186e55da6b75a92c1db489fda9f807ac2992e755095691121e7b72e05427c8effcce2488370a0aed939f537ee7fb1924a00dd6edb20
║  b40a3b254831ec5ce840292e6c533d03d1aa40c051e6c6525a3463a1b4484abd52dd6ac0b5d474df2bd74549bd7afc44d00f362bb9df64ed5d1349319a68fa58
║  e6a181aa39338e04340cdf6e237ebfc531713609661d8d3d487630881ebb575901e48af86a4b8e16b896f3eb92d63a4fcd65ffc29391566948746f146a68587c
║  25749df44743cbd07daa1c267bc4cf672bc597c274a1d99f63e28a5e9e784854bb36fe8e2fd5551f51cfbaf23c81f7ed896384c6abee1121008b080544b80280
║  a1710af449633ff48befd692c7d7881d5ea06b09f9fefb7389cf699f3e423b229fb76c8d64d089c6ea9dfe79d81535483a852fc724d02b0cdc108c1d6fe20dac
║  b5d4f3c30687246694cd8891a8bbfbf41227265e97a114907727b44722e301bcd066420c0d3d47363571f6fed3f8d7d0fea7550536369a02ec65cb4d318323c5
║  019f500a1625231288664c4868e65bf1a362328fd3f22e32eda09496dd5abf4ae02e95b30946071a428a74b9e699aa75ba784eebbc3a259be19fd67d4b41d6be
║  4442bc848832bf829b7fe427f66dce25e9cbd3bf0a93c58d4a9615be20a40f718ae89df550f549e2e45ae3546c14c47cf02f648dd548c360d9fe02909c9740dc
║  aeb00995f02edeb54a2b28dcba5bde23b861be8f5eafd8b5e2e4b729e4b706f8bc9bf20479d8d7d8aa634fd7af05e7c9cff2d8147350dd182cec0ddbcab0b203
║  a55936c57d7208ff381d15e74edf52f1ca30383f94e79d29b8ac2a82537e777b5271f98ede0153d7dfb69a81f529c1c3708a9ca3b5c81a05df5dd03267335e3a
║  2a250d288fa9472bb5952932324e802debdd2d56adcfe1e206f34760213ccef8c945ba78cba405cac53c02499ee74992a427c2d7aa3add0b4d49a33c11dfb05d
║  744758d9f5442c312c9c9c8bb20734940ec894753d6bf050e26b3e97a2348f55c931c676bce819fe49c346057853460045e13018e4048edda414f2161adde290
║  71c8ebb5354bb76a43c3997b12dd0f7f4b9232bb9c1d15e1471e2ae235f453f0cc2ba222bce0fdcc76b8983a4ac3586d3bea2bc793de051a77ce3f9d62c9f482
║  416c91ae5a431dd169d6aee86ee2706b76fc0c235526de852e65b4044144d8c43ff34bb08d2a3ae2ee70042ec6d4cbecc705b8a2588e4afff0fae9414c95df2a
║  a41cff944f21217a408c1ea34baafb53fedc83b9850679b686a261708ba4d6c48fc7c86a0a137ae8544144bb41356a46ba7cc862ed4d99dcf2c8ea77e810273d
║  1e0e6fa04a085c01e16f0a9f3b1ac4e7d66503f98c3561ba86f587ff4964386c72d7670bbcbbb91b640f5b535b27136491041095436180d7c8d0d5d9fb1f0e99
║  df3f6a4989659da305cfdc481f0ebf555da3421cb43858e4301f20446c7040e5c84147af5ea435ed795f3ab41adc155d01ec897665e4bafea71bac929fa0a27b
║  755573a6bd7a58175e02066d7f69c54f0f2e8afac2242bb63b7b92e3e0d7bf3768453d60245fdeda5197e3502f0df121082174d33795e2bcd05393f86b80f44a
║  52fd66221e03400af820e4547c6388db82c04d74bf08233decadd0914d132f8a4b25944f009b0052e4bcec0458cf325193efac1971675846e342eebcd3b530c8
║  0b6980f7aa7ca0cdd1ac1ecefdf1504462d31ae01f96ec0d8c87cafe86c32e7806692c0b05c16d48b38eedb37765936054d98ccc4d69440f884c8d326a6a3a26
║  b3ca6ba5fc6d260800f87de1cd645bc8aede6fda0d6ec504ca0e8f590716412d225b687f80b372889c7d29d2ebd1eafa4bb9122d88ff7ac72b4eaeae4b32fd2c
║  ad6303c97aecbd5e3721e974dea61983877aebda716592727d84ba2dd233da21da484555c355c9f56947a41d6ac83f9004a024f69139d73a527ace574dc426c1
║  9f271a1a177a3d0036bf2d07448e406849566c69d6e8062a62b31a726e8b026c920a3cf6b881dddd651af75d9e888d0ff90d7bea5ed2551216d5e5a0c18be622
║  5c2c3e205d4c22c14f86062d0092a5ab483eddee51344e0ade47f9fecd416cd899a68b47462c6403b2343ab3b69f87e850ffb3444ee83672cb6a212d987f701a
║  66dfdc29725f09052e2cf4e1acbe579822f7c680b11e8512aabc7852bfb3946384a7ce11a5a99c3309ae356f0a7b0d0b1baf645c8f8035d4c8ceeb4c789b96be
║  5d5cf92fbfcedfd0e9e9cdf0f2bb2939d0b96fcbcf771585077dbfb8780865368dbdf75ea8d29854ed35531ba732463585a5e2a61c9d0553a272131983b92dd0
║  1899f6442fde9d8d327d6b1632178c57cd732a9abf8dcc1ffd631ca2caba6b2be1b58cb1e574cbc63572acacb2e8ba8bf577652451e5dd7eb902eee8fbc09eb1
║  0305c45e5476c3fd8d00991c2a9bba87f76bfa71ddfe2c7e1ebe72ef7144b2ac868091219fdcc9c86095fda42ad3eade75df9f3532ab37ea334aeb098285fa56
║  b786e4571a5a83fd9853a792558c543788348eabca6ec247f17f354810c7766820fbb87bb2d22f6ce688ed7d47fadd00fccc084f210f6ce18d512494b8ed0231
║  2fa5752d4558d2764d39ebc42b957af591e235fdf7bf57d256bb1c0935798757be91ff06c97450e7d5461995a62fd2a700650a6eb54a7863a32e3b186424facb
║  110b55f5f6367a79799b8613c31d971dfb56704e010115e5aa80772f81ed6fc00bdce3ee91f702bffc7a6c0fdefcc155ae791e535351da7da61c1f3b5436f596
║  0e30400fedf41656423ec42c2acbb7ae9740715c315263e989e03ff6bf43c0404c557768b605d45905640da451ca2ddb15c8c20c2a561b6918d09b187d1664b0
║  1b33472701779d2982dc6f7bdd8b2b4070a7386849b7a5031d6a8c91d24f0ed52f59449e153f6fc8bd065a639d51880e5c8e87b0b86266207eebc83c07a0b50f
║  a34976d95392cac9e8dfa6c7afc7fef25510bca6d66c8d9581ebb4e2a76385936a3d19565b6bc622a4ab9dac3b6258f25b18c8d1b0cdd9730fc81230ea5b7917
║  1638e37bf8c46eb8209296d1fc65fe1416cc3208a86140b832584bacea88763ba7bfa0d0233a3756a96e8f280cd0bb347427b101ead82ff73d0772e26d7aa48d
║  e2a5b8ac260ba119634649cc4e6b2c7da8612c6ecbafc1bdd5dc51773a3ab2d4c9f33af4baf45249bd7b6910c8610de1f76cce7942afacd11c8438500f66eef4
║  fe808580f391eb1e5435110de35e5e86c3a329c05e6c890bec6a3c888ee757631d6210e36277ef8f1f37ef3ffb286d75f1ae26b326b0a7f9bcdb4254d5cff35f
║  a4d5d6c4504dd251bfcbbb0735f02476186d2cbd54553ae4e8aee7f271be09e38cde0b65b2ff8c33a804300fc227b797d3e14d2ab210e54874b7f617f8b0a1ca
║  15b61f8bf78accd6cbc6823691922945a6a63a5a122af403d396cd3830d6932a3f72a1a9a763441bdfbf1e1b6e7fb17415ad5d96174cb0b182e7d50a81471add
║  56df4f6c4008bc5d8157855c04e0e558489079c9a0845d338bff4edde1dc64bc80a804befa59ec7a397dd4b8d53f93da6ce703a13ec99ce46d8873e4832b6ab1
║  cf129be86ae0253f36dfe4d1587be3405fe12fc7c3d8cc586566a947f061c34447b4aafae955658a00ee7c1d1ba6a238e29a9d5218ba6763b1af8e36cad9a77c
║  641bd56c7623f6e27834bf07a38112fa087b74d48563f2a80b664bfac533c5cc0ded9a60359f488525bbbaf9270ad60853ce2ae53987e973b785208dbb0f9dd7
║  90a5ed000517378ba5ecf0f13d7a8b98f32f4044bcec7089909cc2f438d8f2f5fc0b6f7da5b2f44a616f7798a2bae40000000000000000000000000000000000
║  0000000000000000000000030c11161c21272f
╚═══ 1 ═══╝
*)
