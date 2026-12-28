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
