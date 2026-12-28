(*
UAGL ─ MlkemInvNtt_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_poly_invntt: the Gentleman-Sande levels of NttTreeT (ireduce_level) with
   a Barrett reduction on every sum, then a Montgomery product with 1441.

   itw_ok               table index 2^(8-l) - 1 - j holds the inverse twiddle of
                        block j of level l
   poly_invntt_code     coefficients at r: V becomes map fin_coef (icode V 8)
   uagl_poly_invntt_h   V = ntt P: r[i] = 2^16 P[i] (mod q), |r[i]| < q
   uagl_ntt_roundtrip   mlkem_poly_ntt; mlkem_poly_invntt: r[i] = 2^16 P[i] (mod q)
   Condition: |V[i]| <= 32767. *)
require import AllCore IntDiv List StdOrder StdBigop BitEncoding.
(*---*) import IntOrder BitReverse BS2Int Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256.
require import NttTree.
from Spec require import GFq Rq.
(*---*) import Zq BigDom.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import Listred.

(* ------------------------------------------------------------------------- *)
(* The table index used by the inverse transform                             *)

section.
hint simplify bs2int_nil, bs2int_cons.

lemma brpair k j : 1 <= k < 8 => 0 <= j < 2^(7-k) =>
  bitrev (2^(8-k) - 1 - j) = 128 - bitrev (j + 2^(7-k)).
proof.
move=> hk hj.
have: j \in range 0 (2^(7-k)) by rewrite mem_range.
have: k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 by smt().
move=> [|[|[|[|[|[|]]]]]] ->> /=; clear hk hj;
  move: j; rewrite -allP /range -iotaredE /=;
  by with hint +listred (rewrite /bitrev; cbv delta).
qed.
end section.

lemma tw32_mod x : tw32 (x %% 3329) = tw32 x.
proof. by rewrite /tw32 /cq modzMml. qed.

lemma itw_ok k j : 1 <= k < 8 => 0 <= j < 2^(7-k) =>
  W32.to_sint g_mlkem_zetas.[2^(8-k) - 1 - j] = tw32 (izv k j).
proof.
move=> hk hj.
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts k _; 1: smt().
rewrite zetas_ok 1:/# /zpow brpair // /izv /=.
rewrite E_even 1:/# /zpw /= tw32_mod; congr.
have hb := bitrev_rg (j + 2^(7-k)); rewrite /= in hb.
by rewrite (pmod_small (128 - _)) 1:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* One level: ireduce_level with a Barrett reduction on every sum             *)

op ilev (v : wpoly) (k : int) : wpoly =
  Array256.init (fun i => if i %% 2^(k+1) < 2^k then reduce_coef (ireduce_level v k).[i]
                          else (ireduce_level v k).[i]).

lemma ilev_val (v : wpoly) (k j t : int) :
  1 <= k <= 7 => 0 <= j < 2^(7-k) => 0 <= t < 2^k =>
     (ilev v k).[j * 2^(k+1) + t]
       = reduce_coef (v.[j * 2^(k+1) + t] + v.[j * 2^(k+1) + 2^k + t])
  /\ (ilev v k).[j * 2^(k+1) + 2^k + t]
       = mmr32 (v.[j * 2^(k+1) + 2^k + t] - v.[j * 2^(k+1) + t]) (tw32 (izv k j)).
proof.
move=> hk hj ht.
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts k hk.
have [hb0 hb1] := blk_bnd k j hk hj.
have [e1 e2] := ireduce_leveliE v k j t _ _ _; 1..3: smt().
have m1: (j * 2^(k+1) + t) %% 2^(k+1) = t by rewrite modzMDl pmod_small /#.
have m2: (j * 2^(k+1) + 2^k + t) %% 2^(k+1) = 2^k + t.
+ by rewrite -addzA modzMDl pmod_small /#.
rewrite /ilev !Array256.initiE 1,2:/# /= m1 m2 /= e1 e2 /=.
have ->: t < 2^k by smt().
by have ->: ! (2^k + t < 2^k) by smt().
qed.

lemma ilev_bnd (v : wpoly) (k : int) :
  1 <= k <= 7 => cbnd v 32767 => cbnd (ilev v k) 3328.
proof.
move=> hk hv i hi.
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts k hk.
pose j := i %/ 2^(k+1); pose r := i %% 2^(k+1).
have hr: 0 <= r < 2^(k+1) by rewrite /r; smt(modz_cmp expr_gt0).
have hie: i = j * 2^(k+1) + r by rewrite /j /r -divz_eq.
have hj: 0 <= j < 2^(7-k).
+ rewrite /j divz_ge0 1:/# /=; split; 1: smt().
  by move=> _; rewrite ltz_divLR 1:/# f2 /#.
have [hb0 hb1] := blk_bnd k j hk hj.
case: (r < 2^k) => hrk.
+ have [e1 _] := ilev_val v k j r hk hj _; 1: smt().
  rewrite hie e1 reduce_coef_sint.
  have h1 := hv (j * 2^(k+1) + r) _; 1: smt().
  have h2 := hv (j * 2^(k+1) + 2^k + r) _; 1: smt().
  rewrite W32.to_sintD_small /=; 1: smt().
  by have := barrett_bnd (W32.to_sint v.[j * 2^(k+1) + r] + W32.to_sint v.[j * 2^(k+1) + 2^k + r]) _;
     smt().
have [_ e2] := ilev_val v k j (r - 2^k) hk hj _; 1: smt().
have ->: i = j * 2^(k+1) + 2^k + (r - 2^k) by smt().
by rewrite e2; have := mmr_bnd (v.[j * 2^(k+1) + 2^k + (r - 2^k)] - v.[j * 2^(k+1) + (r - 2^k)])
     (izv k j); smt().
qed.

lemma ilev_cgr (P v : wpoly) (k : int) :
  1 <= k <= 7 => icgr P v k => cbnd v 32767 => icgr P (ilev v k) (k + 1).
proof.
move=> hk hcg hv.
have hov: novf v k.
+ by apply (novf_bnd v k (fun _ => 32767)) => //; smt().
have h := icgr_step P v k _ hcg hov; 1: smt().
apply (icgr_cgr P (ireduce_level v k)) => //; 2: smt().
move=> i hi; rewrite /ilev Array256.initiE //=.
case: (i %% 2^(k+1) < 2^k) => _ //.
by rewrite reduce_coef_sint barrett_cong.
qed.

op icode (V : wpoly) (n : int) : wpoly =
  foldl (fun (v : wpoly) (k : int) => ilev v k) V (range 1 n).

lemma icode1 V : icode V 1 = V.
proof. by rewrite /icode range_geq. qed.

lemma icodeS V n : 1 <= n => icode V (n + 1) = ilev (icode V n) n.
proof. by move=> hn; rewrite /icode rangeSr // foldl_rcons. qed.

lemma icode_bnd (V : wpoly) (n : int) :
  1 <= n <= 8 => cbnd V 32767 =>
  cbnd (icode V n) 32767 /\ (2 <= n => cbnd (icode V n) 3328).
proof.
move=> hn hv.
have: forall m, 0 <= m => m <= 7 =>
  cbnd (icode V (m + 1)) 32767 /\ (1 <= m => cbnd (icode V (m + 1)) 3328).
+ elim/intind.
  * by rewrite /= icode1.
  move=> m hm ih hm7.
  have [h1 _] := ih _; 1: smt().
  rewrite icodeS 1:/#.
  have hb := ilev_bnd (icode V (m + 1)) (m + 1) _ h1; 1: smt().
  by split => [i hi | _]; [have := hb i hi; smt() | ].
by move=> h; have := h (n - 1) _ _; 1,2: smt(); rewrite /= => -[#] -> h3 /#.
qed.

lemma icode_cgr (P V : wpoly) (n : int) :
  1 <= n <= 8 => icgr P V 1 => cbnd V 32767 => icgr P (icode V n) n.
proof.
move=> hn hcg hv.
have: forall m, 0 <= m => m <= 7 => icgr P (icode V (m + 1)) (m + 1).
+ elim/intind.
  * by rewrite /= icode1.
  move=> m hm ih hm7.
  rewrite icodeS 1:/#.
  have [hb _] := icode_bnd V (m + 1) _ hv; 1: smt().
  by apply ilev_cgr => //; [smt() | apply ih; smt()].
by move=> h; have := h (n - 1) _ _; 1,2: smt().
qed.

(* ------------------------------------------------------------------------- *)
(* One butterfly                                                              *)

lemma ibfly_step (V C : wpoly) (L jb t : int) :
  1 <= L <= 7 => 0 <= jb < 2^(7-L) => 0 <= t < 2^L => cbnd V 32767 =>
  (forall i, 0 <= i < 256 =>
     C.[i] = if i < jb * 2^(L+1) + t \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + t + 2^L)
             then (ilev (icode V L) L).[i] else (icode V L).[i]) =>
  let W = icode V L in
  let lo = jb * 2^(L+1) + t in
  let hi = jb * 2^(L+1) + 2^L + t in
  let sa = W32.to_sint W.[lo] in
  let sb = W32.to_sint W.[hi] in
     0 <= lo < 256 /\ 0 <= hi < 256 /\ hi = lo + 2^L
  /\ C.[lo] = W.[lo] /\ C.[hi] = W.[hi] /\ `|sa| <= 32767 /\ `|sb| <= 32767
  /\ forall i, 0 <= i < 256 =>
       ((C.[lo <- W32.of_int (barrett_int (sa + sb))])
          .[hi <- W32.of_int (mont_int (tw32 (izv L jb) * (sb - sa)))]).[i]
       = if i < jb * 2^(L+1) + (t + 1)
            \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + (t + 1) + 2^L)
         then (ilev (icode V L) L).[i] else (icode V L).[i].
proof.
move=> hL hjb ht hV hC /=.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts L hL.
have [hb0 hb1] := blk_bnd L jb hL hjb.
have [hW _] := icode_bnd V L _ hV; 1: smt().
have [e1 e2] := ilev_val (icode V L) L jb t hL hjb ht.
have ha := hW (jb * 2^(L+1) + t) _; 1: smt().
have hb := hW (jb * 2^(L+1) + 2^L + t) _; 1: smt().
have ec1 := hC (jb * 2^(L+1) + t) _; 1: smt().
have ec2 := hC (jb * 2^(L+1) + 2^L + t) _; 1: smt().
have v1: (ilev (icode V L) L).[jb * 2^(L+1) + t]
       = W32.of_int (barrett_int (W32.to_sint (icode V L).[jb * 2^(L+1) + t]
                                  + W32.to_sint (icode V L).[jb * 2^(L+1) + 2^L + t])).
+ by rewrite e1 /reduce_coef W32.to_sintD_small //=; smt().
have v2: (ilev (icode V L) L).[jb * 2^(L+1) + 2^L + t]
       = W32.of_int (mont_int (tw32 (izv L jb)
                               * (W32.to_sint (icode V L).[jb * 2^(L+1) + 2^L + t]
                                  - W32.to_sint (icode V L).[jb * 2^(L+1) + t]))).
+ rewrite e2 /mmr32 W32.to_sintB_small /=; 1: smt().
  by have ->: `|W32.to_sint (icode V L).[jb * 2^(L+1) + 2^L + t]
               - W32.to_sint (icode V L).[jb * 2^(L+1) + t]| < 65536 by smt().
do! split; 1..9: smt().
move=> i hi.
rewrite !Array256.get_setE 1,2:/#.
case: (i = jb * 2^(L+1) + 2^L + t) => [->> | h2].
+ by rewrite /= ifT 1:/# v2.
case: (i = jb * 2^(L+1) + t) => [->> | h1].
+ by rewrite /= ifT 1:/# v1.
by rewrite /= hC //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Loop invariants                                                            *)

lemma lg_pow8 l : 0 <= l <= 8 => lg (2^l) = l.
proof.
move=> hl; case: (l = 8) => [->> // | h8].
by apply lg_pow; smt().
qed.

op [opaque] imid (V : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st : int) =
     r + 1024 <= 18446744073709551616 /\ cbnd V 32767 /\ frame32 m0 m r
  /\ 1 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) - 1 <= k <= 2^(8 - lg len) - 1
  /\ st = (2^(8 - lg len) - 1 - k) * 2^(lg len + 1) /\ 0 <= st <= 256
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < st then (ilev (icode V (lg len)) (lg len)).[i]
                            else (icode V (lg len)).[i].

op [opaque] iinn (V : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st jend j : int) =
     r + 1024 <= 18446744073709551616 /\ cbnd V 32767 /\ frame32 m0 m r
  /\ 1 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) - 1 <= k <= 2^(8 - lg len) - 2
  /\ st = (2^(8 - lg len) - 2 - k) * 2^(lg len + 1) /\ 0 <= st /\ st + 2 * len <= 256
  /\ jend = st + len /\ st <= j <= st + len
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < j \/ (st + len <= i < j + len)
                            then (ilev (icode V (lg len)) (lg len)).[i]
                            else (icode V (lg len)).[i].

lemma imid_base V m0 r m len k st :
  imid V m0 r m len k st =>
     r + 1024 <= 18446744073709551616 /\ cbnd V 32767 /\ frame32 m0 m r
  /\ 2 <= len <= 128 /\ 0 <= k <= 127 /\ 0 <= st <= 256.
proof.
rewrite /imid => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC.
have [_ [_ [f3 [f4 [f5 [_ [_ f8]]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma iinn_base V m0 r m len k st jend j :
  iinn V m0 r m len k st jend j =>
     r + 1024 <= 18446744073709551616 /\ cbnd V 32767 /\ frame32 m0 m r
  /\ 2 <= len <= 128 /\ 0 <= k <= 126 /\ 0 <= st /\ st + 2 * len <= 256
  /\ jend = st + len /\ st <= j <= st + len.
proof.
rewrite /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hje hj0 hj1 hC.
have [_ [_ [f3 [f4 [f5 [_ [_ f8]]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma iout_imid V m0 r m len k :
  r + 1024 <= 18446744073709551616 => cbnd V 32767 => frame32 m0 m r =>
  1 <= lg len <= 8 => len = 2^(lg len) => k = 2^(8 - lg len) - 1 =>
  coefs_at m r = icode V (lg len) => len < 256 =>
  imid V m0 r m len k 0.
proof.
move=> hr hV hfr hl hlen hk hC hlt; rewrite /imid.
have hl7: lg len <= 7 by case: (lg len = 8) => h; [move: hlen; rewrite h /= /# | smt()].
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma imid_out V m0 r m len k st :
  imid V m0 r m len k st => 256 <= st =>
     1 <= lg (2 * len) <= 8 /\ 2 * len = 2^(lg (2 * len))
  /\ k = 2^(8 - lg (2 * len)) - 1
  /\ coefs_at m r = icode V (lg (2 * len)).
proof.
rewrite /imid => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
have ek: 2^(8 - l) - 1 - k = 2^(7 - l).
+ apply (mul_cancel _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2; smt().
have e2: 2 * len = 2^(l + 1) by rewrite hlen -/l f1.
have el: lg (2 * len) = l + 1 by rewrite e2 lg_pow8 /#.
rewrite el e2 /=.
have ->: 8 - (l + 1) = 7 - l by ring.
do! split; 1..3: smt().
apply Array256.tP => i hi.
by rewrite hC // ifT 1:/# icodeS 1:/#.
qed.

lemma imid_iinn V m0 r m len k st :
  imid V m0 r m len k st => st < 256 =>
     0 <= k < 128
  /\ W32.to_sint g_mlkem_zetas.[k] = tw32 (izv (lg len) (2^(8 - lg len) - 2 - (k - 1)))
  /\ iinn V m0 r m len (k - 1) st (st + len) st.
proof.
rewrite /imid /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hlt.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
have hjb: 2^(8 - l) - 1 - k < 2^(7 - l).
+ apply (mul_lt _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2.
have hb := blk_bnd l (2^(8 - l) - 1 - k) _ _; 1,2: smt().
have ez := itw_ok l (2^(8 - l) - 1 - k) _ _; 1,2: smt().
have ->: 2^(8 - l) - 2 - (k - 1) = 2^(8 - l) - 1 - k by ring.
have e3: 2^(8 - l) - 1 - (2^(8 - l) - 1 - k) = k by ring.
move: ez; rewrite e3 => ez.
by do! split => //; try by smt().
qed.

lemma iinn_imid V m0 r m len k st jend j :
  iinn V m0 r m len k st jend j => jend <= j =>
  imid V m0 r m len k (jend + len).
proof.
rewrite /imid /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hje hj0 hj1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
by do! split => //; try by smt().
qed.

lemma iinn_step V m0 r m len k st jend j :
  iinn V m0 r m len k st jend j => j < jend =>
  let W = icode V (lg len) in
  let jb = 2^(8 - lg len) - 2 - k in
  let sa = W32.to_sint W.[j] in
  let sb = W32.to_sint W.[j + len] in
     0 <= j < 256 /\ 0 <= j + len < 256
  /\ (coefs_at m r).[j] = W.[j] /\ (coefs_at m r).[j + len] = W.[j + len]
  /\ `|sa| <= 32767 /\ `|sb| <= 32767
  /\ iinn V m0 r
       (storeW32 (storeW32 m (r + 4 * j) (W32.of_int (barrett_int (sa + sb))))
                 (r + 4 * (j + len))
                 (W32.of_int (mont_int (tw32 (izv (lg len) jb) * (sb - sa)))))
       len k st jend (j + 1).
proof.
rewrite /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hje hj0 hj1 hC hlt /=.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 [f7 f8]]]]]]] := lvl_facts l _; 1: smt().
pose jb := 2^(8 - l) - 2 - k.
pose t := j - st.
have hjb: 0 <= jb < 2^(7 - l) by smt().
have hC': forall i, 0 <= i < 256 =>
   (coefs_at m r).[i] = if i < jb * 2^(l+1) + t \/
                           (jb * 2^(l+1) + 2^l <= i < jb * 2^(l+1) + t + 2^l)
                        then (ilev (icode V l) l).[i] else (icode V l).[i].
+ by move=> i hi; rewrite hC //; smt().
have := ibfly_step V (coefs_at m r) l jb t _ hjb _ hV hC'; 1,2: smt().
have elo: jb * 2^(l+1) + t = j by smt().
have ehi: jb * 2^(l+1) + 2^l + t = j + len by smt().
rewrite /= elo ehi => [#] hlo0 hlo1 hhi0 hhi1 _ e1 e2 ha hb hnew.
do! split => //.
+ by apply frame32_store; [apply frame32_store | ] => //; smt().
+ smt().
+ smt().
move=> i hi.
rewrite coefs_store 1:/# coefs_store 1:/# hnew //.
have ->: jb * 2^(l+1) + (t + 1) = j + 1 by smt().
have ->: jb * 2^(l+1) + 2^l = st + len by smt().
by have ->: 2^l = len by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The result                                                                 *)

lemma intt_leaves (p v : wpoly) (B : int) :
  0 <= B => B + 7 * 3329 < 2^31 => cbnd p B => liftw v = ntt (liftw p) => icgr p v 1.
proof.
move=> ge0B hB hbnd hv; have [_ hl] := ntt_link p B ge0B hB hbnd.
have [_ hs] := ntt_alg p B ge0B _ hbnd => //.
apply icgr_leaves => j t rgj rgt; rewrite -hs //.
have [e7 e1] : 2^(8-1) = 128 /\ 2^1 = 2 by done.
have : (liftw v).[j * 2^1 + t] = (liftw (reduce_tree p 1)).[j * 2^1 + t] by rewrite hl hv.
by rewrite !liftwE 1,2:/# => /eq_incoeff; rewrite /coeffcgr qE.
qed.

op fin_coef (w : W32.t) : W32.t = W32.of_int (mont_int (W32.to_sint w * 1441)).

lemma fin_coef_val (w : W32.t) :
  `|W32.to_sint w| <= 3328 =>
     W32.to_sint (fin_coef w) = mont_int (W32.to_sint w * 1441)
  /\ -3329 < mont_int (W32.to_sint w * 1441) < 3329.
proof.
move=> hw; have hm := mont_int_bnd (W32.to_sint w * 1441) _; 1: smt().
by rewrite /fin_coef W32.to_sintK_small /=; smt().
qed.

lemma invres (P V : wpoly) (B : int) :
  0 <= B => B + 7 * 3329 < 2^31 => cbnd P B => cbnd V 32767 =>
  liftw V = ntt (liftw P) =>
     (forall i, 0 <= i < 256 =>
        W32.to_sint (Array256.map fin_coef (icode V 8)).[i] %% 3329
        = (65536 * W32.to_sint P.[i]) %% 3329)
  /\ (forall i, 0 <= i < 256 =>
        `|W32.to_sint (Array256.map fin_coef (icode V 8)).[i]| < 3329).
proof.
move=> hB0 hB hP hV hl.
have hc1 := intt_leaves P V B hB0 hB hP hl.
have hc8 := icode_cgr P V 8 _ hc1 hV; 1: smt().
have [_ hb8] := icode_bnd V 8 _ hV; 1: smt().
have hb := hb8 _; 1: done.
split => i hi; rewrite mapiE //.
+ have [-> _] := fin_coef_val (icode V 8).[i] (hb i hi).
  rewrite mont_int_169.
  have /= t := icgr_top P (icode V 8) i hc8 hi.
  have [c hc] := cong_ex _ _ t.
  rewrite hc.
  have ->: (128 * W32.to_sint P.[i] + c * 3329) * 1441 * 169
         = (9344 * W32.to_sint P.[i] + c * 243529) * 3329 + 65536 * W32.to_sint P.[i] by ring.
  by rewrite modzMDl.
by have := fin_coef_val (icode V 8).[i] (hb i hi); smt().
qed.

lemma invres_lift (P V : wpoly) (B : int) :
  0 <= B => B + 7 * 3329 < 2^31 => cbnd P B => cbnd V 32767 =>
  liftw V = ntt (liftw P) =>
  liftw (Array256.map fin_coef (icode V 8))
  = Array256.map (fun c => incoeff 65536 * c) (liftw P).
proof.
move=> hB0 hB hP hV hl; have [h _] := invres P V B hB0 hB hP hV hl.
apply Array256.tP => i hi.
rewrite liftwE // !mapiE //= -incoeffM.
have := h i hi; rewrite mapiE // => e.
by apply/eq_incoeff; rewrite /coeffcgr qE e.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_invntt                                                          *)

lemma lvl8 l : 1 <= l <= 8 => 2 <= 2^l <= 256 /\ (256 <= 2^l => l = 8).
proof.
move=> hl; case: (l = 8) => [->> // | h8].
have: 0 <= l <= 7 by smt().
by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>.
qed.

hoare poly_invntt_code (V : wpoly) (_r : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_invntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = V /\ cbnd V 32767 /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _r) = Array256.map fin_coef (icode V 8) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ UGhost.safe /\ to_uint _r + 1024 <= 18446744073709551616 /\
       cbnd V 32767 /\ frame32 _m Glob.mem (to_uint _r) /\ 0 <= to_uint v_j <= 256 /\
       coefs_at Glob.mem (to_uint _r) = part fin_coef (icode V 8) (to_uint v_j)).
- wp; ecall (fqmul_h v_a (W64.of_int 1441)); auto => /> &hr hsafe hs hV hfr hj0 hj1 hC hlt.
  have hj: to_uint v_j{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have az := addr32 _r v_j{hr} hs _; 1: smt().
  have ej1: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
  have e1441: to_sint (W64.of_int 1441) = 1441 by rewrite sint_small.
  have lA: loadW32 Glob.mem{hr} (to_uint _r + 4 * to_uint v_j{hr})
           = (icode V 8).[to_uint v_j{hr}].
  + by rewrite coefs_load 1:/# hC part_at.
  have [es hb] := sext_sint (icode V 8).[to_uint v_j{hr}].
  rewrite az lA es e1441 trunc_of ej1 /=.
  split; first by smt().
  move=> _ _; split; first by smt().
  split; first by apply frame32_store => //; smt().
  split; first by smt().
  by rewrite coefs_store 1:/# hC -part_step 1:/#.
wp.
while (v_r = _r /\ UGhost.safe /\ to_uint _r + 1024 <= 18446744073709551616 /\
       cbnd V 32767 /\ frame32 _m Glob.mem (to_uint _r) /\
       1 <= lg (to_uint v_len) <= 8 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
       to_uint v_k = 2^(8 - lg (to_uint v_len)) - 1 /\
       coefs_at Glob.mem (to_uint _r) = icode V (lg (to_uint v_len))).
- wp.
  while (v_r = _r /\ UGhost.safe /\
         imid V _m (to_uint _r) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)).
  + wp.
    while (v_r = _r /\ UGhost.safe /\
           v_zeta = W64.of_int (tw32 (izv (lg (to_uint v_len))
                                          (2^(8 - lg (to_uint v_len)) - 2 - to_uint v_k))) /\
           iinn V _m (to_uint _r) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)
                (to_uint v_jend) (to_uint v_j)).
    * wp; ecall (fqmul_h v_zeta v_d); wp; ecall (barrett_h v_s); auto => /> &hr hsafe hinn hlt.
      have [#] hr hV hfr hln0 hln1 hk0 hk1 hs0 hs1 hje hj0 hj1 :=
        iinn_base _ _ _ _ _ _ _ _ _ hinn.
      have hjlt: to_uint v_j{hr} < to_uint v_jend{hr}.
      + by move: hlt; rewrite ltv //; smt().
      have := iinn_step _ _ _ _ _ _ _ _ _ hinn hjlt => /= [#] hj0' hj1' hjl0 hjl1 eA eB ha hb hnew.
      have ej1: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1.
      + by rewrite uaddc //; smt().
      have ejl: to_uint (u_add v_j{hr} v_len{hr}) = to_uint v_j{hr} + to_uint v_len{hr}.
      + by rewrite uaddv //; smt().
      have azl := addr32 _r (u_add v_j{hr} v_len{hr}) hr _; 1: by rewrite ejl; smt().
      rewrite ejl in azl.
      have az := addr32 _r v_j{hr} hr _; 1: smt().
      have lA: loadW32 Glob.mem{hr} (to_uint _r + 4 * to_uint v_j{hr})
               = (icode V (lg (to_uint v_len{hr}))).[to_uint v_j{hr}].
      + by rewrite coefs_load 1:/# eA.
      have lB: loadW32 Glob.mem{hr} (to_uint _r + 4 * (to_uint v_j{hr} + to_uint v_len{hr}))
               = (icode V (lg (to_uint v_len{hr}))).[to_uint v_j{hr} + to_uint v_len{hr}].
      + by rewrite coefs_load 1:/# eB.
      pose z := tw32 (izv (lg (to_uint v_len{hr})) (2^(8 - lg (to_uint v_len{hr})) - 2 - to_uint v_k{hr})).
      have hz: -1664 <= z <= 1664 by rewrite /z /tw32; apply cq_bnd.
      have ez: to_sint (W64.of_int z) = z by rewrite sint_small //; smt().
      rewrite azl az lA lB sadd_sext ssub_sext ez !trunc_of ejl ej1.
      split; first by smt().
      move=> _ _; split; first by smt().
      move=> _ _ _ _; split; first by smt().
      by move: hnew; rewrite /z.
    auto => /> &hr hsafe hmid hlt.
    have [#] hr hV hfr hln0 hln1 hk0 hk1 hs0 hs1 := imid_base _ _ _ _ _ _ _ hmid.
    have hst: to_uint v_start{hr} < 256 by move: hlt; rewrite ltc //; smt().
    have [#] hka hkb ez hinn := imid_iinn _ _ _ _ _ _ _ hmid hst.
    have [#] _ _ _ _ _ hk1' _ _ _ _ _ _ := iinn_base _ _ _ _ _ _ _ _ _ hinn.
    have ek1: to_uint (u_sub v_k{hr} W64.one) = to_uint v_k{hr} - 1 by rewrite usub1 //; smt().
    have eje: to_uint (u_add v_start{hr} v_len{hr}) = to_uint v_start{hr} + to_uint v_len{hr}.
    + by rewrite uaddv //; smt().
    rewrite ek1 eje /= /u_sext32 ez /=.
    split; first by smt().
    move=> mem safe j hn hsf hinn2.
    have [#] _ _ _ _ _ _ _ _ _ hje2 hj20 hj21 := iinn_base _ _ _ _ _ _ _ _ _ hinn2.
    have hj: to_uint v_start{hr} + to_uint v_len{hr} <= to_uint j.
    + by move: hn; rewrite ltv; [smt() | rewrite eje; smt() | rewrite eje; smt()].
    have ee: to_uint (u_add (u_add v_start{hr} v_len{hr}) v_len{hr})
             = to_uint v_start{hr} + to_uint v_len{hr} + to_uint v_len{hr}.
    + by rewrite uaddv eje //; smt().
    by rewrite ee; apply (iinn_imid _ _ _ _ _ _ _ _ _ hinn2).
  auto => /> &hr hsafe hs hV hfr hl0 hl1 hlen hk hC hlt.
  have [hp _] := lvl8 (lg (to_uint v_len{hr})) _; 1: smt().
  have hlt': to_uint v_len{hr} < 256 by move: hlt; rewrite ltc //; smt().
  split; first by apply iout_imid.
  move=> mem safe k st hn hsf hmid.
  have [#] _ _ hfr2 hln0 hln1 _ _ hs0 hs1 := imid_base _ _ _ _ _ _ _ hmid.
  have hst: 256 <= to_uint st by move: hn; rewrite ltc //; smt().
  have [#] h0 h1 h2 h3 h4 := imid_out _ _ _ _ _ _ _ hmid hst.
  by rewrite shl1 1:/#.
auto => /> &hr hs hV hsafe; split.
+ by rewrite /lg /= icode1.
move=> mem safe k len hn hsf hfr hl0 hl1 hlen hk hC.
have [hp hp8] := lvl8 (lg (to_uint len)) _; 1: smt().
have hl8: lg (to_uint len) = 8.
+ by apply hp8; move: hn; rewrite ltc //; smt().
split; first by rewrite hC hl8 part0.
move=> mem0 safe0 j hn2 hsf0 hfr0 hj0 hj1 hC0.
have ej: to_uint j = 256 by move: hn2; rewrite ltc //; smt().
by rewrite hC0 ej part256.
qed.

(* ------------------------------------------------------------------------- *)
(* Main results                                                               *)

hoare uagl_poly_invntt_h (P V : wpoly) (_r : W64.t) (_m : global_mem_t) (B : int) :
  UMlkem.f_mlkem_poly_invntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = V /\ cbnd V 32767 /\
    0 <= B /\ B + 7 * 3329 < 2^31 /\ cbnd P B /\ liftw V = ntt (liftw P) /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = Array256.map (fun c => incoeff 65536 * c) (liftw P) /\
    (forall i, 0 <= i < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] %% 3329
       = (65536 * W32.to_sint P.[i]) %% 3329) /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
conseq (poly_invntt_code V _r _m) => /> &hr hs hV hB0 hB hP hl hsafe mem safe hC hfr hsf.
have hlift := invres_lift P _ B hB0 hB hP hV hl.
have [h1 h2] := invres P _ B hB0 hB hP hV hl.
rewrite hC hlift; split; first by done.
by split => i hi0 hi1; [apply h1 | apply h2].
qed.

lemma uagl_poly_invntt_ll : islossless UMlkem.f_mlkem_poly_invntt.
proof.
proc.
while (0 <= to_uint v_j <= 256) (256 - to_uint v_j).
- move=> z; wp; call fqmul_ll; auto => /> &hr hj0 hj1 hlt.
  by have := step_ok v_j{hr} 256 _ _ hlt; smt().
wp.
while (1 <= lg (to_uint v_len) <= 8 /\ to_uint v_len = 2^(lg (to_uint v_len)))
      (256 - to_uint v_len).
- move=> z; wp.
  while (1 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
         to_uint v_start <= 512)
        (512 - to_uint v_start).
  + move=> z'; wp.
    while (1 <= lg (to_uint v_len) <= 7 /\ to_uint v_len = 2^(lg (to_uint v_len)) /\
           to_uint v_start < 256 /\ to_uint v_jend = to_uint v_start + to_uint v_len /\
           to_uint v_j <= to_uint v_jend)
          (to_uint v_jend - to_uint v_j).
    * move=> z''; wp; call fqmul_ll; wp; call barrett_ll; auto => /> &hr hl0 hl1 hlen hst hje hj hlt.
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
  auto => /> &hr hl0 hl1 hlen hlt.
  have [hp _] := lvl8 (lg (to_uint v_len{hr})) _; 1: smt().
  have hlt': to_uint v_len{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have hl7: lg (to_uint v_len{hr}) <= 7.
  + by case: (lg (to_uint v_len{hr}) = 8) => h; [move: hlen; rewrite h /= /# | smt()].
  have [f1 _] := lvl_facts (lg (to_uint v_len{hr})) _; 1: smt().
  split; first by smt().
  move=> st; split.
  + by move=> _ hs hv; rewrite ltc //; smt().
  move=> _ _ _; rewrite shl1 1:/#.
  have e2: 2 * to_uint v_len{hr} = 2^(lg (to_uint v_len{hr}) + 1) by rewrite {1}hlen f1.
  by rewrite e2 lg_pow8; smt().
auto => /> len; split.
+ move=> h0 h1 h2 h3; have [hp _] := lvl8 (lg (to_uint len)) _; 1: smt().
  by rewrite ltc //; smt().
move=> _ h0 h1 h2 j hj0 hj1 hj2.
by rewrite ltc //; smt().
qed.

phoare uagl_poly_invntt_ph (P V : wpoly) (_r : W64.t) (_m : global_mem_t) (B : int) :
  [ UMlkem.f_mlkem_poly_invntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = V /\ cbnd V 32767 /\
    0 <= B /\ B + 7 * 3329 < 2^31 /\ cbnd P B /\ liftw V = ntt (liftw P) /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = Array256.map (fun c => incoeff 65536 * c) (liftw P) /\
    (forall i, 0 <= i < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] %% 3329
       = (65536 * W32.to_sint P.[i]) %% 3329) /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_poly_invntt_ll (uagl_poly_invntt_h P V _r _m B). qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_ntt followed by mlkem_poly_invntt                               *)

module RT = {
  proc main (v_r : W64.t) : unit = {
    UMlkem.f_mlkem_poly_ntt(v_r);
    UMlkem.f_mlkem_poly_invntt(v_r);
  }
}.

hoare uagl_ntt_roundtrip (P : wpoly) (_r : W64.t) (_m : global_mem_t) (B : int) :
  RT.main :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = P /\
    0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B /\ UGhost.safe
    ==>
    (forall i, 0 <= i < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] %% 3329
       = (65536 * W32.to_sint P.[i]) %% 3329) /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
seq 1 : (v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
         0 <= B /\ B + 6 * 3329 < 65536 /\ cbnd P B /\
         liftw (coefs_at Glob.mem (to_uint _r)) = ntt (liftw P) /\
         (forall i, 0 <= i < 256 =>
            -1664 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i] <= 1664) /\
         frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe).
+ by ecall (uagl_poly_ntt_h P v_r Glob.mem B); auto => />.
ecall (uagl_poly_invntt_h P (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem B).
auto => /> &hr hs hB0 hB hP hl hb hfr hsafe.
split; first by split; [move=> i hi; have := hb i hi; smt() | smt()].
move=> _ _ mem safe _ _ _ hfr2 _.
by apply (frame32_trans _ Glob.mem{hr}).
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemInvNtt_UAGL_Proof.ec ◇
║  kapsam ─ 30168 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e59a4284b318a88245439cdfff80850c75f580b8c8f068ca1b3d05997e344a2b732e3fe47c0afddef18e8f8b8da5d29a2453458bfce0dac38e9780b73f140506
║
║  e76951358623b7dba1c10f102d280d656289b5ccaacd6dbb8444451643956b493a536f9acef8d11ce4f8b9badb91ab03113eb70d15597cca88cdd721b511d41f
║  c0ea20711b847973862912d4a64cc3fef58ffeb56295a691ec664fe9bdd41aceeba6421387adec1e9f0d58fb601793f680bfe0ee0abe298a5b2e20c0050f1cac
║  378ca1145c544cc84bdfe249a8240d3ffef164eca7c85e89b8b5c6e3fb58ccf0e81555f9979b1418b5b3311f0aab79adca013a5eb61381666fbb8e6e975a263b
║  9d4f41dc618dfdbe61f149f73e916dfc487b6708f34d59950dc2cebc3e18d72f572ba0c65d1ea02619cc8359782b6f3b7345306c48e598e818d0456a13fa00b7
║  c13a530dafda5b893bd47f222980be1b92759c666b02ff71775a30956347f69d1fc3eac0ec4073b81ac1a66992bf271d7517e1062e3f02483a1e59920f314540
║  64408fc590525d0a6639c852c509a2866c7319a210243c18be0409ab8912f0f78786d58ebc0f4d9882bc70089b37e037c9192f53d5f9f3bf6f5bb3cc0c8e28ac
║  c2f7ec325bed51e7312df66c9c0ab86bbf0756ce5017a94f0fba4e4529533f79367349e9a54f918d4bc37a98fbe605cd2992ca3640e00d269ba2c8af4fb5f243
║  ab2158c6491aeb7e2dda6e719e1a9505af731054aadb16086ee07fd07880ad4ba5493fe96eb595ea8952c302d50d61cbb67e1c6af815cd970510f349824d4e8d
║  7ca9c390a940389062c8025144b9f7c061ed2c3c64de24d4d8cb7bd18721edca979d1acd36d541c5f68cbd0a0f773c667b8af453af6ba56ccfa58d60b89005bb
║  ce7697f76055572c54e496e12877b69cb05247db8b2db7cccaa43b9212ad8e69fbfbb42a72e6b948f54cff25b1ec0b5252cc5fabc11fdafefce2bd3ce77994e5
║  f28afb8df5cb099fccc48a799cae4deff2a2df599da0bb6da8cb1c116b36b1ecc61abd9cd1f82911d470d90f6ff6a74266c99641010f04f4766e2bc55cf61303
║  a186a4af419a71c9df47f785057495eba8de22a1905a102594d837e8991fb11017305b87881167f00bd8b43930f4b133d43c8d40c81cf2840420b652429546cf
║  7b8efb9bce54553aa43584cb46ea9c406bec3b54e7aed9ff975c00ef08816efce3b5f74479dd2bf572ee3ea347ebf230ecd22bca7d572bec5118f915e4958bf0
║  b6d2b2733fba3b3c16de77cdbb5aaec778e8952d3acc5e0c6157c0615919cd208ea4b4bf533abd3078e34f66f73b7866badc67e5ef6ab03d7cf4a69f746532f1
║  2d0e965f5a00eb5215ffd54946a9764202911ff7af357b64530109573b27c6af019a44003e47a8b4dc3b06990033f1991dca2405f8407eeb5b98991234b0b9d4
║  0d2572b7e71cf893212aaccb8f6494de270c6a7666d03bce6447d01cceafc258da55c35801100f712439493714daf16ef83ca6e39d26b62cf92794f7cda88e06
║  55d7ab59d0e9c9d6607cfcad3022a506af68a92e1b4d9028b94b2c4b261da3c7a0d1941bc5bc9d56192d601dfd96ac877219c60cac6fb5e498da09e56371e5f7
║  499be467346f03c23f44adcedef2af60ecd127f47dc33f56bacfd817ca135684d3743848dc09087b594003aa8befb9ae095f9aa06e8cce08fbfa5dd7453cf14e
║  aba2a18d6ecf5fd8225a5b78bcd044c25a46a1e6f3da670112ee38c43d826f2a5fdd04f2e69fbbbd73c90e773894355785d199d75bb0e9842b0acf420ebc8049
║  c0719b982a0ebe10403b4838821db73d38069caf289437c1be4338c2dbd92ecd095b7009f0959e7d9269ed699f823ea9c46f5c2e16be51396a830f0cd6db0289
║  3fdf3bbe6d5da813ec8aeddd812f371f023b16475e65cc296ce8e77de35940e9e62774c9404ffd11f1d632508145fdee64b4e804e3d974b4374cea23bfb455ff
║  13864c993f8110714309248621376f5de0dbb9ce8672b2c8e9ea578310f0b48f09e83ea8614849f5969115e34964a7a39a2b64ae72654f1c6b9d634cd78d3eb1
║  af9db73f19393eacc24484fcd5f58041b5f265eb60dc02eb55ad48b941570077ac5b312665956d47cb084be0faca76c7c3ca75913ae69064b215471cc3c95ef3
║  16c57342045e1b7fed4bd9db1b0db30ecb476f86640df5effa13efb334c7d6f937be52cf4f676d4b2a6cc1971d06a431d8b89559ce94ff76701a0a862f1598aa
║  045fd63b9ff86bc269dce10028ce628d8336963821e0c8c82ac45109b49c1c6d96e0f8ed00c3c81c363d54478f132eec3c9f1e769e328245df44ce1b328e3464
║  c00bb7fcc431591ce03107270bebfeea831984d039556cc6424ea2ff5f0cebff421c7329184234ac58a6e123ac8dc893a86b3f070966e134304abc9d98e18b4d
║  3ab80479b76a63a55f3e6c03bf48ca5edb69cc99b7a0aec222e82b40a3e246ca14a1f128a89a8d6df856bfb4190c150fb2e2cfbb35e095ce2a0f13e5be9391c8
║  dc1a15ec731e38f5c26cfdb911a50671e54bb1ddfcc885eff5fbc5ecb3d2cc8f522b2a1c3264660bcde3b8558e99c62cd9359c97d49aa8fa93f95fc561e4762a
║  b6dd313e27cb94c8bffaf71785ec341b9aa2181f838ad8a03f81105617d76461af9ba91db9600112aaf9861bf0f09a2863ddc895b12eb2a0fb76e62d766ef81c
║  ffba698746505ed95e48123b589feca7119b9142e2bdacfe397571c29a99bb35c0fb950a317661f94b4f2c61319c4e71c55b3f8c9d64eadbd9f7d64600eee6dd
║  e6669991c1741dc7ea03752c64575bb3782f595b340f3ffc0839d244a113c97e200a485d3d0be4fe3959ca3b0e132cb91f811ed6a6c3264e872c30ac4a70a9e5
║  fd7203951a33cb61a384a87f18c9e13e78d6c1d4861bb4aad8b809b96a249e162a827ab60d3ac6d85660e63e3f80fbdbb187330a0cc296c0f0136087b5685669
║  745b8893799530f9d86b14946de850a8dd23899909112ab2051bccaae60139255cbf8b944b4f8273d59dfa1c97a81c5b7d6c7c7fe8f965b87b4c562474ec7df5
║  df5f344fa91ba11610b05205600fec56675fab770655487e1ae029c579b6e41552997e27c5fd8e1264248e8e3feb398cb644f821c62307a92113e837adc4382a
║  8fed4e3e3836d47da2e89c67a3db699ae3af81f71232e81aa7bd5ac7b865b340a1f0f6a78d5617ede394f9ca7542139f9a4e41f92ba940a707da416bd264d214
║  ce4dc6d9e02d44de4bb464958366ff34448b4328ac2c53a082c96c227394db39f96ff9bad9b5e1ede6ae159ad3d09b7edade0a0555165f3f33bfb8492b593a31
║  f7fea3aee08201b47dd2edde5a22c98f19bc72f451705bc379344968fc9bc7947a46a0e0e9d195b219442f63ea64fb6201da74c55d441d1c98b7c2cdca2a7cfd
║  b45f3a17b2d3e9217bc44f3e0d06de09ec9a9a2a867928244cc6c11066d5531545cc0e1c2f85da4f0ff15c639983f28a920c79f27650506793a8816467a802f1
║  88b705e7e65e8658e6e8400808ef59cfee895b317835e139a1bb7b201d6de9790cd4515dbf7e7e8b28af5af2dae54e6ddf77809475250dd8129ff8c3b24d643e
║  e8cefae284faf39799d224833e080cfb52e989ac9e08e50c42d338e33fa79b92e5707fca8414d3c10ea0bc73ecb818f996bae6d1ac9ef13e23a7d65dc6a8109c
║  fbbd9442c9ae33fbbb4ad42d7034fa03fe9c5838d3d973d7aded5ab5cf6ee48e267b9e39e693d83152df9809d34ac455a4ac67e9ca3b9bf582c2e3420f8d3fb3
║  fa5af12dd1b96f828dd227e8351da4936c123011f076aa083e4b7def4e84369075e3786e868edc61a55f96d00ef6c2bd329a8e3c53b6d0dbbab4384a6b3f0f66
║  77c6db1c6353c39d729a0a32b58553dbf6bc21fec55de1afac3f11b99b747d8af4c71545c0031e6b253b13b091845aae66ffbd9c46eec1dc8376140abdd9e239
║  1f01ad6f3c8ced27731514e8361aa9971f4a4fb1525aacfb9c1a948299c78a50bb6f7c5ba80486f82aeaa7921e1199af7499d721fd4cfb2cb89cfaf839c1d788
║  938b81363c55e0c3af3af41f1f311433d226f3d7d734b685b2d0ff72a3b7d7919d6c45ba627251feb50cf58ee1cb046b92f85d21d2b62a3e3704cfafe8bc35a4
║  743cefe993f9f0040845f3ceaeda859f68b5f7523151f19e7cdc44e0d767654d79ca194a07277e3e0f0029c24a0bcec5eab6c1ca30805a0c16a412d1f890765e
║  4c29e241f39ccdd271c0df446ea9d716f0ebcc7629bc56f0e910a0b505ebf36be2beb66a83ff450c69f78a95b2d0dee821265dc92337b7c34bb7c415a6743c69
║  8a0b0c49fc9cff5826f0f5aac6b872af6c5e0761caeb9258af490d6d7002ea9b080883987a939fe58de17e100a8f00742162482e5b863cd3b5358118ecac9c82
║  9f5a9770619c8073deaa61c1eb993fd04892fd0cd9e6b15bafe47231ecf0358b13cfe8cbf51f53436b62c2525d5bcdb3b5109e7bf7e19cf66e5013fd60360cde
║  b0a0de900fa0f5eb2b120dbd52e87699be281dd87bc9873dc4cd80c8939f9ae1d146979a0f415437f5b7e41897d58882be5418ac67775ef2a8b0271fbeb7cc80
║  ddd54617e2cb1191f252618c3d53cfd5b3ebaf50f51a211ba7a7ff2dfdf1c25d7fc8e6ecc51ac7924b0bf5dd9776bbdad1b54cf72168d92017806eb0766ea7c9
║  f29158340380b953794d6eb641bd781343ba4f3e26ebd37d7fe72a8be7644666088d0d97af79c7f95b29e40ee0dddc302ac7e921717160493de54c2e664f684c
║  670e1fbbfde0a54561bbae94cc829a2f94db2867f12f51e9b42843016b668f1768802d9a6c9f9bd175e8b5738f4018dd18d3d06e22266e2bf1fb87c63d638cff
║  a6f9425a7e3f90a1a0b2bdc01bbaacc264ad2dc133857695d09f1d030837547c7f49440174672dcc2f0e256be45798dc54c90aa8a901f1136a9b9235753ad9d6
║  497ed7d0e7cb9cac2797a25ab55f600f50fdf344c3d75c4454a22b9479579a8a63687bf96719f74a9e8b2550ffd35734fcc66c18cfc9fe6627bd298d9e765ad0
║  a3906df1679abc0d00cde7a5c04323ff26ab2a4036c54f197cb5169de2ccea46b471801282b9d8dae5f61a2eecc54a46d4a7e179f1d1be50f3a1c762084fb31d
║  30a2b28aa99e1ec6b3536c3a23243ee1a05af6a8f0080de5c0dcf4d2321f9ada1f24bb1aad10177138b73b429fe3ea9704026e032f2a8f9b769dbc582ad01be2
║  6ce449aaf4783ec90aa341c77db0693956a21c42afc70e0a4002cad6cdbf46760500a497551feb2dd6a85807bde72737de9df6aad65e0d96f6f0395851c282f0
║  ba0a89e09f2d28a7f867c088937decf517b454f4ce8eecec3cc2f0322e49345821afb24c7b2a81a8267a1f8dc4528160134f972c15084f476be8e8c14042cfc9
║  591e617d8145cd88ee9f7977f20f205cf55f04df898dd6985a0ea45700e52fdd08e65f057344485b037834294fa2e4f305c1eb8855fa54fcffdb29eb5767782b
║  a41bc63c2700a2a4ef29ae687befd904003c85ab99b7aaaaf413b9c1fe0ccc0e403192e6bfa82820c5882b7183c5dbd351e781dede0d1e8b51690d95fd11a0a3
║  2bd11e6477e4e87ce329023bb20dc709bf49639f24993a2f6f61e3313b6fb115e9e1e6b246a36c464913135bd5711385568be001fa1fca58e8d17c26d4c13efa
║  8b531197f6b860cd668e36a9bd375d435fbe56303414a735d704f3d8510d428386bba9387acab02d6b93a39a3d60b549cdeadb37ae4522e8f36ecbbe824dc9a8
║  0b80227dce8bcef4e4bdd734e8cb056a4c76ee3feecced70eed2ec498e945d235e491f0d6b48f41edcebf336577887f18b32fb709cdd28fb7b4faa20bbe484af
║  0766ce3268a685b3070207e079345f72f390ed8d0158f89610947dce1d0f2f1470139c1da1054dd46a4f8070c94bfea959f90ee3cd7acf6ca5f7cdf4a1a007f8
║  30d2c9c773395f0c5d2b70323bc6491581e54b0887cd6c66f70d3196d305020e8805bf3826a4d22c630cf1be6f841be66d3f1185c69185459fdddd5f871701e7
║  ad1694459c88b4bf94f0c8277105521fc3aad42524fd94eb27daef3d6dd3a93f0cb534f2fa41c100f36df2cdceb0505268f2f060e21ebe1f7531853e54db23d6
║  3238778494cdff04723dea89e1d9ae4f29631060805da6b12ab4d2adbe6bef9efb9b743101102c9babeb51aa4a127fb6f510a6545b45678cafa2e914fe50e028
║  8844356bd3154636058c8021c9b455793b8e156ed653a0807c8d54cb014ec8f55286ed54af00806ec862bc722b50e924b34cb71651c0115071a7aaa94ffbc5d8
║  fb845ca5e6826630e28b84ad48879044fd6f0577514e4c4ce1ab4693b536377dbb284fbdffa14d4abad48baed30a8fac13de9b5d27b50df8326e3905962d0658
║  a6b1bc6175a454bd80d8eddf663ce207fb53b0338e9ecc30670b15592387a85fafb599853402ac3840e8d94ddcb7d5656b81abac5ec06db697cd78398f136e46
║  121c8ca4dfe1fbff0712182860a9b7d0d3e5e9ff1134636c789ea3adb9ef1f294a7092a6a9b9c0cde6fb6f838ec7fc1e2242d21e265aa3e60d3a8cd9fd000000
║  000000000000000000000008141e2a2f33383d
╚═══ 1 ═══╝
*)
