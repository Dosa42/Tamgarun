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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  402e890328d94bf67aa153cb644ee08b44cc8bfafbc57dccfdf3e16bbf9a35f1cad565b49f8493d75e7bb426d9eaef1b2608b4b139d988052603111347b1fb02
║
║  ac23c787324e1dc9de059b86bd57878bac74f9b8fd1e8d54d7a3c6c0c44a465e35471ed29d13111d06435ab2dc65df8fcd31c210247b764570bb40757a504464
║  03fcd70d4b1b1b7bae39ca90fd251d94e4949f3b0529530708a6f04b308cc5f745411e606590ea4aff8c0d66545a14a0580774012eded41cc3710595230fdc2d
║  af236083d5f0f7e44e8079923ba88285cd8022f6fd95c9c58ebb654eadef579329197e29052436307f824e514fb4216e0875e06cdeff3b434d99a8c25477a01a
║  229ed77fc1775d51bfbc0ee723521c62c434c9ac949544fee9ca5b7be3b7b6871ce3bd060acc4af308990bf1922d91c713a0b03ba106a8dfa5e51013fbe4da55
║  1f59e7d7cfcd0ec8517710c97a4a0a3823f38600992bc244545a42545166a96d0bca569016e55f27059b44f8aaac1f6292c824b8c3727a519d5601e9fc543bf7
║  ea0505d857d6d8e4366f4a14066702da52691232ae1c8c4db40fe2639fe5669bdb443cab43b14247f2e39306d0a3635f00ba67c0ddcaf3b8b24a36b25b1cf454
║  be9b485de4351eca6339a6eadfa5a328799a70f69955ee5b31d5125fc75c131158e518843ee486c8bd8bde8fd77165bb95ca945b2bafeb955ea58a3fbc5fa7d4
║  84ef8fec2fe50d5bc2b733d8e36cdcd44c6824ac78fd578dd63bf73c87d3047073d189faa945d3b5d17fadb163a3cb00fbba84e28fcfa0185d9c3c844fe9175b
║  9d6a432aa9657001374d7cf9ff6d41a517e28b742880b70946a094f216e607e49c446ee50b8444fc598233744693b5f6ad6cdc70404b1f2d9bb29dec25073dd2
║  a0e11cfcdc97145a009bb51ba531f4d87821199728ff6332048791d32f8f6d10bad3d5875f6eecbc9cfe945ef137942a4100b26b6e84979f108b484913d87dc5
║  38c86045b4c6c9cadfc651214d65d300813c81ef0f116c9533927b935cb83fdf72a7766e60a6968104050c8221f950078d6413d454ebc5af9ac6e66c3d628458
║  be9f5cb961c4cdaa96e2653643fa3e73103ff6bee42b4c55d9b967784ead9522447ad81a5f49466f8829f938715ddb716f5c7983f59b750213ac2769af3907b8
║  b11957c3007b5209ffe39b29e364b914c87c38bc7d0bcaf8bbe07c95ab8e328523e53ee419b8fbd87be6795ba10ac65425c9ea9d311e1220d701caecbdfd58ae
║  05514a1b10fecae5e87be82adedaa9973dbb9d64a0c60d0f4b1d207b6e9e50ea5f9e7b90303e6a1fa06da6137c1b041c404539c0311e865e80f96cfa2f48e4a6
║  f417aa880dafb048be5defa21fe789a2685edd30cca7f464d7ce1f985b026586090047e4ff42c395149f471d0da1824ad016707c35ef9ca7f583c887ac14c24d
║  a0d17db6eb07d3adb267fbf5ee655ff87a78db8ce3466d3b83d8b6bee30f645788dfe70c790d885d8f75ebfcf7ed62935c998b3d34487dd579cc52c071d15c6f
║  0d7e5eea7fe8253184328dc2b7394defa79317e52b69f875d582ff313a9ae0d37701b7de08f91018004c0eda2772bd5479123195046b13e2547d10e290abc60a
║  c2bd10180272d61d2d97bd6d7a064ccbaff9bd66c6d18b871bccc1042f9cdcc4851d03631ca51fc826d2460eafd62230d3b7d62c6a7442ca640cf7c0ba9e43c0
║  b76a6c4e19b2506e0a05d7062912018046449bebcd1e0a5d0a92af1b5e8cad4c3126772c94469281ae889dab6cec8c5cf55f54167f348e4944d3ef8963b1ec75
║  6e88c02c931082827d2f69b14bd33513ddc251ac24b24323112c7023f169b5fc50a2eb4d19202f8efaa70cb52f70f1ccbc734bed108d509ca1227f935c7495ce
║  7694e345a389817d199fb7830f975c2de4ca1478e4abc5a01c67bbe85a39b862da84c3dd5a612d88530676bb2ef9ed4b93cdac05e7130f3548523f2206eb3329
║  4e8e7dffefa17c902614aa658bdd5d110842540b8f8ad2c418782599ed671381f7063e5de586ab38248bb599499cc45b4f0aa073fdc78bfbdf9ca26f1bb64fb9
║  53b291ed441eeb3839f566603b10ba98c6fbe7936902aef7731bf8aa4f217ad6a6f725f78fb7f4ce3021c6a058df349d9dbae1a8b04d6a9400154e288ea242d7
║  ee4609d91cd89736ff309d05d0462cb7621fd54acdfb07eec504179691753a2cf456ca47a6452370548dc481a0a84528a7f7543e4d6cd59ed364f5ea9d4e266c
║  e13203794632b141f7d5d63053e64fe5cc7b1765b0e3dc5ff6f9bfaf6c0a7c8721fe51cfd16d8786aa0f7e853fa4bab688f0d52e0a1364a026d06458b7b8981d
║  029dedae0d3f8db36513e871a3d0d5cbb9f56a13bc783bd62bcb43762005ce858ee8b0fd70ccbb810a924040e4d7e1ada322e842e9ca2f1051419e72da1fc541
║  65dfe1bbdebce11f6b83a7b9a44240679ee0c001488b6b07b8cda432034ef0a2e5871f9ded819d7b3ffe7e3321318ecdda860df76fb7d53d7342d686ba6449b7
║  eeb71af4c5dc26ad9a6c9fad406bf9038334d1fb4b6ea825056430428d1b6da7a84307a185ea2ede6f863693b725512f92fc2d242d3175a19773b8eddfdc91e4
║  49e56f38e3dad761e1c193a016e35fcedcae715d0ab31b8f9ac4546c2df606bb4b7609d6193bc4289a07fc9d436ba4bfd9df7e739c92c6da0b1362ed1404f85a
║  149ed8bd60f3cc6b33718ac2ec930ff707fe4195bc28cd719b3e9407996fe47da0ee283bc43bc5fdb4fcd0ed5c3073db9ed324b0eea942d3628892b68fb17451
║  bd8c0dc5b49273bab9b7b94d0cfd10e35045cb5941b24eb8a7cdcbc603cf07d9b8f51644f36b7ccfd46d3b4b619b9645e48b4788e6ecce419f107467807c98fa
║  f4f80f70cbf610f131e3be4907bb5f4fd4b9f1c08e0b7bdf9d04c444340f01da9897b5a235258a4ebfa33b07e05ddc5ebee906af365e5cc0cd384ff43aa92978
║  8c5dd39a9fc0406bffb581597252c092298ff8904ec4a9676579203877ac54a8ae81263eb7e90b7f8bb4185bd264f59fadc3b41aa5531f6fc4b74a722cd156ae
║  bd51f3f9fdb96c730b0da277681807cf9ee30f1815e29c7235e7d0057fe6d07d946661ff7bd18967e8ab714412b2f3307f8cf092c745b85dc1e26e1fad18fb27
║  7b2b7a39349e2ae77c99035f4012feae424ed4bc296d58430677da8c0dc4e8ea260b604a651e9e916df830f2b8403f6d9bb5ea014f5a84f17a5893c6a0ed5a2b
║  64e8ee43f1218901d16dcc2338fc574fe2ef4dd146268ac4226203e8d64b5b3c30ad887d77d2be75dd4c86a120ab0c2aa05980e5a5ad7a6550d64da8ea01cf97
║  1405cc42e191946abdcad9b3ff7a7eb341154d68628f629de2a2252e8b4a2123e712374144bcd92652f8c67829767b4e9fbbde74175e47c77322ea9ea08d5054
║  2f914286eb30d0c9e3b8e612260222777f88f3ea8600928fea61a508dfd6576cc0d7d239326a17755aff2ad69d1dbb68c5644e7b9b98fc3be080c540f2d737c2
║  d0ceffd353f0e2778450a4ada241ebb44bcd5be15ab47f5217fe84520881ce6fe5d3b05ed2bcc08a188a61f52c48d6dff524145e83068b542f315bd510ec895e
║  c09255f0e3ff377265c3fb6fe825005c59d00c3660e103245fb0f6dd24ce60e210c65aa75569d64e762a0eb715f682710aaa0e1ab7871812531e0bc6639eff8b
║  2eabdaf4cd4c9374b394dea2acbb5e5864a80a4de867f81fe11bec030cfe12bf8c8d623fe990c14c42755c74aa8029a904765ff0ffe4722b823663b484f230ad
║  56f1d1f0fceca9890ab308d7d48a11632f2843eb32b18ca10839ca4556d17128e38b03fa19cae72a95c0b810d38e3c396fc7a323126f67af35ef79738ef2f683
║  bafdcad36bf89270b40b55cc05e7f3853330aa24e24105b3bae5661b16312f7568cf70d718e0e75b071e773de890da85710254b56817369d20032df836918189
║  f367aaca9ada426213f0830ade557153f10bf7b1a3b4c134305bf5776feb17fcb15741df927f7b64927d6768a433b0e8beda612156bbee3cf25aca7109203356
║  3419e5a94ead46b8513b52a0b065ef8b39f8441281a957a18b2961fad9935dc570b98ae3312bd006e5a6e9c8eb3b2bc864a390d21376abbabdc18de1511c7a68
║  7801903b7d0bea1b3a6b3d6319081963a63129fd650cc908f46b556dd882d6dc0e42e8832b88478240c3444f28e31d8a9dbce6e2fe9c236c278b6b33ee94879f
║  2f35385444be745f13fa130fc8be9b13ca6de238bcc456a704945f60776ac39181cddf81e63b34609956f93d10c24e1eeac3c09813e60b125a17ac994c824bbc
║  f17836f98888c69cb6d80e659ebabc3e290dacc3a5dbdbf7ad1c81bff55732c124521004e2236089984a29c6ece840e2784cd27d31f57c99de68b863c0d068c1
║  df137205089e31e28d8bf004e5884ca9eb65d50bb754030e148a2092e0c331e1232e3d3d93c09c1d44d56a679895ae3f9a9ab8741bc8e582a50c95337363d18d
║  d45a3155d5db0d679efbbc355b119f299ca37cac03c47c1e73712f7543bb3441e5393e4ee340c4613d7460800c78025726de654287aef79e593e8c4e83bc98ee
║  3a5fde4e2c355b5ed44642842e69cf2073e688fb553b16bc18ebf45042dd17e36ec6ce160290070abf6bedec65dc744bfb66ff657dea85b3b54f2a0786195b5c
║  dc798567db898469345c3b4028d62a6f3d41c4cea47d52bfb67ad7c3c7157f72b4fbbf7121210dfe7809871ef911ff0fe81232839f686cf708864ae4f57ace9b
║  da0848e9608e0871d61478a50fe0e4f2857af193dafbea4b41360a31234f1276aa081de64b539cf87312b1576f068742a576417913b2c15f6b84391ec5c0868d
║  d0ed5e510ffe018089a337d9c70384bbd3737b531113197aa3c9d3fc585379705d768872ac67428bbcbf9e87071899f9898dfaa8e06425642ad0bd54865ba49c
║  6af9ef54a88662919848f5ba47e352457ee5d121ff0e7017ebae5008c1b49a8818433c8fab857af2a5992e7789608a99bdff5e63ee45848ddd61185352883c90
║  e091b3bdd768be3ce47bf2ff51d93ccd98ae7ba56ebbd5a607b35d94bfc3f5d578ac47a7c07f44759110ec2a773c7785be5d4f5adeb7a946ace054d0f4e4209b
║  d21476acfb075f5b773811aec63785b241559f20dbeab4424e61444bcf39453de7d62bfae653f109d171807befe90e220e265c11e2a91a2574da1635bcbae45e
║  2f59e1fb5a3f2a17ccb2685321cba3be338bdb3fdc6a1d96c523050a2e64216058ffeb0d25d4e9a0913116ff3ca6619dc145f3e08178ea28de3a01aceef5832b
║  3eb9387f8d1babbf9447279faf9940f3773867ba2c572b3c6179d210807ec0a175fd9c6087569e20119bc094780f9655aa61885ba10acc2886175afdf0948dc5
║  d4e23e91141415bf0a5a8cd8d35959a5c38d1945546918fc6278e46a93042eb750cb7f30c59afa2d1b0d7d8df56b0bb398a64e563a9b286da7cd910b172d0fd8
║  07384fdbf645cf7a439cb1485cbbe4fdebeac9296c2f401e3f2a636b525e3465eafe80df2502d00607db03aa133f29e6cf5956fcc3ad189a85df3ecfb7c70b05
║  0e9a6196b659a53c073fd60e51f8821f0f115010d67c705f66851d5e322bd4d02285402d6550fd4f8ba9f93a5eab34b3fe494158e6536f8b00de63bf82d6868e
║  1c046f0a3f8215ef1c54265778228059c3e689c07f0e914874ee81bef276da2f8cd709059eb601bc2980a55fcfda3a03a2cc4a45f723c8e677980d5cc6abd50f
║  43afa9f8caf13a192ad95856feab25708be5b4e5b444968e410ec30c55b451e9fd778be4e1788f2afe72edc924823d75c758f4a0fda121feabea756253168209
║  75c659f2b16c63bbaf49e422a06ba58a867d6eea2b41c1fbc7b4e44d1317f5c1c014f0d1883ab825268e8e018b5cf3df3a8e2d788ee817045bfa639ce65d0ca1
║  436985d958bd18ea822dd0b3d23e94cec8e036ae2ce22863ae8e534bf09412f0b68ca1d41d2800a06026274cfe5fa5c8577821d61cfbfb43be6a66eb86027efa
║  dd4d8851db2219cff20b8cd06c181b31a4c05bb3be63758a26cfa906b41c27f291e935dcfbc0f2bd817bf4fc74830e1ec96f5f7fef6b0adb97114a2a32405b17
║  a9a08b579c0490b1d41bceb76181bf483c76bbd6d605ab2efbcf842fff94522dce2b3bdf4b7f0dec2ca9204b3512c7950e90d611c91dc9fce7e801bdfadd1a11
║  025d6008ee68b1a8755005d39116cc98fc11793fde2c960f86a6a6650a09b5af392ec2e3331d44437049d768c06e64d413c4c71f3a3fdaa2fbbde2cbaa43f21c
║  0c879d4f997093682699c628d3b509c38637cf707053d33c9c0dce8fe0f28751446bd775881e3b292b9c41332aa1baf574ad58c77151879ee6f33110dc39c34a
║  c7c85e575b7a428b72ddfb4adb9c130550bd7b51df1333f6c3026fff5ddf14dc686803ea8fd1be6bc65d590e6199af0e7f397101a6687fb598c9161fc4d9624e
║  1c23709fa0d4deec182b3f4c72809bc7d6ec1c55adc5e9f228495b728b964d5965df29518284a7b0d1031f686e7b7ec8d7fe237e9ea1b8bbda00000000000000
║  00000000000000000000000812181e22293239
╚═══ 1 ═══╝
*)
