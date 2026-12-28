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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ae1a63decb3b796206886dc0bf2c5f5428ce8e5c6919d049290e009575118d119c41482ed15fedc3ff2f1429775181362e169fecd7bfe601aff3941c66316403
║
║  97e2f62b243724bdeebced91b93a05acd02aa6ca6dcdc00d37b7b067bd0cb1ee386977bac9b9e18d4e1e126020a65e7fcddc581ef897528a4750a487af0ea120
║  95d6fadf9fb4be63d150fa484ea3f4ab3d33abcac45fc6f175b5811a995883dbb45c006f7875ab9086cb771b5b75b5c89fcd86951fd77db643964b1a7ead0a91
║  359790cdb9c16117ec8efaf361b542e4bee2f7d2e6e0594f1d0d1a08e3c029ba8a4e5ba534c2e364b3729d5ff1c83488066383415d5029b8d539db851b82960d
║  ed40ed7f8c32abbd954efbc980dea19967b28da06ea8e8b51bbb56f3072381e59b4cc0c29bae2ccfd340a49ca3f94374a3ed08fcde3c0cc4998a616c658abf75
║  2c864d07fecff460162506b63132badb5f2daa583686776fa87cb30cc4aa5974b75ced0a24eea39fb20bf82999da5bc9e0b8563b080febc6f4d5d5e411db172c
║  db81d3c23ae0e4848bf9500ebe365eb7268a39a101f0b241230d3234cb3fed2925d59c1af2c91c01d8e4b614650f7581650ab5c5593427fcfa283330d63511df
║  de6eb3e81e91c65db3c9e80eef97c2da9cdf2a4060740c06adac3ed9fe5e998c9799d49d385fb13aa4062a6013b39a8b1afb3e28157cb91997c6d7e44c45a835
║  6ac5eec90f01a7dbda4a0e4b7d6220c2a8f94ee23ce69495c19c9717926a66b6f68be3acec03e08b872cc2279d053134b2dcdd4b99d524c0f5f377b7dbe0d6bf
║  72f1b7eb50169d4950d0dece5da35c4ac630ea0a7eee9ccbd16626fb39a6aba80673dbe55fbef6a9360d309c14ecc0d1eef2698da03740a52cd15be39a2db87b
║  d48df27ecde554c19529637e5eaf48878825eb190cc3799ca41b46e9e1567968523b2cfa51cc7f158d8a8aa0ae0a4cd92547b0be1d1301509813ac085d4c291f
║  25b8e0a1069cd5a95b10b8abf935ce4c4b257cd6efc189f6537e8c47a2f8aa6198a8d63590fcf026b7fa943ae36f3bdc0deb8289683cf9fff7367f6ee44a7b63
║  9015e2e7093064323411efc362e06cbffa99b37fd7a0500bc965860a0bc7d64bf2a64ebab915cae457601581f2589744d523b122c07b5a000ed54dd1a8d554f2
║  daaf5f4759d851d734d2be35d2e5bc91c31e8eaded5e3f2fa1dd2a53fd6573bd972772f49851dcb09b8af7453d113fa046d3f1711169c95ba3775ef17afe460d
║  0d6ab32741bf11d94bcdb752335a833446c8be741ce5df5eed6fe4a34c06a1abce0f96d3a3ade384bd8c4b3787495982a095fda5ada7116d2c495e974aeacf4f
║  912eaa1ec5c6bfa120c9698d7cda8c236e0f3f18b342a01fc7c8ab8d0fc893b01d03b7ca8131fe67b8788a1721ea938e5fdd7aa6feba9c404253a83206440c96
║  95012a1391d4bc315eb7cfd47940e940c9530d2dafe859560ec643caf5ea5b98e4e11c2ffe98029daf4266e9e9e5590e9c8c7628443677bf12d57ccf6b3b7bc6
║  875a3590c7e6048b28f7761c337d81aeecd09149e67c9828da391bc87a433ff71279a92af4cc0878953c2df5af96c0ff97c3058ff694bc3580871ddbd90c04cb
║  bc52c6919575fb051800b0b85c53012f0a2866077aa8aeb22873b37f717182c32489691790f308943aad0bc73954755ec9aadc1b4ccdfcfc770d0655d8227a10
║  889358a9c1e03ef3aad407cb1e4fcf813057efa8e5169d52cc8083919e308fbbbadd89716c0ecf7c0cb05671eab302bc91f0cfe43c1eb792148e8663e35b0984
║  beffa9951a78a877727f995a84835f90e0949a061eb4a61a80172cda6358c5adabab1b654ad1b6db9a6a6475caa79cb2e42b27b58c6deaf90f6a4c5ddba91d5e
║  e87c5398dd8b5b44028ad561664c4a505521aa3b96e7d0356dab17c73bd69dd3485b80df0569bdb65b182bb42d968eca145567787138243f3e8670a4c565e061
║  bbb8498d9522e8fd6e4d486ceb0cddb07e32f3d6e017abe10bbdd6872f8449b2385be9569094c7f85cabb81f2c36c8976f7bcdca88595e95f054f9675190f2c9
║  5cf34572ba92850cba6862384a6f8d7dcca732128a3e01f9674d63eaf67a9450166ba4e48e9a9eade370450ec5d1da5a55b19d0d5bcfcea13314a08c5f01d460
║  a59d583b3796ac3b1f6729e5075a6cc3ae91aceedbf1ed8832ee0f43da40b867584db87347234984f688130e77bf5cdf8a0e3b11871f1406527f26413db3cae3
║  4cd584081c9fcb93927303d9863f8f6c2f0a03dd05734ff307515a32ae897a0d7f7fa01ad5ffb2e7fcf93e1e7698ef4b9fae7ab2f134fa276cdd0393f11069ca
║  ae64e4d0a2ca72dc2b2babc6d68e0d93795497b99fabbe38e33665f17cff7347a6fae500ff76faadc6973d45b7402b289bc6e05bab54b90240454795c84bc9f3
║  08a9343d03efee03c65edbb1ee5b63b1989270479806c81fd7c805a25aedd89dc420742c9269f5b1b0f3b32bc77edce953bceb519409529f285734f82535d54d
║  174ab69167e9d1be775e5386a2a437b7c07e105cf8b53b92cea1b06a8f17f31a59d4dec81567465a123931f49ed975b3f7c27c6ef172ad3ecadf588db3d1109d
║  8ac6d8deea96f14843f1db2cff0e0f6fd8767afaa95d190ad9a62bc65d6062af89af2f754656957b19149e5193c404f4b9936869ed9ab6d760847e8494fcb658
║  a69c93d45fbfda8b6cd7ed4cacd6986c6324e4cdf2d0f2dd9da54601b130886402fdc288efafb484e973d5fa6e90b9d69288b4994cbc0539747fb797fd1beacc
║  f9b816a271388efd704e002eaecd679b15f171c3523ca20143195e1281e6b2b7f91b864f6f49b8d9b30d9a2772431d016cdd8deaa31dcbf283f79de60b86dfdf
║  9f995b20a14f662b7ed50495ac9e32824ddb88e5133b0a7919c29e8da27bb0a3b125817013dc71aa6bc602500ce811559d67a28be97a937dac6f78773f9a62a9
║  db3974e64af1ca44a0bc4cb84722e80807c5b153fc54fbe01620a2ee99c02578e72dbf06ab5029486080b6b84e21f68defba749040f539f39595127b7009b23a
║  e3bd19b357892ca499d397146c60c5f0bf05124f4ee62a52322b103d552e5237d95cb11f527d28643bbda7fe9e5f0c8aee824b35b48315d04a3477620029d3e3
║  e5bd57aaae6c8496a41890d3e4d6cb1b67c408be299d72b3055a80257070b44654b29b8d0febb36fcd8b58757cb40f9461efccc66fca1c2214b255219e6c03df
║  d19084963eb9ddf5a16d85bad95fb380ed405498b8477a2d8d885935cbc92f64870982734c6a3de9f02660a64656df6e60b2347b37016377fdc025870ebd0109
║  45a11b6d1981a9dc1faf622e1c1ee22b942e01392108fceb95a0866e94f634bbcd6085925505f025e80370ad47188de5e03b5e095ccd6a7439cdb32ef1e417c2
║  f73906524f5432fc45fcdb26ef0465e83b5a04cde35767d9126385d1cfef651b573f726aac05a06b862e167f2bac93cbc54bc6a42fb3429abe5110c0bfbf56f0
║  93d2b04e1edba208d85e44961238ca55853c296da9e5168c602f092bf79c47c2b55b2aa686fcfe879db5add6e131847301515c11a65b87f82db9f60a85555f1a
║  315ec72d0fdce76423d36eecaf52f002df2234ef7aa273b658328787563ec38d61ab16a8fecba7e371cd8493a9cfe6ef62c5820dc6b4ef880a999b31612e4501
║  26b3049b770b70388c32fda5cad8d84de579d862ab92bf65444ea21ea96868f22c8ff686e4a36765175f53258156ec478241d55d395e80e4c2b63eec66023647
║  ace31860c5593d46fa11f151b015ac77f79c42ff525efca94294befedf6945dc8a20f6d75d7133f15310d5863867fc91d8a13571698c2123f9666f6d6cceb9ae
║  d13c09c13e5abfad58e2476fab9511d7d567b187d4eae3fa5cf4e6a44c4b14dc8e17968743b4e4d5f123d4edc2578ba6a4391fdaf71fa2bc41e1ba78a0807130
║  5a02f65fe9d4fa0bc7cefad0d5c83dbb4a20617b489fd807783cb8d76aeb7d6648251ba11cb787f4fbeaf4cbd4cb84cb659f3e8463ed884b73a44ad477186557
║  06257b011a59b14c5b27eab480a096dfd20000875386b673539d1af3482abb4a7557220dddb0db2f308bc33da3c9873b2e542d6db94f0967635e1a8ce97417e6
║  c589c10604f371a01ffc4599d44e3fee50931b2400965ba32b4d59698cf409dfdde129a80a993eafe2dafc79da8083c50874cf9ca20c9d8cb8d53af41267a8b6
║  002a02b32768a41c8d63b282666a52cd9eb9960434ee596f3ebf58aff3be36e115ba836cb70552583a7fff0e74650c8da608866bfa3de94aa33c07bb12b9149f
║  73098c108f30a1e9b49762e6b0ca6e5f0435581f21fec2464650fb320baf7e435596806b14855dc896d72290f38f68df0e90883bc29a6294e9766714e90f57f4
║  67238a8ec40a0b3e990312e4bfec5c7caa694d66ce20b127647113ac5e0cc207460a726e05e774101701412a6b50c00c7192424f672888f523da6a838f9b6f7a
║  6d8b1ddd763778127cdbfea8f4ee52b02f503a1fdd3ba939a81238309db83990901d4922dadc4d9406645b0b7c2d64cacd957240af947d7ea3bd107eaff26119
║  db871a057a9b547dc4fbfeb5f5ca6bef8206fc7a30e504d9067e5f70133867c90e9411e0b892160eedb6019cc8812064a332dd7f8a30999c4933208288f11138
║  372ca61e4400f32530adbef096d72ea2e851f2f29f3c6c83c1f4e022cf36350ceb7bebc208fc0c19a7e39481b56cc2cb63a45ec150931c425131c8f68184cfa4
║  7a6ef1b4e65da512c71b7277e1b95fafbb55d1eb1c5d6e07e8c6b5a956e34fa05b806da8bfa16f1b58527cd269d20b1aa34882213ad0438d7198ff934447b913
║  4ce4118cbffbb408b5d55bd7a04a78f2291965151a1a993d88569c6d8931f953a5a26dc06337c5047b0bbb366df89694dce751b4dae6d7c6e75b80cf09b16fc9
║  197a172a274903f37fafed5013bd7297172fc69659752b1c2b63dbf65661c62d6b44feb56d4600e98723b97c80f3e4c6574fd95a652f9bbd67918cf1da96fc16
║  74a7fc2b0bdf03b5ef360c477f1d7bfd1bc1e8fc82a6b8cb6fbb3aedfde1ddd871bf3155de7749fbc8bd9501ae57f04746f36f6c4438ac4ac5ad3551a0a87c64
║  095537797f6a406fa22c260f4ff65f365fc71208966b497c1b4eb0038255df1f0f119371655d94a5c8b34d61c845e15a37605310cb5f3a03b1a98bbf74bd44f4
║  5ae126522922d4492c17a2a49c97a5bc05a72599aaf58d892741b36d45f37a654fdfb80a0510a7fa6969834969b51a74112e23295d3c5afb9766d4ddf7ab9729
║  91bb474da5e3a2e1a570f9dc6c9f8a7792f8a56236a31df3d371993a9eae89cd2f9a923221a18a4bd8590464cbcca8f7c81e7e9e095c92a51041de0b56806ff2
║  16b2918c2afb487fd048b8d54b144cbde831306a3ab5a50ed56b5ee45ccddd0df122b8a97cdb7717793cf98ff93d223ce7d88754f8e36ab8d018dee686e7cfdf
║  cd8c9424e07db5155a81274c4f69a76512ccbde1db95a07cf8e85a2d27f627a27f135af11c36f3b80dc61260d6a0b060725798dc48dbb6fcaa2e7188c2075186
║  fd307eb71dd56542a97c3d6b7a309021c1d9c1003164d4496a210313e09d77870c3535de723637b2eda5869f156542936c422844bad95621c8a13c85229b88b8
║  a2fe38833222fba3c09ab8d5762931ab5822ee54366f40f5d803c9a26558669aaa8c0069e56e4bb9d66d78cd49b5027752864dac609192c18c095f1a8d5dc9d9
║  0a20c4b0ba7c44ea86285db045cf68290da5a4c5b938c40b10e7256534082cbb924793e5cb6425ee2d61fe15870a4b5a167c082e733851623de23a6a72043d20
║  7a01401480c96472c18aaad5faf913098b7f979ad4a9d36bf8d67a4d867d2ae07bc094d21d48954cf1f6dfe3f31c32c64c924c2c600c6fba5ea9b77bbd97e45f
║  a5748c2f59f62910fa9424039eb148d248b5f3065a68be2b0ad1dce0911bd8cf9b2a0dc0bc76bc6013ae6bc1f2b4c4e529853215eaec86b66953bfeccfb8bf0b
║  4eb6350c3e91816fdf422d6f3c7f049c668e1336861bdfeb565864fa379930cda7dce4b9e60aacc183236863553a715b675de19c17ec45a411e75472ae235e67
║  df7e2cefa7134fdead9d0c032d4d7c11bf35192dce7d480089eaf80119340932904cea1c96fb7bcc8f88781e0df6470da8f19355480123fc139d930a0b5bec3a
║  7f16e741b326fea68553f61fe3744796434ad4735d32b21a463062de1f97a2264127d9611ec7b6e8640011ced090607ecc16ff3a7177fc09092dc12dfbe1d88c
║  df43228e403319a67331eaba26d2ce8b8608fec8555197c290013b71482564d8cb000571188a6feeaab5e06d64a0d9edd8daf84144f61191022252ffe0fb1429
║  accb5ef7e719e16839dcba71bde0f3eb6f184edd1a46e2bfcb6270b30e3ba19ccf36b21ba52f7b4182b7508fa90168003aa5f166ce457d808f033435423fc038
║  24325aa7cde6f0f80923959fbaf0061c24262c60668ca6c1c2ceddf8151748a9e5ef4f576a6d73b9fb4c75e8063968788d05172d5f84b1f2fb00000000000000
║  0000000000000000000000080e1c22292c3139
╚═══ 1 ═══╝
*)
