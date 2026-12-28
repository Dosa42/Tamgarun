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
