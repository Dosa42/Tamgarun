(*
UAGL ─ MldsaInvNtt_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* invntt_tomont of ML-DSA-87 and ML-DSA-65: the Gentleman-Sande levels of
   NttTreeT (ireduce_level), then a Montgomery product with 41978 = 2^64 / 256 mod q.

   itw_ok           -DILITHIUM_ZETAS[2^(8-l) - 1 - j] is the twiddle of block j of level l
   invntt_code_h    coefficients at a: V becomes map fin_coef (icode V 8)
   uagl_invntt_h    lifts_wpoly r = invntt (liftm_wpoly V), |r[i]| <= 4211197
                    (liftm reads V in Montgomery form: 2^32 V)
   Condition: |V[i]| <= 8388607 = 2^23 - 1. *)
require import AllCore IntDiv List StdOrder StdBigop BitEncoding.
(*---*) import IntOrder BS2Int Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
require import NttTree.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof.
require import Listred.

(* ------------------------------------------------------------------------- *)
(* The table index and the sign used by the inverse transform                 *)

section.
hint simplify bs2int_nil, bs2int_cons.

lemma brpair k j : 0 <= k < 8 => 0 <= j < 2^(7-k) =>
  bitrev (2^(8-k) - 1 - j) = 256 - bitrev (j + 2^(7-k)).
proof.
move=> hk hj.
have: j \in range 0 (2^(7-k)) by rewrite mem_range.
have: k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 by smt().
move=> [|[|[|[|[|[|[|]]]]]]] ->> /=; clear hk hj;
  move: j; rewrite -allP /range -iotaredE /=;
  by with hint +listred (rewrite /bitrev; cbv delta).
qed.
end section.

lemma tw32_mod x : tw32 (x %% 8380417) = tw32 x.
proof. by rewrite /tw32 /cq modzMml. qed.

lemma tw32N x : tw32 (- x) = - tw32 x.
proof.
rewrite /tw32 /cq mulNr; pose y := x * 4294967296.
by have := modz_cmp y 8380417 _ => //; smt().
qed.

lemma itw_ok k j : 0 <= k < 8 => 0 <= j < 2^(7-k) =>
  - W32.to_sint g_DILITHIUM_ZETAS.[2^(8-k) - 1 - j] = tw32 (izv k j).
proof.
move=> hk hj.
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts k _; 1: smt().
rewrite zetas_ok 1:/# /zpow brpair // /izv /= mulN1r tw32N; congr.
rewrite E_even 1:/# /zpw /= tw32_mod; congr.
have hb := bitrev_rg (j + 2^(7-k)); rewrite /= in hb.
have hb0: 0 < bitrev (j + 2^(7-k)).
+ have := brpair k j hk hj; have := bitrev_rg (2^(8-k) - 1 - j); smt().
by rewrite (pmod_small (256 - _)) 1:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* The levels 0 .. n - 1, without reduction of the sums                       *)

op vB : int = 8388607.

op icode (V : wpoly) (n : int) : wpoly =
  foldl (fun (v : wpoly) (k : int) => ireduce_level v k) V (range 0 n).

lemma icode0 V : icode V 0 = V.
proof. by rewrite /icode range_geq. qed.

lemma icodeS V n : 0 <= n => icode V (n + 1) = ireduce_level (icode V n) n.
proof. by move=> hn; rewrite /icode rangeSr // foldl_rcons. qed.

lemma icode_step (V : wpoly) (n : int) :
  0 <= n < 8 => cbnd (icode V n) (2^n * vB) =>
  novf (icode V n) n /\ cbnd (icode V (n + 1)) (2^(n+1) * vB).
proof.
move=> hn hv; have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts n _; 1: smt().
have hlt: 2^n * vB + 2^n * vB < 2147483648 by rewrite /vB; smt().
split.
+ by apply (novf_bnd (icode V n) n (fun _ => 2^n * vB)) => // *; rewrite /= hlt.
rewrite icodeS 1:/# => i hi.
have := ireduce_level_bnd (icode V n) n (fun _ => 2^n * vB) _ _ _ i hi => //.
rewrite /ibnd /=; have ->: 2^(n+1) * vB = 2^n * vB + 2^n * vB by rewrite f1; ring.
by rewrite /vB; smt().
qed.

lemma icode_bnd (V : wpoly) (n : int) :
  0 <= n <= 8 => cbnd V vB => cbnd (icode V n) (2^n * vB).
proof.
move=> [h0 h8] hv; move: h8.
elim: n h0 => [|n hn ih] h8; first by rewrite icode0 /=.
by have [_ h] := icode_step V n _ (ih _); smt().
qed.

lemma icode_cgr (P V : wpoly) (n : int) :
  0 <= n <= 8 => icgr P V 0 => cbnd V vB => icgr P (icode V n) n.
proof.
move=> [h0 h8] hcg hv; move: h8.
elim: n h0 => [|n hn ih] h8; first by rewrite icode0.
have [hov _] := icode_step V n _ _; [smt() | by apply icode_bnd => // /# | ].
by rewrite icodeS 1:/#; apply icgr_step => //; [smt() | apply ih; smt()].
qed.

lemma lvB l : 0 <= l <= 7 => 2^l * vB <= 1073741696.
proof. by move=> hl; have [_ [_ [_ [f4 _]]]] := lvl_facts l hl; rewrite /vB /#. qed.

(* ------------------------------------------------------------------------- *)
(* One butterfly                                                              *)

lemma ibfly_step (V C : wpoly) (L jb t : int) :
  0 <= L <= 7 => 0 <= jb < 2^(7-L) => 0 <= t < 2^L => cbnd V vB =>
  (forall i, 0 <= i < 256 =>
     C.[i] = if i < jb * 2^(L+1) + t \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + t + 2^L)
             then (icode V (L+1)).[i] else (icode V L).[i]) =>
  let W = icode V L in
  let lo = jb * 2^(L+1) + t in
  let hi = jb * 2^(L+1) + 2^L + t in
     0 <= lo < 256 /\ 0 <= hi < 256 /\ hi = lo + 2^L
  /\ C.[lo] = W.[lo] /\ C.[hi] = W.[hi]
  /\ forall i, 0 <= i < 256 =>
       ((C.[lo <- W.[lo] + W.[hi]])
          .[hi <- W32.of_int (mont (tw32 (izv L jb)
                    * (W32.to_sint W.[lo] - W32.to_sint W.[hi])))]).[i]
       = if i < jb * 2^(L+1) + (t + 1)
            \/ (jb * 2^(L+1) + 2^L <= i < jb * 2^(L+1) + (t + 1) + 2^L)
         then (icode V (L+1)).[i] else (icode V L).[i].
proof.
move=> hL hjb ht hV hC /=.
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts L hL.
have [hb0 hb1] := blk_bnd L jb hL hjb.
have hW := icode_bnd V L _ hV; 1: smt().
have [e1 e2] := ireduce_leveliE (icode V L) L jb t _ hjb ht; 1: smt().
have hB := lvB L hL.
have ha := hW (jb * 2^(L+1) + t) _; 1: smt().
have hb := hW (jb * 2^(L+1) + 2^L + t) _; 1: smt().
have ec1 := hC (jb * 2^(L+1) + t) _; 1: smt().
have ec2 := hC (jb * 2^(L+1) + 2^L + t) _; 1: smt().
have v1: (icode V (L+1)).[jb * 2^(L+1) + t]
       = (icode V L).[jb * 2^(L+1) + t] + (icode V L).[jb * 2^(L+1) + 2^L + t].
+ by rewrite icodeS 1:/# e1.
have v2: (icode V (L+1)).[jb * 2^(L+1) + 2^L + t]
       = W32.of_int (mont (tw32 (izv L jb)
                           * (W32.to_sint (icode V L).[jb * 2^(L+1) + t]
                              - W32.to_sint (icode V L).[jb * 2^(L+1) + 2^L + t]))).
+ by rewrite icodeS 1:/# e2 /= /mmr32 W32.to_sintB_small //=; smt().
do! split; 1..7: smt().
move=> i hi.
rewrite !Array256.get_setE 1,2:/#.
case: (i = jb * 2^(L+1) + 2^L + t) => [->> | h2].
+ by rewrite /= ifT 1:/# v2.
case: (i = jb * 2^(L+1) + t) => [->> | h1].
+ by rewrite /= ifT 1:/# v1.
by rewrite /= hC //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Loop invariants; k is the index of the last table entry read               *)

lemma lvl8 l : 0 <= l <= 8 => lg (2^l) = l /\ 1 <= 2^l <= 256 /\ (256 <= 2^l => l = 8).
proof.
move=> hl; case: (l = 8) => [->> // | h8].
have: 0 <= l <= 7 by smt().
by move=> /lvl_cases; move=> [|[|[|[|[|[|[|]]]]]]] ->>.
qed.

op [opaque] iout (V : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t) (len k : int) =
     r + 1024 <= 18446744073709551616 /\ cbnd V vB /\ frame32 m0 m r
  /\ 0 <= lg len <= 8 /\ len = 2^(lg len) /\ 1 <= len <= 256
  /\ k = 2^(8 - lg len) /\ 1 <= k <= 256 /\ coefs_at m r = icode V (lg len).

op [opaque] imid (V : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st : int) =
     r + 1024 <= 18446744073709551616 /\ cbnd V vB /\ frame32 m0 m r
  /\ 0 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) <= k <= 2^(8 - lg len)
  /\ st = (2^(8 - lg len) - k) * 2^(lg len + 1) /\ 0 <= st <= 256
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < st then (icode V (lg len + 1)).[i]
                            else (icode V (lg len)).[i].

op [opaque] iinn (V : wpoly) (m0 : global_mem_t) (r : int) (m : global_mem_t)
       (len k st j : int) =
     r + 1024 <= 18446744073709551616 /\ cbnd V vB /\ frame32 m0 m r
  /\ 0 <= lg len <= 7 /\ len = 2^(lg len)
  /\ 2^(7 - lg len) <= k < 2^(8 - lg len)
  /\ st = (2^(8 - lg len) - 1 - k) * 2^(lg len + 1) /\ 0 <= st /\ st + 2 * len <= 256
  /\ st <= j <= st + len
  /\ forall i, 0 <= i < 256 =>
       (coefs_at m r).[i] = if i < j \/ (st + len <= i < j + len)
                            then (icode V (lg len + 1)).[i]
                            else (icode V (lg len)).[i].

lemma iout_base V m0 r m len k :
  iout V m0 r m len k =>
     r + 1024 <= 18446744073709551616 /\ cbnd V vB /\ frame32 m0 m r
  /\ 1 <= len <= 256 /\ 1 <= k <= 256 /\ (256 <= len => coefs_at m r = icode V 8).
proof.
rewrite /iout => [#] hr hV hfr hl0 hl1 hlen h1 h2 hk hk0 hk1 hC.
have [_ [_ h]] := lvl8 (lg len) _; 1: smt().
do! split => // hge; have e: lg len = 8 by apply h; smt().
by rewrite hC e.
qed.

lemma imid_base V m0 r m len k st :
  imid V m0 r m len k st =>
     r + 1024 <= 18446744073709551616 /\ cbnd V vB /\ frame32 m0 m r
  /\ 1 <= len <= 128 /\ 1 <= k <= 256 /\ 0 <= st <= 256.
proof.
rewrite /imid => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC.
have [_ [_ [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma iinn_base V m0 r m len k st j :
  iinn V m0 r m len k st j =>
     r + 1024 <= 18446744073709551616 /\ cbnd V vB /\ frame32 m0 m r
  /\ 1 <= len <= 128 /\ 1 <= k <= 255 /\ 0 <= st /\ st + 2 * len <= 256
  /\ st <= j <= st + len.
proof.
rewrite /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hj0 hj1 hC.
have [_ [_ [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma iout_imid V m0 r m len k :
  iout V m0 r m len k => len < 256 => imid V m0 r m len k 0.
proof.
rewrite /iout /imid => [#] hr hV hfr hl0 hl1 hlen h1 h2 hk hk0 hk1 hC hlt.
have hl7: lg len <= 7 by case: (lg len = 8) => h; [move: hlen; rewrite h /= /# | smt()].
have [f1 [f2 [f3 [f4 [f5 _]]]]] := lvl_facts (lg len) _; 1: smt().
by do! split => //; smt().
qed.

lemma imid_out V m0 r m len k st :
  imid V m0 r m len k st => 256 <= st => iout V m0 r m (2 * len) k.
proof.
rewrite /iout /imid => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts l _; 1: smt().
have ek: 2^(8 - l) - k = 2^(7 - l).
+ apply (mul_cancel _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2; smt().
have e2: 2 * len = 2^(l + 1) by rewrite hlen -/l f1.
have [el _] := lvl8 (l + 1) _; 1: smt().
rewrite e2 el.
have ->: 8 - (l + 1) = 7 - l by ring.
have hC2: coefs_at m r = icode V (l + 1).
+ by apply Array256.tP => i hi; rewrite hC // ifT 1:/#.
by do! split => //; smt().
qed.

lemma imid_iinn V m0 r m len k st :
  imid V m0 r m len k st => st < 256 =>
     1 <= k - 1 < 256
  /\ - W32.to_sint g_DILITHIUM_ZETAS.[k - 1] = tw32 (izv (lg len) (2^(8 - lg len) - 1 - (k - 1)))
  /\ iinn V m0 r m len (k - 1) st st.
proof.
rewrite /imid /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hC hlt.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts l _; 1: smt().
have hjb: 2^(8 - l) - k < 2^(7 - l).
+ apply (mul_lt _ _ (2^(l+1))); 1: smt(expr_gt0).
  by rewrite -hst f2.
have hb := blk_bnd l (2^(8 - l) - k) _ _; 1,2: smt().
have ez := itw_ok l (2^(8 - l) - k) _ _; 1,2: smt().
have ->: 2^(8 - l) - 1 - (k - 1) = 2^(8 - l) - k by ring.
have e3: 2^(8 - l) - 1 - (2^(8 - l) - k) = k - 1 by ring.
move: ez; rewrite e3 => ez.
by do! split => //; try by smt().
qed.

lemma iinn_imid V m0 r m len k st j :
  iinn V m0 r m len k st j => st + len <= j => imid V m0 r m len k (j + len).
proof.
rewrite /imid /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hj0 hj1 hC hge.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts l _; 1: smt().
by do! split => //; try by smt().
qed.

lemma iinn_step V m0 r m len k st j :
  iinn V m0 r m len k st j => j < st + len =>
  let W = icode V (lg len) in
  let z = tw32 (izv (lg len) (2^(8 - lg len) - 1 - k)) in
     0 <= j < 256 /\ 0 <= j + len < 256
  /\ (coefs_at m r).[j] = W.[j] /\ (coefs_at m r).[j + len] = W.[j + len]
  /\ iinn V m0 r
       (storeW32 (storeW32 m (r + 4 * j) (W.[j] + W.[j + len]))
                 (r + 4 * (j + len))
                 (W32.of_int (mont (z * (W32.to_sint W.[j] - W32.to_sint W.[j + len])))))
       len k st (j + 1).
proof.
rewrite /iinn => [#] hr hV hfr hl0 hl1 hlen hk0 hk1 hst hs0 hs1 hj0 hj1 hC hlt /=.
pose l := lg len.
have [f1 [f2 [f3 [f4 [f5 [f6 _]]]]]] := lvl_facts l _; 1: smt().
pose jb := 2^(8 - l) - 1 - k.
pose t := j - st.
have hjb: 0 <= jb < 2^(7 - l) by smt().
have hC': forall i, 0 <= i < 256 =>
   (coefs_at m r).[i] = if i < jb * 2^(l+1) + t \/
                           (jb * 2^(l+1) + 2^l <= i < jb * 2^(l+1) + t + 2^l)
                        then (icode V (l+1)).[i] else (icode V l).[i].
+ by move=> i hi; rewrite hC //; smt().
have := ibfly_step V (coefs_at m r) l jb t _ hjb _ hV hC'; 1,2: smt().
have elo: jb * 2^(l+1) + t = j by smt().
have ehi: jb * 2^(l+1) + 2^l + t = j + len by smt().
rewrite /= elo ehi => [#] hlo0 hlo1 hhi0 hhi1 _ e1 e2 hnew.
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
(* The final product                                                          *)

op fin_coef (w : W32.t) : W32.t = W32.of_int (mont (41978 * W32.to_sint w)).

lemma fin_coef_val (w : W32.t) :
     W32.to_sint (fin_coef w) = mont (41978 * W32.to_sint w)
  /\ -4211197 <= mont (41978 * W32.to_sint w) <= 4211197.
proof.
have /= hw := W32.to_sint_cmp w.
have hm := mont_range (41978 * W32.to_sint w); rewrite /q in hm.
have hb: -4211197 <= mont (41978 * W32.to_sint w) <= 4211197 by smt().
by rewrite /fin_coef W32.to_sintK_small //=; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* invntt_tomont                                                              *)

lemma ldrsw_sext (x : W32.t) : u_ldrsw (u_sext32 x) = u_sext32 x.
proof. by have /= h := W32.to_sint_cmp x; rewrite {1}/u_sext32 ldrsw_small 1:/#. qed.

lemma zeta_neg (k : W64.t) (z : int) :
  - W32.to_sint g_DILITHIUM_ZETAS.[to_uint k] = z =>
  u_neg (u_sext32 g_DILITHIUM_ZETAS.[to_uint k]) = W64.of_int z.
proof. by move=> <-; rewrite /u_neg /u_sext32 W64.of_intN. qed.

(* the argument of montgomery_reduce                                         *)
lemma itw_word (z : int) (x y : W32.t) :
  u_mul (u_ldrsw (W64.of_int (tw32 z))) (u_sub (u_sext32 x) (u_sext32 y))
    = W64.of_int (tw32 z * (W32.to_sint x - W32.to_sint y))
  /\ to_sint (W64.of_int (tw32 z * (W32.to_sint x - W32.to_sint y)))
     = tw32 z * (W32.to_sint x - W32.to_sint y)
  /\ -17996806323437568 <= tw32 z * (W32.to_sint x - W32.to_sint y) <= 17996806323437568.
proof.
have hz := cq_bnd (z * 4294967296).
have /= hx := W32.to_sint_cmp x; have /= hy := W32.to_sint_cmp y.
have hp := tw_prod (tw32 z) (W32.to_sint x - W32.to_sint y) hz _; 1: smt().
rewrite ldrsw_small 1:/# /u_sub /u_sext32 W64.of_intS' /u_mul W64.of_intM' sint_small 1:/#.
by do! split => //; smt().
qed.

hoare invntt_code_h (V : wpoly) (_a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_invntt_tomont :
    v_a = _a /\ to_uint _a + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _a) = V /\ cbnd V vB /\ UGhost.safe
    ==>
    coefs_at Glob.mem (to_uint _a) = Array256.map fin_coef (icode V 8) /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ UGhost.safe /\ to_uint _a + 1024 <= 18446744073709551616 /\
       frame32 _m Glob.mem (to_uint _a) /\ 0 <= to_uint v_j <= 256 /\
       coefs_at Glob.mem (to_uint _a) = part fin_coef (icode V 8) (to_uint v_j)).
- wp; ecall (mont_h (u_smull (W64.of_int 41978)
            (u_sext32 (loadW32 Glob.mem (u_addr32 v_a (u_ldrsw v_j)))))).
  auto => /> &hr hsafe hs hfr hj0 hj1 hC hlt.
  have rj := ldrsw_u v_j{hr} _; 1: smt().
  have hj: to_uint v_j{hr} < 256 by move: hlt; rewrite rj ltc // /#.
  have az := addr32 _a v_j{hr} hs _; 1: smt().
  have ej1: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
  have lA: loadW32 Glob.mem{hr} (to_uint _a + 4 * to_uint v_j{hr})
           = (icode V 8).[to_uint v_j{hr}].
  + by rewrite coefs_load 1:/# hC part_at.
  have /= hb := W32.to_sint_cmp (icode V 8).[to_uint v_j{hr}].
  rewrite rj az lA /u_sext32 smull_of 1,2:/# sint_small 1:/# trunc_of ej1 /=.
  split; first by smt().
  move=> _ _; split; first by smt().
  split; first by apply frame32_store => //; smt().
  split; first by smt().
  by rewrite coefs_store 1:/# hC -part_step 1:/#.
wp.
while (v_a = _a /\ UGhost.safe /\
       iout V _m (to_uint _a) Glob.mem (to_uint v_len) (to_uint v_k)).
- wp.
  while (v_a = _a /\ UGhost.safe /\
         imid V _m (to_uint _a) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)).
  + wp.
    while (v_a = _a /\ UGhost.safe /\
           v_zeta = W64.of_int (tw32 (izv (lg (to_uint v_len))
                                          (2^(8 - lg (to_uint v_len)) - 1 - to_uint v_k))) /\
           iinn V _m (to_uint _a) Glob.mem (to_uint v_len) (to_uint v_k) (to_uint v_start)
                (to_uint v_j)).
    * wp; ecall (mont_h (u_mul (u_ldrsw v_zeta) (u_sub (u_ldrsw v_t) (u_ldrsw v_u)))).
      auto => /> &hr hsafe hinn hlt.
      have [#] hr hV hfr hln0 hln1 hk0 hk1 hs0 hs1 hj0 hj1 := iinn_base _ _ _ _ _ _ _ _ hinn.
      have rj := ldrsw_u v_j{hr} _; 1: smt().
      have rl := ldrsw_u v_len{hr} _; 1: smt().
      have rs := ldrsw_u v_start{hr} _; 1: smt().
      have esl: to_uint (u_add v_start{hr} v_len{hr}) = to_uint v_start{hr} + to_uint v_len{hr}.
      + by rewrite uaddv //; smt().
      move: hlt; rewrite rj rl rs ltv 1:/# 1:/# esl => hjlt.
      have /= [#] hj0' hj1' hjl0 hjl1 eA eB hnew := iinn_step _ _ _ _ _ _ _ _ hinn hjlt.
      have ej1: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
      have ejl: to_uint (u_add v_j{hr} v_len{hr}) = to_uint v_j{hr} + to_uint v_len{hr}.
      + by rewrite uaddv //; smt().
      have azl := addr32 _a (u_add v_j{hr} v_len{hr}) hr _; 1: by rewrite ejl; smt().
      rewrite ejl in azl.
      have az := addr32 _a v_j{hr} hr _; 1: smt().
      rewrite azl az !ejl.
      have lA: loadW32 Glob.mem{hr} (to_uint _a + 4 * to_uint v_j{hr})
               = (icode V (lg (to_uint v_len{hr}))).[to_uint v_j{hr}].
      + by rewrite coefs_load 1:/# eA.
      have lB: loadW32 Glob.mem{hr} (to_uint _a + 4 * (to_uint v_j{hr} + to_uint v_len{hr}))
               = (icode V (lg (to_uint v_len{hr}))).[to_uint v_j{hr} + to_uint v_len{hr}].
      + by rewrite coefs_load 1:/# eB.
      rewrite lA lB !ldrsw_sext trunc_add2.
      have [-> [-> hp]] := itw_word
        (izv (lg (to_uint v_len{hr})) (2^(8 - lg (to_uint v_len{hr})) - 1 - to_uint v_k{hr}))
        (icode V (lg (to_uint v_len{hr}))).[to_uint v_j{hr}]
        (icode V (lg (to_uint v_len{hr}))).[to_uint v_j{hr} + to_uint v_len{hr}].
      split; first by smt().
      move=> _ _; rewrite trunc_of ej1.
      by do! split => //; smt().
    auto => /> &hr hsafe hmid hlt.
    have [#] hr hV hfr hln0 hln1 hk0 hk1 hs0 hs1 := imid_base _ _ _ _ _ _ _ hmid.
    have rl := ldrsw_u v_len{hr} _; 1: smt().
    have rs := ldrsw_u v_start{hr} _; 1: smt().
    have rk := ldrsw_u v_k{hr} _; 1: smt().
    move: hlt; rewrite rs ltc // 1:/# => hst.
    have [hk [ez hinn]] := imid_iinn _ _ _ _ _ _ _ hmid hst.
    have ek1: to_uint (u_sub v_k{hr} W64.one) = to_uint v_k{hr} - 1 by rewrite usub1 //; smt().
    have rk1 := ldrsw_u (u_sub v_k{hr} W64.one) _; 1: smt().
    have ew := zeta_neg (u_sub v_k{hr} W64.one)
      (tw32 (izv (lg (to_uint v_len{hr})) (2^(8 - lg (to_uint v_len{hr})) - 1 - (to_uint v_k{hr} - 1)))) _.
    + by rewrite ek1.
    rewrite rk rk1 ew ek1.
    split; first by smt().
    move=> mem safe j hn hsf _ hinn2.
    have [#] _ _ _ _ _ _ _ _ _ hj20 hj21 := iinn_base _ _ _ _ _ _ _ _ hinn2.
    have esl: to_uint (u_add v_start{hr} v_len{hr}) = to_uint v_start{hr} + to_uint v_len{hr}.
    + by rewrite uaddv //; smt().
    have rj := ldrsw_u j _; 1: smt().
    move: hn; rewrite rj rl ltv 1:/# 1:/# esl => hn.
    by rewrite uaddv 1:/#; apply (iinn_imid _ _ _ _ _ _ _ _ hinn2); smt().
  auto => /> &hr hsafe hout hlt.
  have [#] hr hV hfr hl0 hl1 hk0 hk1 _ := iout_base _ _ _ _ _ _ hout.
  have rl := ldrsw_u v_len{hr} _; 1: smt().
  move: hlt; rewrite rl ltc // 1:/# => hlt.
  split; first by apply iout_imid.
  move=> mem safe k st hn hsf hmid.
  have [#] _ _ hfr2 hln0 hln1 _ _ hs0 hs1 := imid_base _ _ _ _ _ _ _ hmid.
  have hst: 256 <= to_uint st by move: hn; rewrite ldrsw_u 1:/# ltc // /#.
  by rewrite shl1 1:/#; apply (imid_out _ _ _ _ _ _ _ hmid hst).
auto => /> &hr hs hV hsafe; split.
+ by rewrite /iout /lg /= icode0.
move=> mem safe k len hn hsf hout.
have [#] _ _ hfr hl0 hl1 _ _ hC := iout_base _ _ _ _ _ _ hout.
have hge: 256 <= to_uint len by move: hn; rewrite ldrsw_u 1:/# ltc // /#.
split; first by rewrite hC // part0.
move=> mem0 safe0 j hn2 hsf0 hfr0 hj0 hj1 hC0.
have ej: to_uint j = 256 by move: hn2; rewrite ldrsw_u 1:/# ltc // /#.
by rewrite hC0 ej part256.
qed.

(* ------------------------------------------------------------------------- *)
(* Main results                                                               *)

op invB : int = 4211197.

lemma lifts_unlift (u : poly) : lifts_wpoly (unlift_poly u) = u.
proof.
apply/Array256.ext_eq => i rgi.
rewrite lifts_wpolyE // /unlift_poly mapiE //= W32.to_sintK_small.
- by have := rg_asint u.[i]; smt().
by rewrite asintK.
qed.

lemma invres (V : wpoly) :
  cbnd V vB =>
     lifts_wpoly (Array256.map fin_coef (icode V 8)) = invntt (liftm_wpoly V)
  /\ cbnd (Array256.map fin_coef (icode V 8)) invB.
proof.
move=> hV; pose P := unlift_poly (invntt (lifts_wpoly V)).
have hP: lifts_wpoly P = invntt (lifts_wpoly V) by apply lifts_unlift.
have hc0: icgr P V 0.
+ apply icgr_leaves => j t /= hj ht.
  have ->: t = 0 by smt().
  by rewrite /= eq_incoeff nttsum_link // hP nttK lifts_wpolyE.
have hc8 := icode_cgr P V 8 _ hc0 hV; 1: done.
split; last first.
+ by move=> i hi; rewrite mapiE //; have [-> h] := fin_coef_val (icode V 8).[i]; rewrite /invB /#.
apply/Array256.ext_eq => i rgi.
rewrite /liftm_wpoly invntt_scale scaleE // lifts_wpolyE // mapiE //.
have [-> _] := fin_coef_val (icode V 8).[i].
have /= := icgr_top P (icode V 8) i hc8 rgi.
rewrite eq_incoeff mont_coeff => h.
rewrite incoeffM h incoeffM -lifts_wpolyE // hP /mont ZModpRing.mulrA.
rewrite ZModpRing.mulrAC; congr.
by rewrite /Rinv -(incoeffM 41978 256) -(incoeffM _ 8265825) -eq_incoeff.
qed.

hoare uagl_invntt_h (V : wpoly) (_a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_invntt_tomont :
    v_a = _a /\ to_uint _a + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _a) = V /\ cbnd V vB /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = invntt (liftm_wpoly V) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) invB /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe.
proof.
conseq (invntt_code_h V _a _m) => />.
by move=> &hr hs hV hsafe mem safe -> hfr hsf; have [h1 h2] := invres _ hV.
qed.

lemma uagl_invntt_ll : islossless UMldsa87.f_invntt_tomont.
proof.
proc.
while (0 <= to_uint v_j <= 256) (256 - to_uint v_j).
- move=> z; wp; call montgomery_reduce_ll; auto => /> &hr hj0 hj1.
  rewrite ldrsw_u 1:/# => hlt.
  by have := step_ok v_j{hr} 256 _ _ hlt; smt().
wp.
while (0 <= lg (to_uint v_len) <= 8 /\ to_uint v_len = 2^(lg (to_uint v_len)))
      (256 - to_uint v_len).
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
  auto => /> &hr hl0 hl1 hlen hlt.
  have [e0 [hp hp8]] := lvl8 (lg (to_uint v_len{hr})) _; 1: smt().
  have hlt': to_uint v_len{hr} < 256 by move: hlt; rewrite ldrsw_u 1:/# ltc //; smt().
  have hl7: lg (to_uint v_len{hr}) <= 7.
  + by case: (lg (to_uint v_len{hr}) = 8) => h; [move: hlen; rewrite h /= /# | smt()].
  have [f1 _] := lvl_facts (lg (to_uint v_len{hr})) _; 1: smt().
  split; first by smt().
  move=> st; split.
  + by move=> _ hs hv; rewrite ldrsw_u 1:/# ltc //; smt().
  move=> _ _ hs; rewrite ldrsw_u 1:/# shl1 1:/#.
  have e2: 2 * to_uint v_len{hr} = 2^(lg (to_uint v_len{hr}) + 1) by rewrite {1}hlen f1.
  by have [e3 _] := lvl8 (lg (to_uint v_len{hr}) + 1) _; [smt() | rewrite e2 e3; smt()].
auto => /> len; split.
+ move=> h0 h1 h2 h3; have [_ [hp _]] := lvl8 (lg (to_uint len)) _; 1: smt().
  by rewrite ldrsw_u 1:/# ltc //; smt().
move=> _ h0 h1 h2 j hj0 hj1 hj2.
by rewrite ldrsw_u 1:/# ltc //; smt().
qed.

phoare uagl_invntt_ph (V : wpoly) (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_invntt_tomont :
    v_a = _a /\ to_uint _a + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _a) = V /\ cbnd V vB /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = invntt (liftm_wpoly V) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) invB /\
    frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_invntt_ll (uagl_invntt_h V _a _m). qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the same code and the same table                                *)

equiv invntt_65 :
  UMldsa65.f_mldsa65_invntt_tomont ~ UMldsa87.f_invntt_tomont :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof.
proc.
while (={v_a, v_j, UGhost.safe, Glob.mem}); 1: by wp; call montgomery_reduce_65; auto.
wp; while (={v_a, v_k, v_len, UGhost.safe, Glob.mem}); last by auto.
wp; while (={v_a, v_k, v_len, v_start, UGhost.safe, Glob.mem}); last by auto.
wp; while (={v_a, v_k, v_len, v_start, v_j, v_zeta, UGhost.safe, Glob.mem}).
+ by wp; call montgomery_reduce_65; auto.
by auto; rewrite zetas_65.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaInvNtt_UAGL_Proof.ec ◇
║  kapsam ─ 27288 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  dda19cc533453e8a9899d55b8da9858b7119a50b9635259f22bc9699a3207bb5475a1d6c2f6fe64598fa0a63c004e4397fcbd214b3dd4f22cd7220026f47d008
║
║  f6ca1915d82543cba1f576d7ff8bfc94be8dd5daf8b6272eb714415c8cbb637e913a5a183969c5b4d5ce36c32851188a7e0d5803eb0673c89e512dd581233943
║  a5eeb4ae8696213a5065336dbcc39d41c6da25678d11d74ec2d2c3373ade27fd91ec19e6eb71d577915ad48df31ab5cd30b642e1a4549214ede8b36af6b87ad0
║  63afe1fdc2b77bcadcb8a6fa26f24a6d720623708d7647b33b9d6ac1904a03eceebca8b14e8fd2cfda8a5bd6fadfab8fb5bf627667f05e1281087022be963444
║  9ebb32987b0f48f23d4c241461599303e999235783c2b3457065449ee86f3254b5b32d7cf48b3b23eaabcfbbeaa4380b558d9e6a8da96340704300a7aa34c747
║  04e817d972799b68cecc205f778cb9533b9969cb20e496f4a855c63ac7a0fe1892a1833c9fb94275423abc36d82e1dba44767553ca731da191aa6b93ef4a5e9a
║  13db9c954b7fdd71085734bf9a0b0c8d56ade321a539685e55a7033eeb35f5ebd21b8c99ff5e94321c0e98aa4f5b51b68f39871b5c363409056dcc026fd45fa4
║  f7d2b0fd18db399d16add2dda14be8441d2536d0da9f35b058c52320e4f82aff6cdbfda69fbd9900370602930bf031392c4feb656d49f8c17960afe1e6de9edb
║  c860384d4af43d862b7865a637e6353e3fbafafc476c8a8b75da931b9df903428cc52cc574446d062251efd9535a57292c9cca9f5c4c034ec733dc9b6c7f204c
║  99df22c3c431feb0e7633b2f5ed405e5146daa9cf997cdb9c7e29e95b91dfc1c17a9eddaacee5df7ee791e3d6b52d7550cf4d40ac3bd0eae8b286cf05402843a
║  f5597ea5f3bb0a21d5ebb69053f73060001065a4727018a3d5c3334bad9b49e121836fd5fafa69f5106e7606ed9754f4773f03afe8871de86992125ec1517558
║  e3050d4323a74bccfb9d3bcc823b0427d47aae2bef8cdc0a0435460bc95001be1a47f24e5c3fdfdcbafd96b6d2253ac9068d0ae8cd32665ef0dfe4a875e0c46f
║  4c62193e4b852648ad87f8d3884c8c1312063f92dd7dd0c99f479bd885974949ad22a84ba71f167d607658bf1931af8a40de8885d166e1040c288168ecb4975d
║  1624281ccba9b67fd1ec80a2c15c4bc3b4cdc8706d7f8c56ac52a2e7200d305f7892fe70bfa49bcc4c635585c0fc58f5dbbec60a0e72e791e3777d97ae12b5b7
║  3d0ef5e378fdf8df913455d98a7cb103aaceb49dba1092d8c8f88b274141f52de7b0bf3480444a3a84a6e1aaada72915d00b1a3c912b4349ce8be7aa8f02666d
║  672d7270bd3fb454afa097b1d88757ac3df12262216b64a2552e8cc1dbbd433ed457ecd50a9cdf9c6a7737b8d36a3ae4219e48c21b6bf5a4aafb9a724246e21c
║  14c3ee97185dcccc0213630837077901a4ed8e653e48e3e1318e2b8d89311eb637d83e0640003d587407dea39f15fa5eeed4254be9695c067820c115453c126c
║  5674150bccd8105a56c0d75088fc1ab8ebf35b47064b8a43164dc939e5d8d97238a809a5f733f13eec857610e1776897a52d91ca75b3be4bf2efed4b0eae8874
║  7eef74a224199320af0fe3cf17d621a613176623385c99099cd9e339dc34ce240f46cdda20c661b3567d940d2df71abb29c0693f648b94e495d2b768e255ab4e
║  abfd7820cf2c5093a7feffc5eadacbc7957d26672cfc913a757b993d04baefbdb16841598c459240875aee10e5c6dc8dd90598756715956ee51753979e5326f6
║  cbed34703a79022fd30b46e7ad072d66455af82fbda8d97df76696189e551a5c073b622dfc63168aac809a94e2f1326c0d3ce5c75833ca3f488f1a87139d3f40
║  214094d3a53851b952780d5e26015d03319f63bad8d9b5b0891f87ef35a85e50cfa94102c909b61460724cc805d303875b85188a76d36d3fffdece27de5710bc
║  c8a058ee6df02b421f8956404ed1f0a1f79b34b6fb87f9a4a6e1bd0034fdd34b73b234fd07d7db66559bf650edb5df4473d37b838dbe5448d7fd41be3d800a72
║  ca1fb1d8643dce618ebee5cd725b036221b820814f1153da206940d9639997cf7e0ad7542e075a98cbe242db696294025793ee8ff7aec18438560d6b58bb5000
║  81582de7f574c342664c89f57a128df1ef921aa3564b6ab5713d92c0d9ec61766000c1bce74dd53f09d851ddfacdc7f4459b30c0489af0921555f37f2f5219c5
║  becabd371117540c26836a56caad9ecd5829257ce39dfb9b8bbec1724db38c9e5fc73ee03a6376babba88c885497f592f24d528838d3209c2658683377baaabc
║  5b05434d18bd06591a194fc17bfcf090aa2bb9a67eeadcb0cead4756d657397bef75ac4414b0008f26501c465b423df8a9c0946915041d7cb081ed5ed3ca14ea
║  4f1a3350dec71646aa573e7bc5aa37fd755cc7265034d0ec2df558423d3363a0528537ff2bd60739edc8e1115821d4cf4970ae6aebe3ed890468fb4609121c75
║  a5bf0796e4f48c91dbabf13235de327210c244b7c89c33521e0c6abae15e952f66444bfd506612fe9673f5ffeaa38554b0c13dc3b5a71e0e1182cba81f8ae577
║  2d8d4447c0583e6a89efc9c1f01a1dd0083fcc1faddd95f194c157f9d655c059b51df646b8c9c57e769322ebb00f754135d979699fe0811dbe17e601b45b6976
║  ba4060f826e7eff1ec845c9a854d6d423735d17f63a0c0aa2a3c5bd495635b39f068552504540f815161f24aedb44475d03fe2323d80b7278bc5268cc0e366f3
║  2bd1baf66e88a8d355311ea730b590d7751c062ce5281d0de6e23098e78c8576996f4a1f4a1dfeffe5e903b0660c322e50548165190dced3d4d582f23d22554b
║  96332258d0d3cdbaa99033dd510c9a51c80e35ab3cbc22cd55472fc458322a84ffd5ec202883a4f4f4d2219e157dcf6ed92b8721d438e29f975d21bb45c4b346
║  e69b197f71ae1e49b17b7a41047bf656c5dd95997790bab75a638eb0b39c8daec2004d0e20fab19af851923aa6a80868b5334ca51446e0067f4315a4e44515b3
║  40650dbce9bbad625ca1e819358a0a29dc73f31ba59857e169f2e44cbe06e6544e6d32bf19883e8264ccc8868544295d3ce7b693646ca68eaac3284ba4536244
║  ec563ef072909a07d8d9ec260d83adec92e2bd0933aa7bc7265758f7e6f874bfe54eb7d4cfea9312f06399a64fd023f7ba589ad9984dc7273d46fb0fa76d7729
║  a477ada99ada90dd7078fafdaca9c4afefbd34e2dfc9a5289f800085836cb0b49fefe89265831219dd8cb68bb399950a2a4ca64eaee07eceb79d3b4c53609170
║  537a507334a52d470bc5d0c975169b57200bb162278f90618e0a396dba13a912f5beba0822b48d8b02105972f576d52b2acc32710ab546c6396b6f4f7f60c1b3
║  b707558d2291995f129347ee9560ddc699ffedda8a0037bbbb9a5d6362d005b98e5027b016bd68a64358d0135d9d964d06c1c01ad2b260445f3f94ce52b83ed3
║  e6acba97ddf4ada7a8467f65d882b13196f544b927617be74f9519de13b5923487d8c705cf9a3852aef3ea0ec57f00d19bacb5322628cafc1ee38c0e04348ecb
║  d62cef8802b62ea4c951a24ab2c80a5b6e6502d463410fb0670d70f900cb0cd408611e8e78c02dc2b199d7e7c64181c2c677a8fad4552bc530da8447ebac3820
║  b8997f1a739db610021f971d631725f36187c4d1d09a996ad6658bf2db93ae9ca0840bc68754dca8145543d82644598de651e9dd315398403489abb5158dc725
║  74b4e013da578032aa784eaac7671e76dc0702c0b4035cc7e360b173ea27115d7e1e133d1295039421c627baec71a37569c9b1f85dfc085099cd14fa7e884522
║  d41db60482a7dfaaadc57d924141bb46a5f428fae4ec2bd5feb64e5260ea175e8e3ecfe680cb80a720864e817a5a074e660ec0cac65fc983658880fb6c8857e9
║  04abb406218eca68b69e92367e8419190f6e45e8274ecc90a173b451b451fc06bedec6b28815a75122334530e43fd968786a669734f3f2288c502fb4a8b90e52
║  8e72fa36619ec1d4dee9ca7926c286f4684c5e4bb354d4f743b6a558aa42cbb594fea9ed2791ad4dc0d7be5bafd91164c909735beb9a18fe7a91bb9dd395dc98
║  4e2573c0d389ca1fa7e9723e29f7fc5a9612e5fa3fad483898ba9b6b1471c0e7b578b017225a8dff32bee915d345c49d22d78ef03f6e4af415beb6c76429ad67
║  13bd771e47c051d6fee1204a196d58fb839b599ab781c4b76de298c7e0e9bc1f257f90ac5c0ee64dfe90922de26abba9de037e50ab01b66f7e616e50ba386eeb
║  bedeacb8e25abe1f9da167bb650b24bdb2e8bdc5d5f8a11ae0c653e1f3daa349fe007e9c0effbcd0a2e75fcdced8df327b7885ba2e2f0acdc78b83ea44f8e15f
║  8bd52895d12c42a432c8b66d92556c76c0a0ad2f08f836d65a25fa2fb56efca509725de1ba85f3b99652f49ef58ee33cc97645dcc907f93f5588dfe9a2348747
║  791100d3f84d83de9db77e585baf9db85018f76b4b74dfc790b90b9326475ff5ab4451bfc55e9db1cc00dcd1c3e7dc43b792bffdf6fa0042940a3058332de066
║  6c8d41a6f2888649e22aed9ccbd5a34671d50b9f2c404269fc85028c94cce3ccaeabc638c9125b2f702d7263f4366bf66ebc91000314e9e1b4362c7c7f0286c1
║  8459d03ce2994fc2c94c5fbb1c1045f782a0d4397ff23dbd1b0098104fe1f484ed8763e22c52bfb3ebc7e67a22ce6c6588478ff383c65600bfa28c94e875eceb
║  d5258990d83926318eaf2fa82f56fdb486c794986e13bfd28a578b6c753c0e0c39c3386f7063e990830b2da5f7577da230e6680f0bb8631e949c879403bb7ec6
║  f7e0e245af7059f83b0dfeb9a93438c2a603a9dfa0bc65ee6bb2ec73e5b9573cf450ef28c0b41aaabe6606c45743ffbcb46326ca4471ed32d436c901f17c3667
║  946527b849385cdb85aca7a3c77d77097bfd5020a400451e362a0111ab76e07e1f5cbc9754e85ea54695e0d855aaec8ec0bc45e9c858ba40248d7db042279408
║  6df162f95b7e04376fe103370b9eb115f388e7beb439d816c6b3e16bb29391131daada49e9c4446995eaec564427a7709409ad0429961e298c109f95c8e7f706
║  f545a0a58921c781f7c1d3af1d9e15b3c91378fbf8cf0036733ba73429029b9e0b101aed32a47337654bf454094d6a4bdc45fa346311362b0f9e83713bf53c8e
║  5d07a1e2928a5e186ca3d6468ea193728a3cf5ba359e57c9231f82b0d53948941c2d734f0bbb3a66c335a52521e2058011b5b79cf4b85fca1af59e35930cd9eb
║  c1170fb842455979c4fc90fada4dc6a78da426f7f770bbece79483f02ee9473ef15b08ee1a2f050ce9aebeb881f6ac7b83b5d4192a18dcd8f86a8cabaa35e7a5
║  d35cb4ea31acc9727bcf85960dd4d33bef9f70ec53b2f6d5f9cfa7a7185e2fd713fd17ae6ce03e79286c01013267274dbb1e077674b98c65f2b3001eb95e3b21
║  a2f5c406df4eb9771fe73169bd5fb01bd4cf58fe1537748dc9fc3fb4b388fcab6cad4ecc7a2b8b2f385751c098b73dbad17f98449809a1e58e01bbe298e35a5b
║  e415564b51434d994ddf5f85fcd6c43522c6b03e686825871d2e6d5135d7c611b665ee7521252b88d5daf4f692c425e88a7f044fe9d0ee8fd72ce1223af90e68
║  09a1d9970d5c86110ac675f6a7af6e30f8f4b61f1201ebe95f99bb7e8f88e0680d64d22541bfa361358bcfcbd524f1e7262b8f0f9e966a48a39180ec312dad0d
║  9ec923352d02d64eccf602eee6977d111ec251eb6190d14c359fd0d49f9391bcac19d020b2a491c5e895018e17c0585f1a5eae97f0ff79a20b7fc13d8a7b8b47
║  d30893cb75b7795b9b961ad359762b51bad2beeb921fec424b347fb6b89be35dba3b7f44696c0d9b37defa18e0b0e1382e1bced459efbaa275957c3be45e6123
║  95f40ce69969d101d8567e0768627c262a0aa0c60b052a4647638bc9e19cf89cebc8b58d592ed03418479e9d23317f2456a185b9e1b2bfa97092b4e913224b46
║  0e97329c38cf7c87c2942ccc1d4d9b0928839a25b4f345baf01003eae2e5016797e5519f448a0609a878425b1ddcafe461f42aca526720557521c0153d838adb
║  13e79df2cecedb0a9172b25de72b3813e86449f3572750752c79a31921d85a8a961ac2f70f7e1c2b9ba1a275774a30d7d9d294a2db6559e4a0b5395acda0c441
║  6f2cd074955bda20a09bca2dd41d083aba8eb8b81f3b14580249c16216ee4b039477926b272f9409d9b3674b6380eb19dac194f0d26b737d9e30ae3c0cf40016
║  3ca45163b242255130118eaec1d03e106172f2f1627cfc762f0a5e207366f5c8a37edac6eb8afe90112a31c67d87b293484596d78daba68feee28f8ced20164b
║  16cd02c35de3fd01cab87f0dfbe2e3d98cc35461aae9e707afb4e2f5cd9b0e21eddfe71b525c0fb36d1abd66186aa6c3e38d522033012dd4e1765c1c1759d887
║  0b0c57888e99a9c2f7416875ceed222a2e3668a9ddea0a33354142717895abd1e0f3455baee8edfc263e0a182c365e777f92031e232a48537a7d848696b1dd00
║  0000000000000000000000090e1622282a323f
╚═══ 1 ═══╝
*)
