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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  564ce273a6395207aed5e19ce9f8fa154096e7720370f16083bca04bf92f11cb7a9d44e05567efc5d7ec88a3671389ea65213d63d14a57961b9f74ef9ee16501
║
║  237014e7b2795d11ff6b47520d2f3608f46b20c252eaacb331c8c21a0d6718bb50b26bed65fa7ec247e0e36bfe3238ab935793759d6698a42bb66639d16c3344
║  5ce4dd3793476eafe6c9c24853236b0c32222454211823eaecf6144f8ccc398a7d73b8d8672ca253cd5f5ab3c87152a3b6374f752cc162dc2d749de316ef884c
║  b5023d47ae7073b5e672ffdbea1f0bd7f0b31f545dd85faea73d594251935074ec61133dc4dc270d0b38a98bb7577f6582865e652b2fbc74e42b19aa412bf114
║  1befa38e7ff2c202eb2291c2c8f485697109b08f619563ed5a9662de2f1c7d262e2fe7dbc7c94bd37d76568fcc7de51025cff4ce49f7c2cba025f420622c0772
║  26007fc209081933524594d8643d48312246f5be9b38dd937d2cc4379136a28f2ad5357d252814fb9687ebe74408be5fe38ced7875c8fc4aa15e4bcaaa0b43ec
║  4fe0094cb8a9ba4043bb4dc7641a47f5df44917c04a7370e0307bcdf4554045e4063b378ad37a71cc0514e1fa5933b3c5afbea0e4d49606e1fa9c4c162ca59b6
║  6a1bed595b5236294990cc43e77852bccd3b730b359b814ce84cd1f15aa38eeb5a9b86ca9c170e369913593f06e6ad30d2a0926c941dcff205635df787cece4c
║  e5b63d55faa014e9b5c085d81bc741874a6847be055b7c797b4e73fa96c57b5c2d1a9af3c7d791ad90d384d718d9f1f2ddf9309e3cfe9615dda64ac8fdc16716
║  eac805233052f9134b7654d0b57989b110abfbcc0592bef77a7bc95603158a65b221c5b136925b70286aabd532d31132e45f6fdc9e503d5c736d4869fdd790cf
║  21c3336125b93d7a91531f286201a4cc2cb1ddda8263b14328ada3b7281a792f3d0e8ad3e0738c40b9612481e69f01fdbc6c22a7ce3df11ff440be3b805fe2f4
║  e1a284606e5fcb45b97e372ea719aee0b33fce89f92b23f280f3e1bb4870296714565392ed0d62afcacccb0c86fe573f0b6847bd14ec7ccb298fd5f327e10955
║  fc663822db3936f78f0f5eecc30a4b4a3134d512e81333949e8a8a276a3878aed974fd1c894b379c0355079be9f1af49788d9d1f153d5015bfc30f8c9ad62b5b
║  655c18afe0289137019bd33daf3e4fc75f324cb19cfe398af214fc03666c823cf259e99d0135685a861d328b863d8d2ddb495b0e8e7d2ad7248e4f5c0413c703
║  3edf8c7a0e5572a1fd542910eee3840be3a073ad50552ffe1dd3af57c78495f04ccf26aa7ad7de78b2e3962759e06b036e4d8c5ed335c51382520f22785da354
║  134457fe5e8fff1dc1b86925282c51bd638339a6e09478a040486b315ebfe394ce4e9832934e46194c01dbcdfeece67f5c783d06f8935455da8f0faadfa0c900
║  e37909700f366822f9234baab553e37bd09ddb635b3892d865c85a861b2a393c11c12ffab281e6cf29e97d21ff0af4e11831c29e0ae091f0dad1417b594bf11d
║  035b7df664b8b7052159a2d93fbc32bd9a506b519ebba141e02bd6f67cdc7756ad5434138da209aaaedb6a7097684d7094a41769978e75075a692e1b88acd190
║  6708f835487a460ca3c97c33d49bbc8a064c94517c99c9dc5a5407fa4f6e305f480b4121e5b16cb66ea28431232bc123baa54317f229ced3d6350bddd345dd62
║  b628811367d72a6f3ffc34994f36d7e0e9717f6bf1a2e62cf958319fcd4e6c4a8b705b5a12355382a5062e7aa35e1d52af3b6b6a736e258e1247fa0a9c925581
║  0fa2613e8715368cac9de3b47849bce8056230df107be52f94fe98a2b006aa3078ae61c5d26fbb51c87b6e72206f744f86d7a0b0439a4fe34354c48440542398
║  228542db95006d68ebb6e1c6ba4c7caed102e5d8c7cc1d0180c0121b87555ca1cc265e039747be8fcae1177133a3c1dadfd311ca03490b89ba06cb28ca3ea5e0
║  41a3827d02a8455dc3a438b34010457b81b728bb35a2bd3be47452799a34a48b7bff1f71ea734f52da745accf3b34a32767a3f4c7db2a407b0800a40c37c73b0
║  474958211b3b8413b2d276d1e199b57ec161becfbd509575c8b518ec0575f413c5d08a88d6476f64fcfb00a1d37594000e03fb85e0fafa936b71f41173c33816
║  a512a21e83c359014f71769d206a58bd56e3dcc5de4e5b8909b6da9feee1c8188e9b5daa2fd65dd63758de7cd155657a1e53f56cca53a9a3b8b44022af152fe8
║  606b839ac82c1f0e1700bfde932e682ab61d8501bd7999c9ef07a4851b541a50c41b8c3bfb135582bae44ae01ed05a4cda18c1e82820bffc4dfad800c496b9dc
║  8c870922acef410391a1b8b3b7c8b09aa246a52cc7d3f7d20fd9fe8f7203566d61e1715dde9966909c76199c2fff0c489717a31ac4a333e45025da11c2b1786b
║  b96f5c6f07693ec1ff646bfe8f509d2e0ace80807318cb5c245bd9fe2e91d1a7f0968cb3f17a079b3b4e3fbf6527e447a066cee5423d1fbb7a565c5adc0461e0
║  6ddc297213dcd6abc91887254ca3a4f34d7aeddc01a47ede345b5b9084522c49f9f08bcacceaf9f3244dc6b325c5d375ca0984a6974db9e848a2a87b22749cbd
║  10824e002164fab3b659594792d5689ef59ba30f68c81cd0ef4727ce32fb0f5d5a5176cd442f00723f5b8095c3c38f4c27a7f9193877f5ef17e5f98043566c6c
║  afd103ec5bd4e0eb907d2fcf18411118f3dcabaf1a27935d1617a71e2e85d7af00d0410ce17356eecd45317b2841910a0f460b6dd236c2f3191009f6e44d6e75
║  3ed33817f93de5c67aedac85c6508fc35578cd113662a92b0979649876c3ccee47ce7121b9797cda0e3677eac40bbceb132eaa3cd8c5ba0ee4a0d2f69c4383e6
║  16fa378a8944951be15b670bfd126981e31470aa63c5a20f0477b23c7231e55dbe44ede8a279b1974e6cea6225cb2a518b05e6a33003f4deb132024489cab9c3
║  0ca7bb00ce70438fe6cde86ac9d2c3626bf8d17b319b5e662236fe33127b407b3e6ebaa069398dd024810689c91fd4b7711faf75cb2495a88051ec1c418f0941
║  f4c1fc6341a4578634d266698891325eeb0eb1fe4727437600d1dcc4001d76d73278d049f31377afdc9f33c71b2d2fad84dc28f239a1d9b1eba5e259ab0f5ec7
║  72eb7b48a7f1e1c189d0f10b2ce9f05c8d5c26520e6e52567fabc0a11c3dba150be1fb5ceb9b861b293784b592610bb21a15b2727c177a8e47a9b723e1c7a21a
║  33672f72700add5c2d3a6009485d7e27dfca3d35fbb090e8c12ea40201bf722829b452a97a07bbaa709706292223a22478706f6edb54c3f5f555e517abab1939
║  1d0c15d26a266999a9a18c5c615a05d6cfb91d9823439b8dbde7c0819fa1389f37dfad10abe0c4072600e1829d11f2370127f0ca3f494d0d3667ca18e7e68c05
║  26d210c5daab26ee41731b2c07895992fcc8f7195890cc51e30435e27cf4a764f35fd78b525bc4f6cbda4a24da1e8e54278eab42504d1c32e93228d7e5fbe314
║  abeb1d0efacabd41ca3bb06a9451a403a437777ddc1ee20d69d9cec3ed204279663b764b97b540cc0aa1f3ff89e00f915dab1cb1d3e340e7175ee18c617fc85b
║  9710a4c8c019aae67bfe295db3cbd43d67131d14ea6b2f4005d89f9ccc60734c5c8e5ac8063c7eb02e40caf4865c65216e5d028a004ccce4bb28bf8b323f936f
║  850381d475d1f2a32aed9631339f6a5622355915fb6a2ac75575473fe8dab25daae05a17201de723a65fedb64af36e2f45f747172d9bdadc3a1e8a0cd2157a09
║  2947e8c36d2dd67566c6ffca0b90ef2b7ef79b191e2466e4a3549ac2ee17b33446e19c6ef572c68c96cb0b1755615540d869e47a09aaab63f381d1604a39654c
║  8cfbd579fd9e61137a39acb8711962f1f2a3d1e5a7ada3eb67fa88201f3bef09e9c683eb862a3367e99c18a7b7532bb997bb7a57886154ebb7babd422bc8b818
║  0c023a989fe0d240bf244a1bce9e564fccfd9ec1881faab9e21a8ec7d85c3dfa2fcfc2401c0255f8217392fe4d5b088c78e128fe5d1eba62c453c61c96f1073b
║  fd06c1f9fd4e583c267ced5e0ac496a2a447c961f10f1cc5a43ac38dad99eae33927c282a3fbc6f7c97ef1c98c0a05e50f86650242d119556cfaa6d8f7c56905
║  b49c7c646ddd1833ac08709a5535cff8a6f8caf31f5aedc3d3b881b33a743282dc6eb098124e1b5b718965d7e1de00282a13e29d83af5dbdb23e993a6389c466
║  ec43df7d2ca4108d1dc263064ebb60a41343b4fecd02084ba86d140586b9502b4e504878a4db7a180293ca4faf2ed33235894d1aae8a7d2ba2d60fe0e7d01e2f
║  ab9023fd0aa596a6e8f3d3bb17903b23fc0ebe6c724278d3ff43070e3ec661d3b3e9a442e02e53f3e0b77e270871246e5410c5de69b9ab2e1a11a62a652fc8da
║  e745b8582f9141823b12c663161c75790f979a0d615730d467e57242ac5754b805b90c95d9624099d443b5785a2e516cdae34948749d178d7a0d28ab4f8280f7
║  80374da6a6e0acd8e847ef50c7bb52295954045acb89b9d408f9b4bc4d003a146d9931a8e3a8fd6755c9ccfefc80cd4725f9c7455f9f22dcd372895466a1ed63
║  31c6629c3376c3145cb2f5b8f3df894cfab366772a6d26d1afd0f0b4d5cf1e296846420f4b3959b2e4f5fb04387b9cbe5634f51ba48cfa87362dbf2ccf346d5c
║  7f3ceb7939324c9a1afaa36b1c072e004e8c2329b8b754b42149488ddf10a6aa30fd9fb557df8ccc2af6a2b61a87a8d6f9375d0d10dbda0d1023c929af85222b
║  14ed6e1055462b510ea4af773713018937ea32e79e16045b85c1f6ffcbe85aeb31bfe1505231f41d363413136193be858f2f58e981dfee2dc1077f2e49e4bcd6
║  055e47fbd595e2bb56b629c1f397c22b572ffbbaf45187a788b5f4d151ded4705fc7fce8f5f0e172d680478a0ac291d220c4f1928594a488c5282c332095fa80
║  3a5b7cc5053e5d81232ed0df2c75d199c42a4a48bdfbb4d9bcf49ad7e3bba093b758640cdce62f558cbce333ff5dc23cc2c5577260b2c04c35023124fda790c8
║  2056abf9c7ead156434029294f625b8740cf5b85821f2c4a0351eb113eee982e3a782899df6c8cff4c41647e5ab6c05133030eb11409b7a566fd9c83411de7ee
║  c069501aa7d19babb065d33a260ecb6455791751081570e31a18f21e6faa2acd20faa1f3cfea1bcc57e9c60b73689f6ab12cc63f032af8844c0dab7b9ebe6e2c
║  4e7cce7138082845df5409a74226f3af2f486e6eba48c29a080583d8c6c0bdf896d02a1edb9558461eef1e8e879aae3dc336131e356e3e843ce6169500bb8bfa
║  cd0b1c8a2707991fd916201d37b0eecf1867d5734e96d8189fe299604cc7858cf9039c9141484c066267c9070afc83f9af36e54d27ec20694156dbdec1dc2fa4
║  b681df84e3a4dc1fb2d5af6cbf07fb61ca74c446c890038a01a16073701251d994932028ab8aeea92d6f0078f7416beae84770c8d6daebb2c107d12cefe23b65
║  b9db29e8f2c5d23e84f9f2398f9fb2d60728f52f061947928dd811570d4639e9fc3dc15befa2b3d5a7af8018545c13633074c794ca82d669886325d5d0d339a9
║  44a956262e77127724142726b1b485a0f78c225a3b44a7109041c30ce028cb0b957fe9a66d20845ac5cd2fc6e4c38b6e6cf03a1d698619bce8bbe2e8854f2f61
║  27df3cd3a4367550536f68e92391d5836c478ee8ddf6c6137ec9921498b9613a97f23e9d550d152dc0e4aeb4a19147ebbfce5094c9e2a515ef78c8061c629db9
║  21d76c38e60edcf49b6fed3540e83056a80434527760e56b89c23c71dd7d664752abcac011d5507ec3676c37025deab543faf7b2285210b3558a6a1e2597bcf2
║  83773df48aeb74a960c1d085068bfb9b58df1c301424f08baec340ec4f4d7b2dbbc446ca5a41c19baecfc3aa9cd5dfda4196b369406d78e13edac9267963df2b
║  5d07cf9f5aadd5566cc3f3b9035135275f0fa0ad44fbacbcdd924eb5940bd746c49d01f8efe254c297172606a3b91a1064bfd563205e881b738f87c43bcd9af3
║  bed6d407100dcbc559c986ae975d17c3c7a61164311202b911f650a3d04de4d9b88d8802d0c4228f59c9c739a95f0cef97218a51e4b8e1fc88c31a1326b9c7d0
║  523794010a65ac8b6e80c1a9f6c54645d734fef8363bf9a39ebeed5c164b12733a94404760d75bdf227a09f161ef4190a6b877cae7e6993f6af3fffc805630c5
║  3ae9685b4688b1b9f2e20123205a49306b6b99f25443d7a93a6ad830287394ac3bdb936b286de7e08140dae64f4c6f8ba5fb0d0421d4cee59580f8bc86f63ea6
║  60a099d49965d83eba70406efad6ffa02274ffc1f8164dab62a41822864fe135daf49e6f6aa7bab8d2810bac6b5a0dd3d3212cf4c147a9a7c7086838c8dff67c
║  6c76140bef0864a761c167ae39d9a7b96f0ba0ce618caf02e4975007ef32948197a0c17e65558de1ab4e9cfd0feec67d2a89b7327b4427cc538a1db7ba329900
║  152344455a67717c00292a32528da4bee3193742659ab3cbd2d3475f6381af2b50556d96a2cccfeefb242c38515399a6c7e62c35365a71869bb0c9d9eb180000
║  000000000000000000000008111a1f29323d3e
╚═══ 1 ═══╝
*)
