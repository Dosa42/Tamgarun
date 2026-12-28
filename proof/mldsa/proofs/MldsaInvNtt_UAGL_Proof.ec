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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  7339baf11ddcb15dbb335394f0d908076ae4ade95d707a0fea1253a083d22f6871f408226eda224af646d5ecd575c0a3de6bc943f8c6867c1b32000281f13103
║
║  0e876f0749d4a85f892127db6934f175e35fe05639600abd678917e7966f30f55662bbdd40cc2c3ea312a84747171141dfc54278b75e62934fc1d08d55423d21
║  7d8d95c546ef7b1a91f8a643680b6c5b6fe985fb9a170abe2dde57c2392fe1f3cca65ab2c840bac3d3a56f6c09f47f3be405655a7effe400d5d13299a2a87d20
║  534930185e707167f122d2dc46c0002d34fdde93ed2d0f92b0af2fa19fd1b1b5d9cb085a97fba7a71ffd90404a45be7b8d160027f532771d88d09a7f911efaa7
║  9e5055c8eb2a5d712b5cf585c3f0570766feeb8ccfd2c9a7b00c3ead0cec316603f0e81419b530bb8ac7e196e46bce356ef61d7d7a86694698bd174857221526
║  b8948754461d7114ce69eb64fc9160f75ea5f31abff547db5ed37e4c9bc1efe81e3b1a4fa7a8bbde8ff674ef7fbadfed244569c43e1bcb23477ace2ab7fe8353
║  07ca8758f9e671ca825a737e307b11c62c87cd6f0361e7b617f08d3460cd54e7cf75e40adf0a3ef5199c5e7e02ba948dda5e21bc806192265cde779c2753df88
║  1338e02026018ea8e837f19eedad3abbf6c688eaa640c62b760ed3702b5477f377a1f6eec1e894890bfca01dd09e3f57638780082005d0dac0fadaaec408705c
║  3403eb23883029e3171258dfb2bf7c76c9529a6945b1f539ea742bab11ca398930d7c8ca6ae5b33ce59f002b37f8bbe2046b4ce2b5e8e98c9342a28dd3cc5b05
║  e49381cc36de5fd0053f9967cd27ade72ee9322f74fc84cbe19fd6673a381001ccb9ddb08e3dd14d1cf950072f918c5d4ebc117459a6d96b5cf6f25d624e0d74
║  5b4eca752b5ff1660498b202afde00386096cb8e3affd18424323a5f14d33d09518032fe34b1633da3b6c0c72e110bb268b0216e38601e47cad5d770757569a5
║  c88a2fd45ccb07010904b285e0905827c317113f08bd7f7661e75d6c9e2c422c5ce66287363d14470f2da4d45a2491b85959bf812269ee46063fb57a484dc7b0
║  a2e160fd20024cbe1f81403c78a16a5abc6ae3b331e055b64a66bf5bb091a694eeb75a8e4f7fcc26a1dcf447f76e5fb774e148a5b27637272155d83b36b4be55
║  43c7b04b70429670972b0d87626f192011cf6186c40355cda3fd489bfef5d0ff021ecd384cdbb46e980551381730de5b731c0062b370bd91c7e50fbb8f84d26e
║  769f02e10d16f645105a5048269be33111b4b78f15497f5f9769159a1a49587080c8e7c62c2622f7d0489206bf83c774f476788f21dd6fd8e23b8a32af0bbb78
║  d48c700ed31141a8eb70ab94e4957a0903f52a6d9866a217c073e9cb3c5a5329d273ac376490fa751080113ef74c1bfb174aec17355a1280efed2e2e2423c735
║  446a42569a0d7d461aa7ff98ae2326a97caf99063e3ab1f2c6357fa898b5df57cfee92b3a974fbf69d141140c7c9279003175b9e277d56511a6c4450a0cb9b6e
║  2f5b64439b53a25bed9f51313e0dbd2b28da5cf52af8be111a71a1c00f18e33a3b0b19df3e0c78ddb45759f1fc38930ac1a88f09868d1952715566280c7f876a
║  3dc634b8d1e4b566c14b39645dea964edd15ff91813640485a0eec39aa6338304c28da9bd332a66f6dc60489806e39f2c44a74490dbad424745a054ed54eb086
║  17882dc5817cb22ee7893d8f4fa533f3f5fee13d968adf8708a1e43c48a385c3a41e59fe0e9bd3fa38cb1ff7deee1f5a52c1493dc3a9189af351d69400393dcd
║  5257227316b9dfdbc5ab0d2005ff8dc3c582719cab869aab09b53f15fcc73e1daf7ecbd3d1768da6109961e02fe5b9790d7b900b2ba34501473319a2dfb44825
║  2a7b88f341dcc0a1b159965479b0b54e85cea09dfd4d00156424b9d06e78e3fc70780950e35ea7ff53e19efc942cfdaa00ed682f6624dcaf544099fa0cc905c8
║  3ed55758e5b37338e9688148053df8992b74189a771f9b2a3b6946edfc078063d61d9f802f85425af1119fcb5818aaa8742de419111126186d0489082d8bbee4
║  f7ee09a7f913ff3071de7f278847da323af7049392b8d8e96edc0b5fcfb2e2601f3eec76ff3df421153740123ffa38614888100ce2e62985dbafaaa1d4d72ad5
║  f9bb8aa62223e3837bfbd5196d13acf506575846bbd42bdcd6b05ce2eed67171d6d6297ef1e96d4c9c3745e75306468071401d4c6d1099ddf82b306a872530aa
║  a333abefa96a03280b1f724d5fdcbab5fc2776fdfa6ded6b0778a78c0c42b8b461138c642e95eb7dddd3e5cd48f45b756a47d0db3f16e1288a3b4afab004836c
║  ac8c669726c5517f3f205ad76b1bb78a8f8f97ac74e36d59dab832b8a863edeaf307acfd629a23dcf7b3227c8db3e1f4f7bfc56fb9f54984d3b4ce8b285107c9
║  b1c4cdfa775198e92f8a04e85a9d0067f4c5f0b633e3ba9fb2b8ec5d6af179794e273cc6b678bb9c0d2aebbda0caa14e8e82882d135500d9d98f579c1ce31214
║  54d07e5c52359f1ed340f0076b0de524eede903957ea17560aacff69e42d65cfdabaf0f3f9b13152565b0496d08923d31c017ea65b078b857529c413bc7b24db
║  fec2182a458dab7859a401bf807dd5b5c70ad295e17e7fd9316c0a2508941d353447e93a1dc4cb96fa2fb810f8637056535431aa01fbc432154d0b4a1a271941
║  b691b66675a11f84d86b541c329ab042ae7601d589c5b95d63e0c53c5e5d2908f390b0e1115141535c7de90bfa64985d5eaec2245a5d7392b697210ad8b844c5
║  b4744034907d652ee8a0ccdcf105337cbb08ee6bebd97443a8d83f7362b7cd13055fd1fbdf3fb277ba0e80939ac252c91340fe35f11e3a62b12fd7d7226be6e7
║  19d5211c4055b05e324aa7955ea4592a8fa55e065ab52110f48b9b5d10e7789e60cc2619eabc3034238046f538a7717eb4e66ffbe0ae7ee6adaef79be731ee60
║  3bf0f33efff93fe4dfd1d3716024d621b54bf2989203221275a50d1b2d8973029ca8a2fb5da87e98f786947ca66cda7ebb4bd2a4c843ef7ec44001f56f17a324
║  a2ad4477487fb7e7338176fd2c526526165e02187d8ed97bbce5ca951794383477414e6ffcd85d945cd913de1f55c53fd26f1b85c0295143d08999535f0f2923
║  c42ab087eca4315645954ec06f2680727adf604b1b4d15ee0455646f43e8bb573c6b86feafce3c13d870e904f41e0da12f93a3598df3716e45e7131dea44c1e6
║  85d57cc494d2644a9004bbbede5a22c19c7a3cb643d70b4522b2b3587d4825834bd1d82289a146a47ac6b9e3f075015d583f3bf8f8eb8412e8406f858de23d9d
║  f03a3a454556523156ae39deb37a8d756b5c07de1f87909092d29cfb3dafc0225fb8953e789e1350f73c319a64b373faf57030c3954f8f5c16f50e0cac17ecb0
║  30e8cb1bcb8cd825252344ae258d999622bcb2e81b4a463ce81307a60f44c626f940405138e1e119394ed0a28e0b2410480cfe1d804e7dbd10db5781a9b3c450
║  6b76654050dbc170576f8455ae2e8389007d594666bd26c15e032814aed96d1907bff2b4795c6f237282f293d0a5cb306fbd5e3656cb405a2d034b2dbeab6aad
║  6a90758b3e3e9531ba77763f215de505c28adda260d7757887a0a01551df918096da50f5444ba8b62effdd59e36b95f3e3179a651bb00b1169762dd6d3358453
║  697195d20b06efabec099e64261c710186dfebfcc4380a2a0eda817b4e4c00497ae2d7c6b538b32b1b339a124d8d21f3ae224de9c6289e58e25408a485b775e9
║  c2a62c30015a3a361f691bd038ed358f934cb022d81e9dd2256714c593c7f482af9890164de8fd7fc0763ab811100a79801bd5acc18a3c763b948fd493c38a7b
║  732b4ea8cb89ef532ec9246e2f5d2cadc79be309a23a73597e34fbe21ae9b70afd0298968771af97da5d7a50d3b0e9c9a28ec5d2e8ef0eca7db88d41e6a3784b
║  d4f88f6efea6be21b6fe1ccd57e8d939fd131b0d5db54f12db30b3c80e4c0d9553334ee1d2408dd8eb2e25d3a031e869c9b65d797a69c1312c3515021b0bccb6
║  06660ba42619adffbb7e693638d43dfba1da8e5c3ea95c3ef08196429e1cf9cdf367ad2fc5d24881013f462dd2615866789a83a1ee24c03798f3bfafe51634ad
║  3342ca8b8a0814fbe4ccf0866750c02c0f495d726969b471bfbd827e504095e6f475d2e9ffb16b56926bab820f29540c4cc02639b57638502e1cb14164585590
║  7c0b83bf57255b1d024c0825fecfc29cbf6243329fca468ffa18a78a09d4fbde6091e574a55f9f24e630a7049f4b828594445a0dfa0e0592817fba53d651a4b6
║  c85d88b633468f0229d4b9e8ed1033200281f920cf8b8dc1fb285083cb694e847f1ac3cd4626720b057842b5cf806040f3c4bcc5719981a8e039a9059be78b57
║  97973bdeeb5d10b6738434c5127fea20a46773516909f57f25ae29ccd07bbf51bc57df6cefc77e802d0fdbb8d7adeddd85a8061660d32b720224320f9072c8a7
║  0878201558fa39b9825964cecf90c3f1c9c0b97c3b0dec188f8cec7582dbae64b76c121f6d35dcba21f796ecf96f8ee7b980547f136bad7860f6ffbb8a37ed34
║  159cc9f7ee6c6667d41a9ee8b1b99a00d3efc981c8e4df69578a8f9c3e4d73fc2b82cb683220e1b5e1415cbc127c06fe4e814908baeef5d99023b73376b80ae5
║  d8bb0da4ff2a5b101f00d47da8f07f865c9866ac4e2b71eb12c1677b9757393c9da57df5a775a3126c3279f97c8d676edc4b69292310ae2be3cf7dc8ab62736f
║  3f3388ba617d71ae6cb83742999a0127a586d892b26795e3fd465a158df0e1bc438ffc1d0eac2a728aabbfa2689405f8dc5069fdbbfb887bbd3d194cb9f3dcda
║  bfb08069833cd8a98708482baebd80d67f40f50e1fdbb693180bebe2e43606a7e6d3dd4efddfd7c8c373dda78f7e8ff2b4e37178ed75ad4106240fa9ff126f20
║  9ad64e674df9815bd6885001843e4b461c5460302963a13635bc87fb48dc3160409ecbe9239d05f015d91ce1aad79445fbd6c76bf645fe7b4b547db249881a49
║  cc3de10c397a7c660da6631f12699cc11e757da611530f7d65196696b884aacad09aab21964a1bb9606b61ea3bed5942c656f60a040c270789a18a33286d40e8
║  40b4afd9e07a71b851ae55ca986e51a83410e5edf453540b1ae50254aec0cc7b35f09f21894d7879b1d8f19c4e05daa777770829fcc681d5aab43281055de80a
║  22c865e3ea508a9cb6a41494c1ff206b7ef26a22e26e14eb1a4fedf59c55a43715bfaef9e7f18353c90b7bcde00d01c87e9e2e0603f41a66a2f0cd360aeea2b2
║  7e77d7ddca48845183d322ea8ba24af4303a4bc493abba95865bf4f676bb1a455d3bee5356acaf069f9a6d3dd3b0dcacdf8e3076966a943599c737f22a8aacb4
║  0ae1e7133db6db58d58d68bf3659c2ff9aab347933bf2ce21be68f2900c0679c38bee33accc927bb9b92a4d368d1ed14c0b6819bbf28df29dc55cf1069fdea8b
║  b752de27b4abc2d4069cab190634b4db513256d612a61b02feca2a4213178454afede9396eddff3ddad271910ae6f5aaaa083bf2be913ffbaa59191129e30e98
║  4f12969d14d62e97883344c7926485e65e74be45d6cbac57b512354b4fa4bd315e54df8ed5b4bf68f1576efadd2e3bde62c4a6768ceedf69bfe817dc4aedb5ef
║  24c0d4af7597e873979fe0702ac8ee8d3186c919c1123719bdedd1d3e1dd1ccadf36e3c702eaaf821bf29dde9491fe64e747214272d9e3dd48e04e47416bec41
║  a6ba863ff3346c52a4c641e3bb0b67c68f418bdea4d513ad4e2c963f4e866aec75191e2bacb9b2a36be5b11a700f34d8acf41592a494a439812880bdca576d76
║  ffa614ca686f77b2b333a6dbccf306cb35f387818a2b4bc10279d8de812acb54ee06997950699afc47214fe87790f46e960bb46ce5fb67ccd556ebca187ff503
║  7d1652fbbd1e1ff23ab616f5b2bfc9773ed0a11db6844a220e07622e137475632d8f6e796484e2d3d4d4aa8c417cbcb0ac982e12ae717b8bbda5f1c678b9d391
║  a6e3e1ffc75ef0d932a4fe808afed70ccc4c2088bd056af552846f3ffb6b0cf67f01d30468452f57950edef8ee6f14ae9d5ea0da9384d3dc894c6f6edd9388c0
║  7859fc2266cfcce004642995f5755b02dd0d36a3b9b958a33767977eed8d35446a5e2c9623a84311520325b185db18a2091f96b09de5371b99212c17631f549a
║  928bdfb76971953f74280aa3baf4e9e204b396948c120ef1bbf8cfe25ef1ef349b730725e94407229bbd23f723544d6b7b87a33cb03ec3738cfeb6cc642f0660
║  982c80a10a44e6f864fdaa82f45dd6c279840eb8a24add5b2cb3293319602eac728ad4527bd6c8ef20af25008969e0aa305986b01bc5836940fb95709e5460ab
║  ce87f6fa732ac68645cd92bc6608f4e1a372a8c6102c56628496d177ef95c6946915f529e9fb61c7ff398641a36a62f49dbfa34a9dd986e584ce53f92318d301
║  108da8b3b6e81e223031596b959600010f374f7fb4db233b3d4142445a6a7c88c8f15c5e747edeee6087e4f6fc0910131b3e3f425a6588b2cce2090c41505a88
║  ad00000000000000000000060e1622282d3a41
╚═══ 1 ═══╝
*)
