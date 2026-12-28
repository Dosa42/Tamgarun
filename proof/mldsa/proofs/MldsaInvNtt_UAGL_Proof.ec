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
