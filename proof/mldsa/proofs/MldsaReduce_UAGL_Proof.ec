(* montgomery_reduce, reduce32, caddq, freeze of ML-DSA-87 and ML-DSA-65.
   q = 8380417, R = 2^32.

   mont_cong     mont a * R = a (mod q)
   mont_bnd      -q < mont a < q                       for -2^31 q <= a < 2^31 q
   red32_cong    red32 a = a (mod q)
   red32_bnd     -6283009 <= red32 a <= 6283008        for every INT32 a
   mont_h        montgomery_reduce returns mont a      for |a| <= 2^62
   reduce32_h    reduce32 returns red32 a              for every INT32 a
   caddq_h       caddq returns a + q if a < 0, else a  for every INT32 a
   freeze_h      freeze returns a mod q in [0, q)      for every INT32 a
   mont_zq, reduce32_zq, caddq_zq, freeze_zq           the same in Z_q of Spec/GFq
   The 65 procedures return the same values as the 87 procedures (equiv). *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.

(* ------------------------------------------------------------------------- *)
(* Integer specifications                                                     *)

op mont (a : int) : int = (a - smod32 (smod32 a * 58728449) * 8380417) %/ 4294967296.

op red32 (a : int) : int = a - (a + 4194304) %/ 8388608 * 8380417.

op cadd (a : int) : int = if a < 0 then a + 8380417 else a.

lemma mont_mul (a : int) :
  a - smod32 (smod32 a * 58728449) * 8380417 = mont a * 4294967296.
proof.
rewrite /mont.
have [k ek] := smod32_cong a.
have [l el] := smod32_cong (smod32 a * 58728449).
rewrite el ek.
have ->: a - ((a + k * 4294967296) * 58728449 + l * 4294967296) * 8380417
         = (- a * 114592 - k * 492168892383233 - l * 8380417) * 4294967296.
+ by ring.
by rewrite mulzK.
qed.

lemma mont_cong (a : int) : (mont a * 4294967296) %% q = a %% q.
proof.
rewrite -mont_mul.
have ->: a - smod32 (smod32 a * 58728449) * 8380417
         = (- smod32 (smod32 a * 58728449)) * q + a by ring.
by rewrite modzMDl.
qed.

lemma mont_rinv (a : int) : mont a %% q = (a * 8265825) %% q.
proof.
have ->: (a * 8265825) %% q = (mont a * 4294967296 * 8265825) %% q.
+ by rewrite -modzMml -(mont_cong a) modzMml.
have ->: mont a * 4294967296 * 8265825 = (mont a * 4236238847) * q + mont a by ring.
by rewrite modzMDl.
qed.

lemma mont_range (a : int) :
  a - 2147483647 * q <= mont a * 4294967296 <= a + 2147483648 * q.
proof. by rewrite -mont_mul; have := smod32_bnd (smod32 a * 58728449); smt(). qed.

lemma mont_bnd (a : int) :
  - 2147483648 * q <= a < 2147483648 * q => -q < mont a < q.
proof. by move=> h; have := mont_range a; smt(). qed.

lemma red32_cong (a : int) : red32 a %% q = a %% q.
proof.
rewrite /red32.
have ->: a - (a + 4194304) %/ 8388608 * 8380417
         = (- (a + 4194304) %/ 8388608) * q + a by ring.
by rewrite modzMDl.
qed.

lemma red32_bnd (a : int) :
  -2147483648 <= a < 2147483648 => -6283009 <= red32 a <= 6283008.
proof. by rewrite /red32; smt(). qed.

lemma cadd_cong (a : int) : cadd a %% q = a %% q.
proof. by rewrite /cadd; case: (a < 0) => _ //; rewrite -(modzMDr 1 a q) /#. qed.

lemma cadd_red32 (a : int) :
  -2147483648 <= a < 2147483648 => cadd (red32 a) = a %% q.
proof.
move=> h; have hb := red32_bnd a h.
rewrite -(red32_cong a) -(cadd_cong (red32 a)) pmod_small // /cadd; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The four procedures of ML-DSA-87                                           *)

lemma mont_w (a : int) :
  -4611686018427387904 <= a <= 4611686018427387904 =>
  let l = u_sar (u_shl (W64.of_int a) (W64.of_int 32)) (W64.of_int 32) in
  let w = u_smull (u_ldrsw l) (W64.of_int 58728449) in
  let t = u_sar (u_shl w (W64.of_int 32)) (W64.of_int 32) in
  u_sar (u_sub (W64.of_int a) (u_smull (u_ldrsw t) (W64.of_int 8380417))) (W64.of_int 32)
  = W64.of_int (mont a).
proof.
move=> ha /=; have hl := smod32_bnd a.
have ht := smod32_bnd (smod32 a * 58728449).
rewrite (low32 a) (ldrsw_small (smod32 a)) 1:// (smull_of (smod32 a) 58728449) 1,2://.
rewrite (low32 (smod32 a * 58728449)) (ldrsw_small _ ht) (smull_of _ 8380417) 1,2://.
by rewrite /u_sub W64.of_intS' sar_of /mont //=; smt().
qed.

hoare mont_h (_a : W64.t) :
  UMldsa87.f_montgomery_reduce :
    v_a = _a /\ -4611686018427387904 <= to_sint _a <= 4611686018427387904
    ==> res = W64.of_int (mont (to_sint _a)).
proof.
proc; auto => &hr [-> h].
by have /= := mont_w (to_sint _a) h; rewrite sintK => ->.
qed.

hoare reduce32_h (_a : int) :
  UMldsa87.f_reduce32 :
    v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
    ==> res = W64.of_int (red32 _a).
proof.
proc; auto => /> h1 h2.
rewrite ldrsw_small // /u_add W64.of_intD' sar_of //=; 1: smt().
have ht: -256 <= (_a + 4194304) %/ 8388608 <= 256 by smt().
by rewrite ldrsw_small 1:/# smull_of 1:/# // /u_sub W64.of_intS'.
qed.

hoare caddq_h (_a : int) :
  UMldsa87.f_caddq :
    v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
    ==> res = W64.of_int (cadd _a).
proof.
proc; auto => /> h1 h2.
rewrite ldrsw_small // sar_of //=; 1: smt().
rewrite /u_add /u_and /cadd; case: (_a < 0) => h.
+ have ->: _a %/ 2147483648 = -1 by smt().
  by rewrite W64.of_intN W64.minus_one W64.and1w W64.of_intD'.
have ->: _a %/ 2147483648 = 0 by smt().
by rewrite W64.and0w W64.of_intD'.
qed.

hoare freeze_h (_a : int) :
  UMldsa87.f_freeze :
    v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
    ==> res = W64.of_int (_a %% q).
proof.
proc; call (caddq_h (red32 _a)); wp; call (reduce32_h _a); auto => /> h1 h2.
have hb := red32_bnd _a _ => //.
by rewrite !ldrsw_small // 1:/# /= cadd_red32 //; smt().
qed.

lemma montgomery_reduce_ll : islossless UMldsa87.f_montgomery_reduce by proc; auto.
lemma reduce32_ll : islossless UMldsa87.f_reduce32 by proc; auto.
lemma caddq_ll : islossless UMldsa87.f_caddq by proc; auto.
lemma freeze_ll : islossless UMldsa87.f_freeze
  by proc; call caddq_ll; wp; call reduce32_ll; auto.

(* ------------------------------------------------------------------------- *)
(* The same results in Z_q                                                    *)

op Rinv : coeff = incoeff 8265825.

lemma RinvE : incoeff 4294967296 * Rinv = Zq.one.
proof. by rewrite /Rinv -incoeffM -incoeff1 -eq_incoeff. qed.

lemma mont_coeff (a : int) : incoeff (mont a) = incoeff a * Rinv.
proof.
have ->: incoeff a = incoeff (mont a * 4294967296) by rewrite -eq_incoeff mont_cong.
by rewrite incoeffM -ZModpRing.mulrA RinvE ZModpRing.mulr1.
qed.

lemma red32_coeff (a : int) : incoeff (red32 a) = incoeff a.
proof. by rewrite -eq_incoeff red32_cong. qed.

phoare mont_zq (_a : W64.t) :
  [ UMldsa87.f_montgomery_reduce :
      v_a = _a /\ -2147483648 * q <= to_sint _a < 2147483648 * q
      ==> incoeff (to_sint res) * incoeff 4294967296 = incoeff (to_sint _a)
          /\ -q < to_sint res < q ] = 1%r.
proof.
conseq montgomery_reduce_ll (mont_h _a) => />; 1: smt().
move=> h1 h2; have hb := mont_bnd (to_sint _a) _; 1: smt().
rewrite sint_small 1:/#; split; last by smt().
by rewrite -incoeffM -eq_incoeff mont_cong.
qed.

phoare reduce32_zq (_a : int) :
  [ UMldsa87.f_reduce32 :
      v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
      ==> incoeff (to_sint res) = incoeff _a /\ -6283009 <= to_sint res <= 6283008 ] = 1%r.
proof.
conseq reduce32_ll (reduce32_h _a) => /> h1 h2.
have hb := red32_bnd _a _ => //.
by rewrite sint_small 1:/# red32_coeff /=; smt().
qed.

phoare caddq_zq (_a : int) :
  [ UMldsa87.f_caddq :
      v_a = W64.of_int _a /\ -q <= _a < q
      ==> to_sint res = asint (incoeff _a) ] = 1%r.
proof.
conseq caddq_ll (caddq_h _a) => />; 1: smt().
move=> h1 h2; rewrite incoeffK -cadd_cong /cadd sint_small; 1: smt().
by rewrite pmod_small /#.
qed.

phoare freeze_zq (_a : int) :
  [ UMldsa87.f_freeze :
      v_a = W64.of_int _a /\ -2147483648 <= _a < 2147483648
      ==> to_sint res = asint (incoeff _a) ] = 1%r.
proof.
conseq freeze_ll (freeze_h _a) => /> h1 h2.
by rewrite incoeffK sint_small //; smt(modz_cmp).
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: the same code under the prefix mldsa65_                         *)

equiv montgomery_reduce_65 :
  UMldsa65.f_mldsa65_montgomery_reduce ~ UMldsa87.f_montgomery_reduce :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv reduce32_65 :
  UMldsa65.f_mldsa65_reduce32 ~ UMldsa87.f_reduce32 :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv caddq_65 :
  UMldsa65.f_mldsa65_caddq ~ UMldsa87.f_caddq :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

equiv freeze_65 :
  UMldsa65.f_mldsa65_freeze ~ UMldsa87.f_freeze :
    ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; call caddq_65; wp; call reduce32_65; auto. qed.
