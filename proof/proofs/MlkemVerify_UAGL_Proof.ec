(* verify_ph   mlkem_verify a b n = 0 if the n bytes are equal, 1 otherwise
   cmov_ph     mlkem_cmov dst src n c: c = 0 copies n bytes, c = 1 leaves dst    *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32.
require import UAGL_Sem MlkemKem_UAGL MlkemReduce_UAGL_Proof MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof.
require import Sponge_UAGL_Proof.

lemma sign_bit (h : W64.t) :
  to_uint h < 256 => u_shr (u_sub W64.zero h) (W64.of_int 63) = if h = W64.zero then W64.zero else W64.one.
proof.
move=> hh; case: (h = W64.zero) => [-> | hn].
+ have ->: u_sub W64.zero W64.zero = W64.of_int 0 by rewrite /u_sub; ring.
  by rewrite shr_of.
have h0 := W64.to_uint_cmp h; have h1: 0 < to_uint h.
+ by case: (to_uint h = 0) => h2; [move: hn; rewrite W64.to_uint_eq h2 | smt()].
have ->: u_sub W64.zero h = W64.of_int (18446744073709551616 - to_uint h).
+ have hs: W64.of_int (18446744073709551616 - to_uint h) + h = W64.zero.
  + rewrite -{2}(W64.to_uintK h) W64.of_intD'.
    have ->: 18446744073709551616 - to_uint h + to_uint h = 18446744073709551616 by ring.
    by rewrite W64.to_uint_eq W64.of_uintK.
  by rewrite /u_sub -hs; ring.
rewrite shr_of 1,2:/# /=; congr; smt().
qed.

(* ------------------------------------------------------------------------- *)

hoare verify_h (a b n : int) (m : global_mem_t) :
  UMlkemKem.f_mlkem_verify :
    to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe
    ==> res = (if mbytes m a n = mbytes m b n then W64.zero else W64.one) /\ Glob.mem = m /\ UGhost.safe.
proof.
proc.
seq 6 : (UGhost.safe /\ Glob.mem = m /\ 0 <= n /\ to_uint v_h < 256 /\
         (v_h = W64.zero <=> forall j, 0 <= j < n => bat m a j = bat m b j)).
+ while (to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
         a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe /\
         to_uint v_i <= n /\ to_uint v_h < 256 /\
         (v_h = W64.zero <=> forall j, 0 <= j < to_uint v_i => bat m a j = bat m b j)).
  + auto => &hr [#] <- <- -> hn0 hn1 ha hb -> hs hi hh heq hc.
    have h0 := W64.to_uint_cmp v_i{hr}; have hlt: to_uint v_i{hr} < n by move: hc; rewrite ltc /#.
    have en: to_uint (W64.of_int n) = n by rewrite to_uint_small //= /#.
    have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by
      rewrite /u_add W64.to_uintD_small //= /#.
    rewrite (addr8 v_a{hr}) 1:/# (addr8 v_b{hr}) 1:/# /= en ei hs /=.
    have [h1 h2] := diff_step v_h{hr} (loadW8 m (to_uint v_a{hr} + to_uint v_i{hr})) (loadW8 m (to_uint
      v_b{hr} + to_uint v_i{hr})) hh.
    do 5! (split; first by smt()).
    rewrite h1 h2 heq /=; split => [[he e] j hj | he].
    + by case: (j = to_uint v_i{hr}) => [-> | hne]; [rewrite /bat e | apply he => /#].
    by split => [j hj |]; [apply he => /# | have := he (to_uint v_i{hr}) _; [smt() | rewrite /bat]].
  auto => &hr [#] <- <- -> hn0 hn1 ha hb -> hs; rewrite hs /=; split; first by smt().
  move=> safe h i hc [#] _ _ _ _ -> hi hh heq; have e: to_uint i = n by move: hc; rewrite ltc /#.
  by rewrite hh heq e.
auto => &hr [#] hs -> hn hh heq; rewrite (sign_bit _ hh) hs heq /=.
congr; rewrite eq_iff; split => [h | h j hj]; first by apply eq_in_mkseq.
have := congr1 (fun l => nth W8.zero l j) _ _ h; by rewrite /= !nth_mkseq.
qed.

lemma verify_ll : islossless UMlkemKem.f_mlkem_verify.
proof.
proc; wp; while true (to_sint v_n - to_sint v_i); last by auto; rewrite /u_lt /#.
by move=> z; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

phoare verify_ph (a b n : int) (m : global_mem_t) :
  [ UMlkemKem.f_mlkem_verify :
    to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe
    ==> res = (if mbytes m a n = mbytes m b n then W64.zero else W64.one) /\ Glob.mem = m /\
    UGhost.safe ] = 1%r.
proof. by conseq verify_ll (verify_h a b n m). qed.

(* ------------------------------------------------------------------------- *)
(* mask = 0 - cnd                                                             *)

lemma sel0 (x y : W64.t) :
  u_or (u_and x (u_sub W64.zero W64.zero)) (u_and y (u_not (u_sub W64.zero W64.zero))) = y.
proof.
have ->: u_sub W64.zero W64.zero = W64.zero by rewrite /u_sub; ring.
by apply W64.wordP => i hi; rewrite /u_or /u_and /u_not W64.orwE !W64.andwE W64.invwE W64.zerowE /= hi.
qed.

lemma sel1 (x y : W64.t) :
  u_or (u_and x (u_sub W64.zero W64.one)) (u_and y (u_not (u_sub W64.zero W64.one))) = x.
proof.
have ->: u_sub W64.zero W64.one = W64.onew.
+ have h: W64.onew + W64.one = W64.zero by rewrite W64.to_uint_eq W64.to_uintD /W64.onew !W64.of_uintK.
  by rewrite /u_sub -h; ring.
by apply W64.wordP => i hi; rewrite /u_or /u_and /u_not W64.orwE !W64.andwE W64.invwE W64.onewE /= hi.
qed.

hoare cmov_h (d s n : int) (c : bool) (m : global_mem_t) :
  UMlkemKem.f_mlkem_cmov :
    to_uint v_dst = d /\ to_uint v_src = s /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    v_cnd = (if c then W64.one else W64.zero) /\ d + n <= W64.modulus /\ s + n <= W64.modulus /\
    disjN d n s n /\ Glob.mem = m /\ UGhost.safe
    ==> mbytes Glob.mem d n = (if c then mbytes m d n else mbytes m s n) /\
        frameN m Glob.mem d n /\ UGhost.safe.
proof.
proc.
while (to_uint v_dst = d /\ to_uint v_src = s /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
       v_mask = u_sub W64.zero (if c then W64.one else W64.zero) /\ v_nmask = u_not v_mask /\
       d + n <= W64.modulus /\ s + n <= W64.modulus /\ disjN d n s n /\ UGhost.safe /\
       to_uint v_i <= n /\ frameN m Glob.mem d n /\
       (forall j, 0 <= j < to_uint v_i => bat Glob.mem d j = if c then bat m d j else bat m s j) /\
       (forall j, to_uint v_i <= j < n => bat Glob.mem d j = bat m d j)).
+ auto => &hr [#] <- <- -> hn0 hn1 -> -> hd hs hds hsf hi hf h1 h2 hc.
  have h0 := W64.to_uint_cmp v_i{hr}; have hlt: to_uint v_i{hr} < n by move: hc; rewrite ltc /#.
  have en: to_uint (W64.of_int n) = n by rewrite to_uint_small //= /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite /u_add W64.to_uintD_small //= /#.
  rewrite (addr8 v_dst{hr}) 1:/# (addr8 v_src{hr}) 1:/# /= en ei hsf hds /=.
  have es: loadW8 Glob.mem{hr} (to_uint v_src{hr} + to_uint v_i{hr}) =
    bat m (to_uint v_src{hr}) (to_uint v_i{hr}).
  + by rewrite /bat /loadW8 hf //; move: hds; rewrite /disjN /#.
  have ed: loadW8 Glob.mem{hr} (to_uint v_dst{hr} + to_uint v_i{hr}) =
    bat m (to_uint v_dst{hr}) (to_uint v_i{hr}).
  + by rewrite -h2 1:/#.
  pose W := u_trunc8 _;
    have eW: W = if c then bat m (to_uint v_dst{hr}) (to_uint v_i{hr}) else bat m (to_uint v_src{hr})
    (to_uint v_i{hr}).
  + by rewrite /W es ed; case: c => _; rewrite ?sel0 ?sel1 trunc_zext8.
  do 5! (split; first by smt()).
  split; first by apply frameN_store8 => //; smt().
  split => j hj; rewrite bat_store.
  + by case: (j = to_uint v_i{hr}) => [-> | hne]; [rewrite eW | apply h1 => /#].
  by rewrite ifF 1:/# h2 /#.
auto => &hr [#] <- <- -> hn0 hn1 -> hd hs hds -> hsf /=; rewrite hsf hds /=; split; first by smt().
move=> mem safe i hc [#] _ _ _ _ -> hi hf h1 h2; have e: to_uint i = n by move: hc; rewrite ltc /#.
rewrite hf /=; move: h1; rewrite e => h1.
have ->: mbytes mem (to_uint v_dst{hr}) n
         = mkseq (fun j => if c then bat m (to_uint v_dst{hr}) j else bat m (to_uint v_src{hr}) j) n.
+ by apply eq_in_mkseq => j hj /=; apply h1.
by case: c => _; apply eq_in_mkseq.
qed.

lemma cmov_ll : islossless UMlkemKem.f_mlkem_cmov.
proof.
proc; while true (to_sint v_n - to_sint v_i); last by auto; rewrite /u_lt /#.
by move=> z; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

phoare cmov_ph (d s n : int) (c : bool) (m : global_mem_t) :
  [ UMlkemKem.f_mlkem_cmov :
    to_uint v_dst = d /\ to_uint v_src = s /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    v_cnd = (if c then W64.one else W64.zero) /\ d + n <= W64.modulus /\ s + n <= W64.modulus /\
    disjN d n s n /\ Glob.mem = m /\ UGhost.safe
    ==> mbytes Glob.mem d n = (if c then mbytes m d n else mbytes m s n) /\
        frameN m Glob.mem d n /\ UGhost.safe ] = 1%r.
proof. by conseq cmov_ll (cmov_h d s n c m). qed.
