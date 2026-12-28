(* mlkem_poly_tobytes, _frombytes, _frommsg, _tomsg, mlkem_polyvec_tobytes,
   _frombytes against ByteEncode_d and ByteDecode_d (d = 12, 1) of
   Spec/Serialization.ec and Compress_1, Decompress_1 of Spec/GFq.ec.

   poly_tobytes_h     bytes of r = encode12 (a mod q),  -q <= a[i] < 2q
   poly_frombytes_h   r[i] = (decode12 a)[i]
   poly_frommsg_h     r = Decompress_1 (decode1 msg)
   poly_tomsg_h       msg = encode1 (Compress_1 a),  -q <= a[i] < q
   polyvec_tobytes_h, polyvec_frombytes_h
                      the polynomial result for each of the k polynomials
   recode_h           polyvec_frombytes; polyvec_tobytes

   The byte loops are related to decode12 and decode1 element by element
   (dec12_nth, dec1_nth); the encode direction follows from
   encode (decode x) = x. *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
require import BitEncoding.
(*---*) import BS2Int BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32 Array128 Array256 Array384.
require import NttTree.
from Spec require import GFq Rq NttRing Serialization Compress EncDec.
(*---*) import Zq Serialization.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof MlkemMul_UAGL_Proof.
require import MlkemPolyvec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Elements of ByteDecode_12 and ByteDecode_1 as functions of the bytes       *)

lemma nth_bits (l : W8.t list) (i : int) :
  0 <= i < 8 * size l => nth false (BytesToBits l) i = (nth W8.zero l (i %/ 8)).[i %% 8].
proof.
move=> hi; rewrite /BytesToBits (BitChunking.nth_flatten false 8).
+ by rewrite allP => x /mapP [w [_ ->]].
by rewrite (nth_map W8.zero) 1:/# W8.get_w2bits.
qed.

lemma dec_nth (d : int) (l : W8.t list) (i : int) :
  0 < d => 0 <= i => d * i + d <= 8 * size l =>
  nth 0 (ByteDecode d l) i
  = bs2int (mkseq (fun j => (nth W8.zero l ((d * i + j) %/ 8)).[(d * i + j) %% 8]) d).
proof.
move=> hd hi hs; rewrite /ByteDecode.
have hc: i < size (chunk d (BytesToBits l)).
+ by rewrite size_chunk // size_BytesToBits; smt(leq_div2r mulzK).
rewrite (nth_map []) 1:/#; congr.
rewrite JWordList.nth_chunk // 1:size_BytesToBits //.
apply (eq_from_nth false).
+ by rewrite size_mkseq size_take 1:/# size_drop 1:/# size_BytesToBits /#.
move=> j; rewrite size_take 1:/# size_drop 1:/# size_BytesToBits => hj.
have hj' : 0 <= j < d by smt().
rewrite nth_take 1,2:/# nth_drop 1,2:/# nth_mkseq //=.
by apply nth_bits; smt().
qed.

(* value n of ByteDecode_12, from the byte sequence f                         *)
op dc12 (f : int -> W8.t) (n : int) : int =
  if n %% 2 = 0
  then to_uint (f (3 * (n %/ 2))) + 256 * (to_uint (f (3 * (n %/ 2) + 1)) %% 16)
  else to_uint (f (3 * (n %/ 2) + 1)) %/ 16 + 16 * to_uint (f (3 * (n %/ 2) + 2)).

lemma dec12_nth (l : W8.t list) (n : int) :
  0 <= n => 12 * n + 12 <= 8 * size l => nth 0 (ByteDecode 12 l) n = dc12 (nth W8.zero l) n.
proof.
move=> hn hs; rewrite dec_nth // /dc12.
case: (n %% 2 = 0) => hp.
+ rewrite (bs_cat _ 8 4) //=.
  have ->: mkseq (fun j => (nth W8.zero l ((12 * n + j) %/ 8)).[(12 * n + j) %% 8]) 8
           = W8.bits (nth W8.zero l (3 * (n %/ 2))) 0 8.
  + rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
    by congr; [congr |]; smt().
  have ->: mkseq (fun i => (nth W8.zero l ((12 * n + (8 + i)) %/ 8)).[(12 * n + (8 + i)) %% 8]) 4
           = W8.bits (nth W8.zero l (3 * (n %/ 2) + 1)) 0 4.
  + rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
    by congr; [congr |]; smt().
  have /= h := W8.to_uint_cmp (nth W8.zero l (3 * (n %/ 2))).
  by rewrite !W8.bits_divmod //= (pmod_small _ 256).
rewrite (bs_cat _ 4 8) //=.
have ->: mkseq (fun j => (nth W8.zero l ((12 * n + j) %/ 8)).[(12 * n + j) %% 8]) 4
         = W8.bits (nth W8.zero l (3 * (n %/ 2) + 1)) 4 4.
+ rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
  by congr; [congr |]; smt().
have ->: mkseq (fun i => (nth W8.zero l ((12 * n + (4 + i)) %/ 8)).[(12 * n + (4 + i)) %% 8]) 8
         = W8.bits (nth W8.zero l (3 * (n %/ 2) + 2)) 0 8.
+ rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
  by congr; [congr |]; smt().
rewrite !W8.bits_divmod //=.
have /= h1 := W8.to_uint_cmp (nth W8.zero l (3 * (n %/ 2) + 1)).
have /= h2 := W8.to_uint_cmp (nth W8.zero l (3 * (n %/ 2) + 2)).
by rewrite (pmod_small _ 256) // (pmod_small _ 16) 1:/#.
qed.

lemma dec1_nth (l : W8.t list) (n : int) :
  0 <= n < 8 * size l =>
  nth 0 (ByteDecode 1 l) n = b2i (nth W8.zero l (n %/ 8)).[n %% 8].
proof.
move=> hn; rewrite dec_nth // 1,2:/#.
by rewrite (mkseqS _ 0) // mkseq0 /= bs2int_cons bs2int_nil.
qed.

op bytes384 (m : global_mem_t) (p : int) : W8.t Array384.t = Array384.init (bat m p).
op bytes32 (m : global_mem_t) (p : int) : W8.t Array32.t = Array32.init (bat m p).

lemma decode12E m p n : 0 <= n < 256 => (decode12 (bytes384 m p)).[n] = dc12 (bat m p) n.
proof.
move=> hn; rewrite /decode12 Array256.get_of_list // dec12_nth 1:/#.
+ by rewrite Array384.size_to_list /#.
have e: forall i, 0 <= i < 384 => nth W8.zero (Array384.to_list (bytes384 m p)) i = bat m p i.
+ by move=> i hi; rewrite /to_list nth_mkseq //= Array384.initiE.
by rewrite /dc12 !e /#.
qed.

lemma decode1E m p n :
  0 <= n < 256 => (decode1 (bytes32 m p)).[n] = b2i (bat m p (n %/ 8)).[n %% 8].
proof.
move=> hn; rewrite /decode1 Array256.get_of_list // dec1_nth.
+ by rewrite Array32.size_to_list /#.
by rewrite /to_list nth_mkseq 1:/# /= Array32.initiE 1:/#.
qed.

lemma dc12_bnd f n : 0 <= dc12 f n < 4096.
proof.
have h: forall i, 0 <= to_uint (f i) < 256 by move=> i; have /= := W8.to_uint_cmp (f i).
have h0 := h (3 * (n %/ 2)); have h1 := h (3 * (n %/ 2) + 1); have h2 := h (3 * (n %/ 2) + 2).
by rewrite /dc12 /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Word operations on integers in range                                       *)

(* the two conditional corrections: the representative in [0, q)             *)
lemma canon_of (x : int) :
  -3329 <= x < 6658 =>
  let t = u_sub (u_add (W64.of_int x)
                       (u_and (u_sar (W64.of_int x) (W64.of_int 63)) (W64.of_int 3329)))
                (W64.of_int 3329) in
  u_add t (u_and (u_sar t (W64.of_int 63)) (W64.of_int 3329)) = W64.of_int (x %% 3329).
proof.
move=> hx /=; rewrite and_mask 1:/# /u_add /u_sub -W64.of_intD -W64.of_intN -W64.of_intD.
rewrite and_mask 1:/# -W64.of_intD; congr.
by smt().
qed.

lemma canon1_of (x : int) :
  -3329 <= x < 3329 =>
  u_add (W64.of_int x) (u_and (u_sar (W64.of_int x) (W64.of_int 63)) (W64.of_int 3329))
  = W64.of_int (x %% 3329).
proof. by move=> hx; rewrite and_mask 1:/# /u_add -W64.of_intD; congr; smt(). qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_tobytes = ByteEncode_12 of the representatives in [0, q)        *)

op rep (A : wpoly) (n : int) : int = W32.to_sint A.[n] %% 3329.

op tby (A : wpoly) (n : int) : W8.t =
  if n %% 3 = 0 then W8.of_int (rep A (2 * (n %/ 3)))
  else if n %% 3 = 1
  then W8.of_int (rep A (2 * (n %/ 3)) %/ 256 + rep A (2 * (n %/ 3) + 1) * 16)
  else W8.of_int (rep A (2 * (n %/ 3) + 1) %/ 16).

lemma pack12 (x y : int) :
  0 <= x < 4096 => 0 <= y < 4096 =>
     x %% 256 + 256 * ((x %/ 256 + y * 16) %% 256 %% 16) = x
  /\ (x %/ 256 + y * 16) %% 256 %/ 16 + 16 * (y %/ 16 %% 256) = y.
proof.
move=> hx hy.
have e: (x %/ 256 + y * 16) %% 256 = x %/ 256 + (y %% 16) * 16 by smt().
by rewrite e; smt().
qed.

lemma tby_dec (A : wpoly) (f : int -> W8.t) (n : int) :
  0 <= n < 256 => (forall j, 0 <= j < 384 => f j = tby A j) => dc12 f n = rep A n.
proof.
move=> hn hf; rewrite /dc12.
have hr: forall k, 0 <= rep A k < 3329 by move=> k; rewrite /rep; smt().
have h0 := hr (2 * (n %/ 2)); have h1 := hr (2 * (n %/ 2) + 1).
have e0: to_uint (f (3 * (n %/ 2))) = rep A (2 * (n %/ 2)) %% 256.
+ rewrite hf 1:/# /tby ifT 1:/# W8.of_uintK /=.
  by have ->: 3 * (n %/ 2) %/ 3 = n %/ 2 by smt().
have e1: to_uint (f (3 * (n %/ 2) + 1))
         = (rep A (2 * (n %/ 2)) %/ 256 + rep A (2 * (n %/ 2) + 1) * 16) %% 256.
+ rewrite hf 1:/# /tby ifF 1:/# ifT 1:/# W8.of_uintK /=.
  by have ->: (3 * (n %/ 2) + 1) %/ 3 = n %/ 2 by smt().
have e2: to_uint (f (3 * (n %/ 2) + 2)) = (rep A (2 * (n %/ 2) + 1) %/ 16) %% 256.
+ rewrite hf 1:/# /tby ifF 1:/# ifF 1:/# W8.of_uintK /=.
  by have ->: (3 * (n %/ 2) + 2) %/ 3 = n %/ 2 by smt().
have [p0 p1] := pack12 (rep A (2 * (n %/ 2))) (rep A (2 * (n %/ 2) + 1)) _ _; 1,2: smt().
rewrite e0 e1 e2; case: (n %% 2 = 0) => hp.
+ by rewrite p0; congr; smt().
by rewrite p1; congr; smt().
qed.

lemma toipolyE (A : wpoly) (n : int) : 0 <= n < 256 => (toipoly (liftw A)).[n] = rep A n.
proof. by move=> hn; rewrite /toipoly Array256.mapiE //= liftwE // incoeffK qE. qed.

lemma tby_enc (A : wpoly) (m : global_mem_t) (p : int) :
  (forall j, 0 <= j < 384 => bat m p j = tby A j) =>
  bytes384 m p = encode12 (toipoly (liftw A)).
proof.
move=> h; have ->: toipoly (liftw A) = decode12 (bytes384 m p); last by rewrite sem_decode12K.
apply Array256.tP => n hn; rewrite toipolyE // decode12E //.
by rewrite (tby_dec A).
qed.

op [opaque] tbinv (r a : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r 384 /\ disjN r 384 a 1024
  /\ (forall j, 0 <= j < 3 * n => bat m r j = tby (coefs_at m0 a) j).

lemma tbinv0 r a m0 : disjN r 384 a 1024 => tbinv r a m0 m0 0.
proof. by move=> hd; rewrite /tbinv /frameN hd /=; smt(). qed.

lemma tbinv_rd r a m0 m n j :
  tbinv r a m0 m n => 0 <= j < 256 => loadW32 m (a + 4 * j) = (coefs_at m0 a).[j].
proof.
by rewrite /tbinv => [#] hf hd _ hj; rewrite coefs_load // (coefs_frameN _ _ _ _ _ hf).
qed.

lemma tbinvS r a m0 m n :
  tbinv r a m0 m n => 0 <= n < 128 =>
  let A = coefs_at m0 a in
  tbinv r a m0
    (storeW8 (storeW8 (storeW8 m (r + 3 * n) (W8.of_int (rep A (2 * n))))
                      (r + (3 * n + 1)) (W8.of_int (rep A (2 * n) %/ 256 + rep A (2 * n + 1) * 16)))
             (r + (3 * n + 2)) (W8.of_int (rep A (2 * n + 1) %/ 16))) (n + 1).
proof.
rewrite /tbinv => [#] hf hd h hn /=; do! split => //.
+ by do 3! (apply frameN_store8; last by smt()).
move=> j hj; rewrite !bat_store.
case: (j = 3 * n + 2) => [->> | h2].
+ by rewrite /tby ifF 1:/# ifF 1:/#; congr; congr; congr; smt().
case: (j = 3 * n + 1) => [->> | h1].
+ rewrite /tby ifF 1:/# ifT 1:/#.
  by have ->: (3 * n + 1) %/ 3 = n by smt().
case: (j = 3 * n) => [->> | h0].
+ rewrite /tby ifT 1:/#.
  by have ->: 3 * n %/ 3 = n by smt().
by apply h; smt().
qed.

lemma tbinv_end r a m0 m :
  tbinv r a m0 m 128 =>
  bytes384 m r = encode12 (toipoly (liftw (coefs_at m0 a))) /\ frameN m0 m r 384.
proof. by rewrite /tbinv => [#] hf _ h; split => //; apply tby_enc. qed.

op rng2q (A : wpoly) = forall j, 0 <= j < 256 => -3329 <= W32.to_sint A.[j] < 6658.

hoare poly_tobytes_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_tobytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 384 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 384 (to_uint _a) 1024 /\ rng2q (coefs_at _m (to_uint _a))
    ==>
    bytes384 Glob.mem (to_uint _r) = encode12 (toipoly (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 384 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 384 <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rng2q (coefs_at _m (to_uint _a)) /\ 0 <= to_uint v_i <= 128 /\
       tbinv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hq hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 128 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have e2: to_uint (u_mul (W64.of_int 2) v_i{hr}) = 2 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e21: to_uint (u_add (u_mul (W64.of_int 2) v_i{hr}) W64.one) = 2 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e2; smt().
  have e3: to_uint (u_mul (W64.of_int 3) v_i{hr}) = 3 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e31: to_uint (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) = 3 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e3; smt().
  have e32: to_uint (u_add (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) W64.one)
            = 3 * to_uint v_i{hr} + 2.
  + by rewrite uaddc // e31; smt().
  rewrite !addr32 ?e2 ?e21 1..4:/# !(tbinv_rd _ _ _ _ _ _ hinv) 1,2:/#.
  have q0 := hq (2 * to_uint v_i{hr}) _; 1: smt().
  have q1 := hq (2 * to_uint v_i{hr} + 1) _; 1: smt().
  rewrite /u_sext32 !canon_of //.
  rewrite sar_of //= 1:/# sar_of //= 1:/# (shl_of _ 4) //= (or_of _ _ 4) //= 1:/#.
  rewrite !trunc8_and 1..3:/# !addr8 ?e3 ?e31 ?e32 1..3:/# ei.
  split; first by smt().
  split; first by smt().
  by apply (tbinvS _ _ _ _ _ hinv); smt().
auto => /> &hr hsafe hr ha hd hq; split; first by apply tbinv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 128 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e; apply tbinv_end.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_frombytes = ByteDecode_12, without reduction modulo q           *)

op [opaque] fbinv (r a : int) (m0 m : global_mem_t) (n : int) =
     frame32 m0 m r /\ disjN r 1024 a 384
  /\ (forall j, 0 <= j < 2 * n => (coefs_at m r).[j] = W32.of_int (dc12 (bat m0 a) j)).

lemma fbinv0 r a m0 : disjN r 1024 a 384 => fbinv r a m0 m0 0.
proof. by move=> hd; rewrite /fbinv /frame32 hd /=; smt(). qed.

lemma fbinv_rd r a m0 m n j :
  fbinv r a m0 m n => 0 <= j < 384 => loadW8 m (a + j) = bat m0 a j.
proof. by rewrite /fbinv => [#] hf hd _ hj; rewrite /bat /loadW8 hf //; smt(). qed.

lemma fbinvS r a m0 m n :
  fbinv r a m0 m n => 0 <= n < 128 =>
  let x = fun i => to_uint (bat m0 a (3 * n + i)) in
  fbinv r a m0
    (storeW32 (storeW32 m (r + 4 * (2 * n)) (W32.of_int (x 0 + 256 * (x 1 %% 16))))
              (r + 4 * (2 * n + 1)) (W32.of_int (x 1 %/ 16 + 16 * x 2))) (n + 1).
proof.
rewrite /fbinv => [#] hf hd h hn /=; do! split => //.
+ by do 2! (apply frame32_store; last by smt()).
move=> j hj; rewrite !coefs_store 1,2:/# !Array256.get_setE 1,2:/#.
case: (j = 2 * n + 1) => [->> | h1].
+ rewrite /dc12 ifF 1:/#.
  by have ->: (2 * n + 1) %/ 2 = n by smt().
case: (j = 2 * n) => [->> | h0].
+ rewrite /dc12 ifT 1:/#.
  by have ->: 2 * n %/ 2 = n by smt().
by apply h; smt().
qed.

lemma fbinv_end r a m0 m :
  fbinv r a m0 m 128 =>
  coefs_at m r = Array256.map W32.of_int (decode12 (bytes384 m0 a)) /\ frame32 m0 m r.
proof.
rewrite /fbinv => [#] hf _ h; split => //; apply Array256.tP => j hj.
by rewrite Array256.mapiE //= decode12E // h.
qed.

lemma pack_lo (x0 x1 : int) :
  0 <= x0 < 256 => 0 <= x1 < 256 =>
  u_and (u_or (W64.of_int x0) (u_shl (W64.of_int x1) (W64.of_int 8))) (W64.of_int 4095)
  = W64.of_int (x0 + 256 * (x1 %% 16)).
proof.
move=> h0 h1; rewrite shl_of // or_of //.
have /= -> := and_of (x0 + x1 * 256) 12 _ _ => //; first by smt().
by congr; smt().
qed.

lemma pack_hi (x1 x2 : int) :
  0 <= x1 < 256 => 0 <= x2 < 256 =>
  u_and (u_or (u_shr (W64.of_int x1) (W64.of_int 4)) (u_shl (W64.of_int x2) (W64.of_int 4)))
        (W64.of_int 4095)
  = W64.of_int (x1 %/ 16 + 16 * x2).
proof.
move=> h1 h2; rewrite shr_of //= 1:/# shl_of //= (or_of _ _ 4) //= 1:/#.
have /= -> := and_of (x1 %/ 16 + x2 * 16) 12 _ _ => //; first by smt().
by congr; smt().
qed.

hoare poly_frombytes_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_frombytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 384 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 384
    ==>
    coefs_at Glob.mem (to_uint _r)
      = Array256.map W32.of_int (decode12 (bytes384 _m (to_uint _a))) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _a + 384 <= 18446744073709551616 /\
       0 <= to_uint v_i <= 128 /\
       fbinv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 128 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have e2: to_uint (u_mul (W64.of_int 2) v_i{hr}) = 2 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e21: to_uint (u_add (u_mul (W64.of_int 2) v_i{hr}) W64.one) = 2 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e2; smt().
  have e3: to_uint (u_mul (W64.of_int 3) v_i{hr}) = 3 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e31: to_uint (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) = 3 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e3; smt().
  have e32: to_uint (u_add (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) W64.one)
            = 3 * to_uint v_i{hr} + 2.
  + by rewrite uaddc // e31; smt().
  rewrite !addr32 ?e2 ?e21 1..4:/# !addr8 ?e3 ?e31 ?e32 1..3:/# ei.
  rewrite !(fbinv_rd _ _ _ _ _ _ hinv) 1..3:/#.
  have [z0 b0] := zext8_of (bat _m (to_uint _a) (3 * to_uint v_i{hr})).
  have [z1 b1] := zext8_of (bat _m (to_uint _a) (3 * to_uint v_i{hr} + 1)).
  have [z2 b2] := zext8_of (bat _m (to_uint _a) (3 * to_uint v_i{hr} + 2)).
  rewrite z0 z1 z2 pack_lo // pack_hi // !trunc_of.
  split; first by smt().
  split; first by smt().
  by apply (fbinvS _ _ _ _ _ hinv); smt().
auto => /> &hr hsafe hr ha hd; split; first by apply fbinv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 128 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e; apply fbinv_end.
qed.

(* the coefficients as integers and as elements of Z_q                       *)
lemma dec_coefs (C : wpoly) (b : W8.t Array384.t) :
  C = Array256.map W32.of_int (decode12 b) =>
     (forall j, 0 <= j < 256 => W32.to_sint C.[j] = (decode12 b).[j] /\ 0 <= W32.to_sint C.[j] < 4096)
  /\ liftw C = ofipoly (decode12 b).
proof.
move=> ->.
have h: forall j, 0 <= j < 256 => W32.to_sint (W32.of_int (decode12 b).[j]) = (decode12 b).[j]
                                 /\ 0 <= (decode12 b).[j] < 4096.
+ move=> j hj; have hb: 0 <= (decode12 b).[j] < 4096.
  + rewrite /decode12 Array256.get_of_list // dec12_nth 1:/#.
    + by rewrite Array384.size_to_list /#.
    by apply dc12_bnd.
  split => //; rewrite W32.of_sintK /W32.smod /=.
  by rewrite (pmod_small _ 4294967296) 1:/# ifF 1:/#.
split => [j hj | ]; first by rewrite Array256.mapiE //=; smt().
apply Array256.tP => j hj.
by rewrite liftwE // /ofipoly !Array256.mapiE //=; have [-> _] := h j hj.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_frommsg = Decompress_1 (ByteDecode_1 msg)                       *)

op mbit (f : int -> W8.t) (n : int) : bool = (f (n %/ 8)).[n %% 8].

op [opaque] fminv (r a : int) (m0 m : global_mem_t) (n : int) =
     frame32 m0 m r /\ disjN r 1024 a 32
  /\ (forall j, 0 <= j < n =>
        (coefs_at m r).[j] = W32.of_int (if mbit (bat m0 a) j then 1665 else 0)).

lemma fminv0 r a m0 : disjN r 1024 a 32 => fminv r a m0 m0 0.
proof. by move=> hd; rewrite /fminv /frame32 hd /=; smt(). qed.

lemma fminv_rd r a m0 m n j :
  fminv r a m0 m n => 0 <= j < 32 => loadW8 m (a + j) = bat m0 a j.
proof. by rewrite /fminv => [#] hf hd _ hj; rewrite /bat /loadW8 hf //; smt(). qed.

lemma fminvS r a m0 m i j :
  fminv r a m0 m (8 * i + j) => 0 <= i < 32 => 0 <= j < 8 =>
  fminv r a m0 (storeW32 m (r + 4 * (8 * i + j))
                  (W32.of_int (if (bat m0 a i).[j] then 1665 else 0))) (8 * i + (j + 1)).
proof.
rewrite /fminv => [#] hf hd h hi hj; do! split => //.
+ by apply frame32_store; last by smt().
move=> l hl; rewrite coefs_store 1:/# Array256.get_setE 1:/#.
case: (l = 8 * i + j) => [->> | hne]; last by apply h; smt().
rewrite /mbit; have ->: (8 * i + j) %/ 8 = i by smt().
by have ->: (8 * i + j) %% 8 = j by smt().
qed.

lemma fminv_end r a m0 m :
  fminv r a m0 m 256 =>
     liftw (coefs_at m r) = decompress_poly 1 (decode1 (bytes32 m0 a))
  /\ (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at m r).[j] <= 1665)
  /\ frame32 m0 m r.
proof.
rewrite /fminv => [#] hf _ h; do! split => //; last first.
+ by move=> j hj; rewrite h //; case: (mbit (bat m0 a) j) => _; rewrite W32.of_sintK /W32.smod.
apply Array256.tP => j hj.
rewrite liftwE // h // /decompress_poly Array256.mapiE //= decode1E // -/(mbit (bat m0 a) j).
have := b_encode_sem (mbit (bat m0 a) j); rewrite /b_encode /b2i => <-.
by case: (mbit (bat m0 a) j) => _; rewrite W32.of_sintK /W32.smod //= /trueval qE.
qed.

lemma msg_mask (w : W8.t) (j : W64.t) :
  to_uint j < 8 =>
  u_trunc32 (u_and (u_sub W64.zero (u_and (u_shr (u_zext8 w) j) W64.one)) (W64.of_int 1665))
  = W32.of_int (if w.[to_uint j] then 1665 else 0).
proof.
move=> hj; have h0 := W64.to_uint_cmp j; have [-> hb] := zext8_of w.
rewrite -{1}(W64.to_uintK j) shr_of 1,2:/#.
have hr: 0 <= to_uint w %/ 2 ^ to_uint j < 18446744073709551616 by smt(expr_gt0 divz_ge0 leq_div).
have /= -> := and_of (to_uint w %/ 2 ^ to_uint j) 1 hr _ => //.
rewrite -W8.b2i_get 1:/#; case: (w.[to_uint j]) => _ //=.
+ have ->: u_sub W64.zero W64.one = W64.onew by rewrite /u_sub -W64.minus_one; ring.
  by rewrite /u_and W64.and1w trunc_of.
qed.

hoare poly_frommsg_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_frommsg :
    v_r = _r /\ v_msg = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 32
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = decompress_poly 1 (decode1 (bytes32 _m (to_uint _a))) /\
    (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j] <= 1665) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_msg = _a /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _a + 32 <= 18446744073709551616 /\
       0 <= to_uint v_i <= 32 /\
       fminv (to_uint _r) (to_uint _a) _m Glob.mem (8 * to_uint v_i)).
- wp; while (v_r = _r /\ v_msg = _a /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _a + 32 <= 18446744073709551616 /\
       0 <= to_uint v_i < 32 /\ 0 <= to_uint v_j <= 8 /\
       v_byte = u_zext8 (bat _m (to_uint _a) (to_uint v_i)) /\
       fminv (to_uint _r) (to_uint _a) _m Glob.mem (8 * to_uint v_i + to_uint v_j)).
  + auto => /> &hr hsafe hr ha hi0 hi1 hj0 hj1 hinv hlt.
    have hj: to_uint v_j{hr} < 8 by move: hlt; rewrite ltc //; smt().
    have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
    have ex := idx8 v_i{hr} v_j{hr} hi1 hj.
    rewrite addr32 ?ex 1,2:/# ej msg_mask //.
    split; first by smt().
    split; first by smt().
    by apply (fminvS _ _ _ _ _ _ hinv); smt().
  auto => /> &hr hsafe hr ha hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 32 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  rewrite addr8 1:/# (fminv_rd _ _ _ _ _ _ hinv) 1:/#.
  split; first by smt().
  move=> mem safe j hn hsf _ hj0 hj1 _ hinv'.
  have ej: to_uint j = 8 by move: hn; rewrite ltc //; smt().
  rewrite ei; split; first by smt().
  by have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + to_uint j by smt().
auto => /> &hr hsafe hr ha hd; split; first by apply fminv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 32 by move: hn; rewrite ltc //; smt().
move: hinv; rewrite e /= => /fminv_end [-> [h hf]].
by split => //; split => // j h0 h1; have := h j _; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_tomsg = ByteEncode_1 (Compress_1 a)                             *)

op cbit (A : wpoly) (n : int) : bool = Compress 1 (incoeff (W32.to_sint A.[n])) = 1.

lemma cbitE (A : wpoly) (n : int) : Compress 1 (incoeff (W32.to_sint A.[n])) = b2i (cbit A n).
proof.
rewrite /cbit b_decode_sem.
by case: (b_decode (incoeff (W32.to_sint A.[n]))).
qed.

op mby (A : wpoly) (n : int) : W8.t = W8.init (fun b => cbit A (8 * n + b)).

op [opaque] tminv (r a : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r 32 /\ disjN r 32 a 1024
  /\ (forall j, 0 <= j < n => bat m r j = mby (coefs_at m0 a) j).

lemma tminv0 r a m0 : disjN r 32 a 1024 => tminv r a m0 m0 0.
proof. by move=> hd; rewrite /tminv /frameN hd /=; smt(). qed.

lemma tminv_rd r a m0 m n j :
  tminv r a m0 m n => 0 <= j < 256 => loadW32 m (a + 4 * j) = (coefs_at m0 a).[j].
proof.
by rewrite /tminv => [#] hf hd _ hj; rewrite coefs_load // (coefs_frameN _ _ _ _ _ hf).
qed.

lemma tminvS r a m0 m n :
  tminv r a m0 m n => 0 <= n < 32 =>
  tminv r a m0 (storeW8 m (r + n) (mby (coefs_at m0 a) n)) (n + 1).
proof.
rewrite /tminv => [#] hf hd h hn; do! split => //.
+ by apply frameN_store8; last by smt().
by move=> j hj; rewrite bat_store; case: (j = n) => [->> // | hne]; apply h; smt().
qed.

lemma tminv_end r a m0 m :
  tminv r a m0 m 32 =>
  bytes32 m r = encode1 (compress_poly 1 (liftw (coefs_at m0 a))) /\ frameN m0 m r 32.
proof.
rewrite /tminv => [#] hf _ h; split => //.
have ->: compress_poly 1 (liftw (coefs_at m0 a)) = decode1 (bytes32 m r); last by rewrite sem_decode1K.
apply Array256.tP => n hn.
rewrite decode1E // h 1:/# /mby W8.initiE 1:/# /= /compress_poly Array256.mapiE //= liftwE // cbitE.
by congr; congr; smt().
qed.

(* the accumulator after j coefficients of byte i                            *)
op acc_ok (A : wpoly) (acc : W64.t) (i j : int) =
  forall b, acc.[b] = (0 <= b < j /\ cbit A (8 * i + b)).

lemma acc0 A i : acc_ok A W64.zero i 0.
proof. by move=> b; rewrite W64.zerowE /#. qed.

lemma accS A acc i j (J : W64.t) :
  acc_ok A acc i j => 0 <= j < 8 => to_uint J = j =>
  acc_ok A (u_or acc (u_shl (W64.of_int (b2i (cbit A (8 * i + j)))) J)) i (j + 1).
proof.
move=> h hj hJ b; rewrite /u_or /u_shl hJ pmod_small 1:/# W64.orwE W64.shlwE h.
case: (cbit A (8 * i + j)) => hc; rewrite /b2i /=.
+ rewrite W64.nth_one; case: (b = j) => [->> | hne]; first by rewrite hc /#.
  by smt().
by case: (b = j) => [->> | hne]; smt().
qed.

lemma acc_byte A acc i : acc_ok A acc i 8 => u_trunc8 acc = mby A i.
proof.
move=> h; apply W8.wordP => b hb; rewrite /u_trunc8 /mby W8.initiE //= W8.of_intwE hb /=.
rewrite /W8.int_bit modz_pow2_div 1:/# modz_dvd.
+ by have /= := dvdz_exp2l 2 1 (8 - b); apply => /#.
by have := h b; rewrite W64.get_to_uint; smt().
qed.

lemma cmp_step (w : W32.t) :
  -3329 <= W32.to_sint w < 3329 =>
  let t = u_add (u_sext32 w)
                (u_and (u_sar (u_sext32 w) (W64.of_int 63)) (W64.of_int 3329)) in
  u_and (u_shr (u_mul (u_add (u_shl t W64.one) (W64.of_int 1665)) (W64.of_int 80635))
               (W64.of_int 28)) W64.one
  = W64.of_int (Compress 1 (incoeff (W32.to_sint w))).
proof.
move=> hw /=; rewrite /u_sext32 canon1_of //.
pose x := W32.to_sint w %% 3329.
have hx: 0 <= x < 3329 by rewrite /x /#.
have /= -> := shl_of x 1 _ => //.
rewrite /u_add -W64.of_intD /u_mul W64.of_intM' shr_of //= 1:/#.
have /= -> := and_of ((x * 2 + 1665) * 80635 %/ 268435456) 1 _ _ => //; first by smt().
by rewrite -compress_alt_compress // /compress_alt incoeffK qE /= -/x.
qed.

op rngq (A : wpoly) = forall j, 0 <= j < 256 => -3329 <= W32.to_sint A.[j] < 3329.

hoare poly_tomsg_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_tomsg :
    v_msg = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 32 (to_uint _a) 1024 /\ rngq (coefs_at _m (to_uint _a))
    ==>
    bytes32 Glob.mem (to_uint _r)
      = encode1 (compress_poly 1 (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 32 /\ UGhost.safe.
proof.
proc.
while (v_msg = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 32 <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rngq (coefs_at _m (to_uint _a)) /\ 0 <= to_uint v_i <= 32 /\
       tminv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
- wp; while (v_msg = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 32 <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rngq (coefs_at _m (to_uint _a)) /\ 0 <= to_uint v_i < 32 /\ 0 <= to_uint v_j <= 8 /\
       tminv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i) /\
       acc_ok (coefs_at _m (to_uint _a)) v_acc (to_uint v_i) (to_uint v_j)).
  + auto => /> &hr hsafe hr ha hq hi0 hi1 hj0 hj1 hinv hacc hlt.
    have hj: to_uint v_j{hr} < 8 by move: hlt; rewrite ltc //; smt().
    have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
    have ex := idx8 v_i{hr} v_j{hr} hi1 hj.
    rewrite addr32 ?ex 1,2:/# (tminv_rd _ _ _ _ _ _ hinv) 1:/# ej.
    rewrite cmp_step; first by apply hq; smt().
    rewrite cbitE; split; first by smt().
    split; first by smt().
    by apply accS => //; smt().
  auto => /> &hr hsafe hr ha hq hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 32 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  split; first by split => //; apply acc0.
  move=> safe acc j hn hsf _ hj0 hj1 hacc.
  have ej: to_uint j = 8 by move: hn; rewrite ltc //; smt().
  move: hacc; rewrite ej => hacc.
  rewrite addr8 1:/# ei (acc_byte _ _ _ hacc); split; first by smt().
  by apply tminvS.
auto => /> &hr hsafe hr ha hd hq; split; first by apply tminv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 32 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e; apply tminv_end.
qed.

(* ------------------------------------------------------------------------- *)
(* Termination                                                                *)

lemma poly_tobytes_ll : islossless UMlkem.f_mlkem_poly_tobytes.
proof.
proc; while (0 <= to_uint v_i <= 128) (128 - to_uint v_i).
+ by move=> z; auto => /> &hr h0 h1 hlt; have := step_ok v_i{hr} 128 _ _ hlt; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

lemma poly_frombytes_ll : islossless UMlkem.f_mlkem_poly_frombytes.
proof.
proc; while (0 <= to_uint v_i <= 128) (128 - to_uint v_i).
+ by move=> z; auto => /> &hr h0 h1 hlt; have := step_ok v_i{hr} 128 _ _ hlt; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

lemma poly_frommsg_ll : islossless UMlkem.f_mlkem_poly_frommsg.
proof.
proc; while (0 <= to_uint v_i <= 32) (32 - to_uint v_i).
+ move=> z; wp; while (0 <= to_uint v_j <= 8) (8 - to_uint v_j).
  + by move=> z'; auto => /> &hr h0 h1 hlt; have := step_ok v_j{hr} 8 _ _ hlt; smt().
  auto => /> &hr h0 h1 hlt; have h := step_ok v_i{hr} 32 _ _ hlt; 1,2: smt().
  move=> j; split; last by smt().
  by move=> hj0 hj1 hn; rewrite ltc //; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

lemma poly_tomsg_ll : islossless UMlkem.f_mlkem_poly_tomsg.
proof.
proc; while (0 <= to_uint v_i <= 32) (32 - to_uint v_i).
+ move=> z; wp; while (0 <= to_uint v_j <= 8) (8 - to_uint v_j).
  + by move=> z'; auto => /> &hr h0 h1 hlt; have := step_ok v_j{hr} 8 _ _ hlt; smt().
  auto => /> &hr h0 h1 hlt; have h := step_ok v_i{hr} 32 _ _ hlt; 1,2: smt().
  move=> j; split; last by smt().
  by move=> hj0 hj1 hn; rewrite ltc //; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Probability 1 versions                                                     *)

phoare poly_tobytes_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_tobytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 384 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 384 (to_uint _a) 1024 /\ rng2q (coefs_at _m (to_uint _a))
    ==>
    bytes384 Glob.mem (to_uint _r) = encode12 (toipoly (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 384 /\ UGhost.safe ] = 1%r.
proof. by conseq poly_tobytes_ll (poly_tobytes_h _r _a _m). qed.

phoare poly_frombytes_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_frombytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 384 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 384
    ==>
    (forall j, 0 <= j < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j]
       = (decode12 (bytes384 _m (to_uint _a))).[j]) /\
    liftw (coefs_at Glob.mem (to_uint _r)) = ofipoly (decode12 (bytes384 _m (to_uint _a))) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 4095 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof.
conseq poly_frombytes_ll (: _ ==> _) => //.
conseq (poly_frombytes_h _r _a _m) => />.
move=> &hr hsafe hr ha hd mem safe hc hf hs.
have [h hl] := dec_coefs _ _ hc; rewrite hl /=; split.
+ by move=> j h0 h1; have := h j _; smt().
by rewrite /cbnd => j hj; have := h j hj; smt().
qed.

phoare poly_frommsg_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_frommsg :
    v_r = _r /\ v_msg = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 32
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = decompress_poly 1 (decode1 (bytes32 _m (to_uint _a))) /\
    (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j] <= 1665) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_frommsg_ll (poly_frommsg_h _r _a _m). qed.

phoare poly_tomsg_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_tomsg :
    v_msg = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 32 (to_uint _a) 1024 /\ rngq (coefs_at _m (to_uint _a))
    ==>
    bytes32 Glob.mem (to_uint _r)
      = encode1 (compress_poly 1 (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 32 /\ UGhost.safe ] = 1%r.
proof. by conseq poly_tomsg_ll (poly_tomsg_h _r _a _m). qed.

(* outputs of the arithmetic functions meet the range conditions             *)
(* the encodings are inverse to each other on the values used above          *)
lemma dec12_enc12 (p : poly) : decode12 (encode12 (toipoly p)) = toipoly p.
proof.
have hp: forall j, 0 <= j < 256 => 0 <= (toipoly p).[j] < 2 ^ 12.
+ by move=> j hj; rewrite /toipoly Array256.mapiE //=; smt(rg_asint qE).
rewrite /encode12 /decode12 Array384.of_listK.
+ by rewrite (size_encode 1 12) // Array256.size_to_list.
rewrite -encodeK //.
+ by rewrite Array256.size_to_list.
+ by rewrite allP => x /mkseqP [j [hj ->]] /=; apply hp.
by apply Array256.to_listK.
qed.

lemma enc12_dec12 (p : poly) : ofipoly (decode12 (encode12 (toipoly p))) = p.
proof.
rewrite dec12_enc12.
by apply Array256.tP => j hj; rewrite /ofipoly /toipoly !Array256.mapiE //= asintK.
qed.

lemma msg_roundtrip (b : W8.t Array32.t) :
  encode1 (compress_poly 1 (decompress_poly 1 (decode1 b))) = b.
proof.
have ->: compress_poly 1 (decompress_poly 1 (decode1 b)) = decode1 b; last by rewrite sem_decode1K.
apply Array256.tP => j hj; rewrite /compress_poly /decompress_poly !Array256.mapiE //=.
have := decode1_bnd b j hj; pose x := (decode1 b).[j]; move=> hx.
have e: x = if x = 1 then 1 else 0 by smt().
rewrite {1}e -b_encode_sem b_decode_sem /b_decode /b_encode.
by case: (x = 1) => h; smt(trueval_int falseval_int qE).
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_polyvec_tobytes, mlkem_polyvec_frombytes                             *)

lemma bytes_frameN m0 m p n x :
  frameN m0 m p n => disjN p n x 384 => bytes384 m x = bytes384 m0 x.
proof.
move=> hf hd; apply Array384.tP => i hi.
by rewrite /bytes384 !Array384.initiE //= /bat /loadW8 hf //; smt().
qed.

(* pointer to block i of 384 bytes, as computed by the code: r + 384 i        *)
lemma lea_block (v i : W64.t) (k : int) :
  to_uint v + 384 * k <= 18446744073709551616 => 0 <= to_uint i < k =>
     to_uint (u_mul (W64.of_int 384) i) = 384 * to_uint i
  /\ to_uint (u_lea8 v (u_mul (W64.of_int 384) i)) = to_uint v + 384 * to_uint i.
proof.
move=> hv hi; have h0 := W64.to_uint_cmp v.
have e: to_uint (u_mul (W64.of_int 384) i) = 384 * to_uint i by rewrite mulc //; smt().
by split => //; rewrite /u_lea8 W64.to_uintD_small e //=; smt().
qed.

op [opaque] vtinv (r a k : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r (384 * k) /\ disjN r (384 * k) a (1024 * k)
  /\ (forall j, 0 <= j < n =>
        bytes384 m (r + 384 * j) = encode12 (toipoly (liftw (vec_at m0 a j)))).

lemma vtinv0 r a k m0 : disjN r (384 * k) a (1024 * k) => vtinv r a k m0 m0 0.
proof. by move=> hd; rewrite /vtinv /frameN hd /=; smt(). qed.

lemma vtinv_rd r a k m0 m n :
  vtinv r a k m0 m n => 0 <= n < k => coefs_at m (a + 1024 * n) = vec_at m0 a n.
proof.
rewrite /vtinv => [#] hf hd _ hn.
by rewrite (coefs_frameN _ _ _ _ _ hf) //; smt().
qed.

lemma vtinvS r a k m0 m m' n :
  vtinv r a k m0 m n => 0 <= n < k =>
  bytes384 m' (r + 384 * n) = encode12 (toipoly (liftw (vec_at m0 a n))) =>
  frameN m m' (r + 384 * n) 384 => vtinv r a k m0 m' (n + 1).
proof.
rewrite /vtinv => [#] hf hd h hn he hf'; do! split => //.
+ by move=> x hx; rewrite hf' 1:/#; apply hf.
move=> j hj; case: (j = n) => [->> // | hne].
by rewrite (bytes_frameN _ _ _ _ _ hf') 1:/#; apply h; smt().
qed.

lemma vtinv_end r a k m0 m :
  vtinv r a k m0 m k =>
  (forall j, 0 <= j < k =>
     bytes384 m (r + 384 * j) = encode12 (toipoly (liftw (vec_at m0 a j)))) /\
  frameN m0 m r (384 * k).
proof. by rewrite /vtinv => [#] hf _ h; split. qed.

hoare polyvec_tobytes_h (_r _a _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_tobytes :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\
    to_uint _r + 384 * to_uint _k <= W64.modulus /\ to_uint _a + 1024 * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) (384 * to_uint _k) (to_uint _a) (1024 * to_uint _k) /\
    (forall j, 0 <= j < to_uint _k => rng2q (vec_at _m (to_uint _a) j))
    ==>
    (forall j, 0 <= j < to_uint _k =>
       bytes384 Glob.mem (to_uint _r + 384 * j)
       = encode12 (toipoly (liftw (vec_at _m (to_uint _a) j)))) /\
    frameN _m Glob.mem (to_uint _r) (384 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _r + 384 * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 1024 * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) (384 * to_uint _k) (to_uint _a) (1024 * to_uint _k) /\
       (forall j, 0 <= j < to_uint _k => rng2q (vec_at _m (to_uint _a) j)) /\
       0 <= to_uint v_i <= to_uint _k /\
       vtinv (to_uint _r) (to_uint _a) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_tobytes_h v_pb v_pp Glob.mem).
  auto => /> &hr hsafe hk hr ha hd hq hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [a1 a2] := lea_poly _a v_i{hr} (to_uint _k) ha _; 1: smt().
  have [r1 r2] := lea_block _r v_i{hr} (to_uint _k) hr _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vtinv_rd _ _ _ _ _ _ hinv _; 1: smt().
  rewrite a1 a2 r1 r2 ei hc.
  split; first by have := hq (to_uint v_i{hr}) _; smt().
  move=> _ _ _ _ _ _ _ _ mem safe he hf hs; split; first by smt().
  by apply (vtinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hr ha hd hq; split.
+ by split; [smt(W64.to_uint_cmp) | apply vtinv0].
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vtinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

op [opaque] vfinv (r a k : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r (1024 * k) /\ disjN r (1024 * k) a (384 * k)
  /\ (forall j, 0 <= j < n =>
        vec_at m r j = Array256.map W32.of_int (decode12 (bytes384 m0 (a + 384 * j)))).

lemma vfinv0 r a k m0 : disjN r (1024 * k) a (384 * k) => vfinv r a k m0 m0 0.
proof. by move=> hd; rewrite /vfinv /frameN hd /=; smt(). qed.

lemma vfinv_rd r a k m0 m n :
  vfinv r a k m0 m n => 0 <= n < k => bytes384 m (a + 384 * n) = bytes384 m0 (a + 384 * n).
proof.
rewrite /vfinv => [#] hf hd _ hn.
by rewrite (bytes_frameN _ _ _ _ _ hf) //; smt().
qed.

lemma vfinvS r a k m0 m m' n :
  vfinv r a k m0 m n => 0 <= n < k =>
  coefs_at m' (r + 1024 * n) = Array256.map W32.of_int (decode12 (bytes384 m0 (a + 384 * n))) =>
  frame32 m m' (r + 1024 * n) => vfinv r a k m0 m' (n + 1).
proof.
rewrite /vfinv => [#] hf hd h hn he hf'; do! split => //.
+ by move=> x hx; rewrite hf' 1:/#; apply hf.
move=> j hj; case: (j = n) => [->> // | hne].
by rewrite (vec_frame32 m m' r n k j) // 1,2:/#; apply h; smt().
qed.

lemma vfinv_end r a k m0 m :
  vfinv r a k m0 m k =>
  (forall j, 0 <= j < k =>
     vec_at m r j = Array256.map W32.of_int (decode12 (bytes384 m0 (a + 384 * j)))) /\
  frameN m0 m r (1024 * k).
proof. by rewrite /vfinv => [#] hf _ h; split. qed.

hoare polyvec_frombytes_h (_r _a _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_frombytes :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\
    to_uint _r + 1024 * to_uint _k <= W64.modulus /\ to_uint _a + 384 * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) (1024 * to_uint _k) (to_uint _a) (384 * to_uint _k)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _r) j
       = Array256.map W32.of_int (decode12 (bytes384 _m (to_uint _a + 384 * j)))) /\
    frameN _m Glob.mem (to_uint _r) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _r + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 384 * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) (1024 * to_uint _k) (to_uint _a) (384 * to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\
       vfinv (to_uint _r) (to_uint _a) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_frombytes_h v_pp v_pb Glob.mem).
  auto => /> &hr hsafe hk hr ha hd hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [r1 r2] := lea_poly _r v_i{hr} (to_uint _k) hr _; 1: smt().
  have [a1 a2] := lea_block _a v_i{hr} (to_uint _k) ha _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vfinv_rd _ _ _ _ _ _ hinv _; 1: smt().
  rewrite a1 a2 r1 r2 ei hc.
  split; first by smt().
  move=> _ _ _ _ _ _ _ mem safe he hf hs; split; first by smt().
  by apply (vfinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hr ha hd; split.
+ by split; [smt(W64.to_uint_cmp) | apply vfinv0].
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vfinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

lemma polyvec_tobytes_ll : islossless UMlkem.f_mlkem_polyvec_tobytes.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_tobytes_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_frombytes_ll : islossless UMlkem.f_mlkem_polyvec_frombytes.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_frombytes_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

(* p <- ByteDecode_12 a; b <- ByteEncode_12 p. The modulus check of FIPS 203,
   section 7.2, compares b with a.                                            *)
module UEnc = {
  proc recode (v_p v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_frombytes(v_p, v_a, v_k);
    UMlkem.f_mlkem_polyvec_tobytes(v_b, v_p, v_k);
  }
}.

lemma dec_rng2q (C : wpoly) (b : W8.t Array384.t) :
  C = Array256.map W32.of_int (decode12 b) => rng2q C.
proof. by move=> h j hj; have [c _] := dec_coefs _ _ h; have := c j hj; smt(). qed.

hoare recode_h (_p _a _b _k : W64.t) (_m : global_mem_t) :
  UEnc.recode :
    v_p = _p /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\
    to_uint _p + 1024 * to_uint _k <= W64.modulus /\
    to_uint _a + 384 * to_uint _k <= W64.modulus /\ to_uint _b + 384 * to_uint _k <= W64.modulus /\
    disjN (to_uint _p) (1024 * to_uint _k) (to_uint _a) (384 * to_uint _k) /\
    disjN (to_uint _b) (384 * to_uint _k) (to_uint _p) (1024 * to_uint _k)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       bytes384 Glob.mem (to_uint _b + 384 * j)
       = encode12 (toipoly (ofipoly (decode12 (bytes384 _m (to_uint _a + 384 * j)))))) /\
    (forall x, !(to_uint _p <= x < to_uint _p + 1024 * to_uint _k) =>
               !(to_uint _b <= x < to_uint _b + 384 * to_uint _k) => Glob.mem.[x] = _m.[x]) /\
    UGhost.safe.
proof.
proc.
ecall (polyvec_tobytes_h v_b v_p v_k Glob.mem).
ecall (polyvec_frombytes_h v_p v_a v_k Glob.mem).
auto => /> &hr hsafe hk hp ha hb hd1 hd2 mem safe h hf hs; split.
+ by move=> j h0 h1; apply (dec_rng2q _ _ (h j _)).
move=> _ mem' safe' h' hf' hs'; split.
+ move=> j h0 h1; rewrite h' //.
  by have [_ ->] := dec_coefs _ _ (h j _).
by move=> x hx1 hx2; rewrite hf' // hf.
qed.

lemma recode_ll : islossless UEnc.recode.
proof. by proc; call polyvec_tobytes_ll; call polyvec_frombytes_ll. qed.
