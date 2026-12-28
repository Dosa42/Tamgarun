(* formosa-libjade c9d8d29, proofs/mlkem/spec/properties: MLKEMLib.ec lines
   12-39 and Correctness.ec lines 310-443, verbatim.  The require block below
   replaces the original ones.  CC0-1.0 or Apache-2.0. *)
require import AllCore FloorCeil IntDiv RealExp StdOrder Ring List.
from Jasmin require import JUtils.
from JazzEC require import Array256.
(*---*) import RField RealOrder IntOrder IntID.
from Spec require import GFq Rq.
import Zq.

lemma floorDz (x:int) y:
 floor (x%r + y) = x + floor y.
proof.
rewrite (floorE (x+floor y)) //.
smt(floor_bound).
qed.

lemma le_floorE n x:
 (n <= floor x) = (n%r <= x)
by smt(floor_bound).

lemma floor_ltE x n:
 (floor x < n) = (x < n%r)
by smt(floor_bound).

lemma divz_floor (x y: int):
 0 < y =>
 x %/ y = floor (x%r / y%r).
proof.
move=> gt0.
have ->: x%r / y%r = (x %/ y)%r + (x %% y)%r / y%r.
 by rewrite {1}(divz_eq x y); field; smt(). 
rewrite floorDz.
have ?: 0%r <= (x %% y)%r / y%r < 1%r. 
  rewrite ltr_pdivr_mulr /=; 1: smt().
  split; smt(le_fromint RealOrder.divr_ge0).
by smt(floor_bound).
qed.

lemma compress_alt_nice c d :
    Compress d c = (asint c * 2^d + (q %/ 2)) %/ q %% 2^d.
proof.
move=> *.
rewrite /Compress /round ; congr; congr.
have ->: (asint c * 2 ^ d + q %/ 2) %/ q
 = (2*asint c * 2 ^ d + q) %/ (2*q)
by smt().
rewrite divz_floor 1:/#; congr.
field; smt().
qed.

(* a property of the integers below q, checked by enumeration, holds of
   the representative of every coefficient *)
lemma all_asint (P : int -> bool) (c : coeff) :
  all P (iota_ 0 3329) => P (asint c).
proof.
move=> /List.allP /(_ (asint c)); apply.
by rewrite mem_iota /= ge0_asint /= -qE gtp_asint.
qed.

(* This is the implementation of compress d in C/Jasmin for d = 1,4 *)
op compress_alt(d : int, c : coeff) : int =
    (asint c * 2^d + ((q + 1) %/ 2)) * (2^28 %/ q) %/ 2^28 %% 2^d.

lemma compress_alt_compress c d :    
   1 <= d <=4 =>
      compress_alt d c = Compress d c.
proof.
move => db; rewrite compress_alt_nice /compress_alt qE =>  /=.
case (d = 1).
+ by move => ->; apply (all_asint
     (fun x => (x * 2 + 1665) * 80635 %/ 268435456 %% 2 = (x * 2 + 1664) %/ 3329 %% 2));
       rewrite -iotaredE //=.
move => *;case (d = 2).
+ by move => ->; apply (all_asint
     (fun x => (x * 4 + 1665) * 80635 %/ 268435456 %% 4 = (x * 4 + 1664) %/ 3329 %% 4));
       rewrite -iotaredE //=.
move => *;case (d = 3).
+ by move => ->; apply (all_asint
     (fun x => (x * 8 + 1665) * 80635 %/ 268435456 %% 8 = (x * 8 + 1664) %/ 3329 %% 8));
       rewrite -iotaredE //=.
move => *;case (d = 4).
+ by move => ->; apply (all_asint
     (fun x => (x * 16 + 1665) * 80635 %/ 268435456 %% 16 = (x * 16 + 1664) %/ 3329 %% 16));
       rewrite -iotaredE //=.
by smt().
qed.

(* du/dv compress implementations in C/Jasmin — the W32/W64 shift constants
   differ between variants, so they live in variant-namespace subtheories. *)
theory Compress768.   (* du = 10, dv = 4 *)
op compress_alt_large (c : coeff) : int =
   (asint c * 2 ^ 10 + (q + 1) %/ 2) * (2 ^ 32 %/ q) %/ 2 ^ 32 %% 2 ^ 10.

lemma compress_alt_compress_large (c : coeff):
    compress_alt_large c = Compress 10 c.
rewrite compress_alt_nice /compress_alt_large qE =>  /=.
by apply (all_asint
     (fun x => (x * 1024 + 1665) * 1290167 %/ 4294967296 %% 1024 = (x * 1024 + 1664) %/ 3329 %% 1024));
       rewrite -iotaredE //=.
qed.
end Compress768.

theory Compress1024.   (* du = 11, dv = 5 *)
op compress_alt5(c : coeff) : int =
    (asint c * 32 + ((q - 1) %/ 2)) * (2^27 %/ q + 1) %/ 2^27 %% 32.

lemma compress_alt_compress5 c :
      compress_alt5 c = Compress 5 c.
proof.
rewrite compress_alt_nice /compress_alt5 qE =>  /=.
+ by apply (all_asint
     (fun x => (x * 32 + 1664) * 40318 %/ 134217728 %% 32 = (x * 32 + 1664) %/ 3329 %% 32));
       rewrite -iotaredE //=.
qed.

op compress_alt_large (c : coeff) : int =
   (asint c * 2 ^ 11 + (q - 1) %/ 2) * (2 ^ 31 %/ q + 1) %/ 2 ^ 31 %% 2 ^ 11.

lemma compress_alt_compress_large (c : coeff):
    compress_alt_large c = Compress 11 c.
rewrite compress_alt_nice /compress_alt_large qE =>  /=.
by apply (all_asint
     (fun x => (x * 2048 + 1664) * 645084 %/ 2147483648 %% 2048 = (x * 2048 + 1664) %/ 3329 %% 2048));
       rewrite -iotaredE //=.
qed.
end Compress1024.

(* This is the implementation of decompress d in C/Jasmin *)
op decompress_alt(d : int, c : int) : coeff = 
    incoeff (((c * q + 2^(d-1)) %/ 2^d)).

lemma decompress_alt_decompress c d : 
   0 < d => d<=11 =>
    decompress_alt d c = Decompress d c.
proof.
move => *.
rewrite /decompress_alt /Decompress /round; congr.
rewrite mulrC divz_floor; first smt(expr_gt0).
congr; field; first 2 smt(expr_gt0).
rewrite mulrC mulrA.
have ->: 2 ^ d = 2^(d-1+1) by done.
by rewrite exprS 1:/#; field.
qed.

(** End extension *)

(* Encoding/decoding of Booleans as field elements *)
op trueval : coeff = incoeff ((q+1) %/ 2).
op falseval : coeff = Zq.zero.

lemma trueval_int : asint trueval = ((q+1) %/ 2) by smt(incoeffK).
lemma falseval_int : asint falseval = 0 by smt(incoeffK).

op b_encode(b: bool): coeff =
  if b then trueval else falseval.

lemma b_encode_int (b : bool) :
   asint (b_encode b) = 
    if b then (q+1) %/ 2 else 0 by smt(trueval_int falseval_int).

op b_decode(c: coeff) : bool = ! `| as_sint c| < q %/ 4 + 1.

(* The spec uses compress and decompress to do encode/decode,
   so these should be true *)
lemma b_encode_sem c :
 b_encode c = Decompress 1 (if c then 1 else 0)
by rewrite /b_encode -decompress_alt_decompress -1:/decompress_alt //; smt(qE).


lemma b_decode_sem c :
   Compress 1 c = if b_decode c then 1 else 0
by rewrite /b_decode -compress_alt_compress -1:/compress_alt //=; smt(qE rg_asint).
