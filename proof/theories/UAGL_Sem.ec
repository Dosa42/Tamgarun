(* Meaning of the UAGL operators used by the extracted code: each operator is
   the AArch64 instruction that the assembler (Rust lane) emits for it.
   Scalars are held in 8-byte stack slots and computed in X registers, so all
   of them are W64 here.  A slot is written with STR Xt; U32, U64 and INT64
   scalars are read with LDR Xt, INT32 and S32 scalars with LDRSW Xt. *)
require import AllCore IntDiv.
from Jasmin require import JWord JMemory.

(* ADD / SUB / MUL Xd, Xn, Xm : arithmetic modulo 2^64 *)
op u_add (a b : W64.t) : W64.t = a + b.
op u_sub (a b : W64.t) : W64.t = a - b.
op u_mul (a b : W64.t) : W64.t = a * b.

(* `%` : UDIV Xq, Xa, Xb ; MSUB Xr, Xq, Xb, Xa.
   UDIV by zero gives 0 on AArch64, so the remainder is then a. *)
op u_mod (a b : W64.t) : W64.t =
  if b = W64.zero then a else W64.of_int (to_uint a %% to_uint b).

(* `/` UDIV Xd, Xn, Xm: unsigned quotient, 0 for a zero divisor *)
op u_div (a b : W64.t) : W64.t = W64.of_int (to_uint a %/ to_uint b).

(* `^` EOR, `&` AND, `|` ORR, `~` MVN *)
op u_xor (a b : W64.t) : W64.t = a +^ b.
op u_and (a b : W64.t) : W64.t = andw a b.
op u_or  (a b : W64.t) : W64.t = orw a b.
op u_not (a : W64.t) : W64.t = invw a.

(* `<<` LSL Xd, Xn, Xm and `>>` LSR Xd, Xn, Xm (register forms LSLV/LSRV):
   the shift amount is taken modulo 64. *)
op u_shl (a n : W64.t) : W64.t = a `<<<` (to_uint n %% 64).
op u_shr (a n : W64.t) : W64.t = a `>>>` (to_uint n %% 64).

(* `<` in a loop condition: CMP Xa, Xb ; B.GE exit  (signed comparison) *)
op u_lt (a b : W64.t) : bool = to_sint a < to_sint b.

(* LDR Wt, [...] of a U32 table element: zero-extended into Xt *)
op u_zext32 (w : W32.t) : W64.t = W64.of_int (W32.to_uint w).

(* Element address of a U64 array field at offset 0 of a struct pointer:
   LDR/STR Xt, [Xbase, Xidx, LSL #3]  =  base + (idx << 3) modulo 2^64 *)
op u_addr64 (base idx : W64.t) : address = to_uint (base + (idx `<<<` 3)).

(* `>>` on a signed (INT) operand: ASR Xd, Xn, Xm (register form): the
   signed value divided by 2^(n mod 64), rounded toward minus infinity. *)
op u_sar (a n : W64.t) : W64.t = W64.of_int (to_sint a %/ 2 ^ (to_uint n %% 64)).

(* `>` in a loop condition: CMP Xa, Xb ; B.LE exit  (signed comparison) *)
op u_gt (a b : W64.t) : bool = to_sint b < to_sint a.

(* `>=` in a loop condition: CMP Xa, Xb ; B.LT exit  (signed comparison) *)
op u_ge (a b : W64.t) : bool = to_sint b <= to_sint a.

(* `<=` in a condition: CMP Xa, Xb ; B.GT else  (signed comparison) *)
op u_le (a b : W64.t) : bool = to_sint a <= to_sint b.

(* `e == e` in a condition: CMP Xa, Xb ; B.NE else *)
op u_eq (a b : W64.t) : bool = a = b.

(* `e != 0` in a condition: CBZ Xt, else  (the block runs when Xt is not 0) *)
op u_nez (a : W64.t) : bool = a <> W64.zero.

(* INT32 element read: LDRSW Xt, [...]  (sign-extended into Xt) *)
op u_sext32 (w : W32.t) : W64.t = W64.of_int (W32.to_sint w).

(* INT32 element write: STR Wt, [...]  (the low 32 bits of Xt) *)
op u_trunc32 (w : W64.t) : W32.t = W32.of_int (W64.to_uint w).

(* INT32 or S32 scalar read: LDRSW Xt, [X29, #o] from the 8-byte slot v *)
op u_ldrsw (v : W64.t) : W64.t = u_sext32 (u_trunc32 v).

(* `*` on two INT32 or two U32 operands: SMULL / UMULL Xd, Wn, Wm, the product
   of the low 32 bits of the operands, read as signed / unsigned *)
op u_smull (a b : W64.t) : W64.t =
  W64.of_int (W32.to_sint (u_trunc32 a) * W32.to_sint (u_trunc32 b)).
op u_umull (a b : W64.t) : W64.t =
  W64.of_int (W32.to_uint (u_trunc32 a) * W32.to_uint (u_trunc32 b)).

(* `-e`: NEG Xd, Xm *)
op u_neg (a : W64.t) : W64.t = - a.

(* Element address of an INT32 array behind a pointer:
   LDRSW/STR Wt, [Xbase, Xidx, LSL #2]  =  base + (idx << 2) modulo 2^64 *)
op u_addr32 (base idx : W64.t) : address = to_uint (base + (idx `<<<` 2)).

(* `&a[e]` for an INT32 array: ADD Xd, Xbase, Xidx, LSL #2 *)
op u_lea32 (base idx : W64.t) : W64.t = base + (idx `<<<` 2).

(* `&p ─ △ v[e]` and `p ─ △ v[e]` for an array of structs of 2^s bytes, as an
   argument: ADD Xd, Xp, Xidx, LSL #s *)
op u_leas (base idx : W64.t) (s : int) : W64.t = base + (idx `<<<` s).

(* U8 element behind a pointer: LDRB Wt (zero-extended), STRB Wt (low 8 bits),
   both at [Xbase, Xidx]; `&a[e]` is ADD Xd, Xbase, Xidx *)
op u_zext8 (w : W8.t) : W64.t = W64.of_int (W8.to_uint w).
op u_trunc8 (w : W64.t) : W8.t = W8.of_int (W64.to_uint w).
op u_addr8 (base idx : W64.t) : address = to_uint (base + idx).
op u_lea8 (base idx : W64.t) : W64.t = base + idx.

(* Locals whose address is taken live in the stack frame.  A function with a
   frame of F bytes runs STP X29, X30, [SP, #-16]! ; SUB SP, SP, #F ; MOV X29, SP:
   its frame starts at sp - 16 - F; local at offset o: ADD Xd, X29, #o *)
module UStack = {
  var v_sp : W64.t
}.
op u_frame (fp : W64.t) (o : int) : W64.t = fp + W64.of_int o.

(* Field at offset o of the struct at p: ADD Xd, Xp, #o.  A U32 field is read
   with LDR Wt, [Xd] and written with STR Wt, [Xd] *)
op u_fld (p : W64.t) (o : int) : W64.t = p + W64.of_int o.

(* n zero bytes at p (STP XZR, XZR), n bytes copied upwards from s to d
   (LDRB W9, [X1], #1 ; STRB W9, [X0], #1), n bytes v at p (STRB W9, [X0], #1) *)
op u_zero (m : global_mem_t) (p n : int) : global_mem_t =
  iteri n (fun i m => storeW8 m (p + i) W8.zero) m.
op u_memcpy (m : global_mem_t) (d s n : int) : global_mem_t =
  iteri n (fun i m => storeW8 m (d + i) (loadW8 m (s + i))) m.
op u_memset (m : global_mem_t) (p : int) (v : W8.t) (n : int) : global_mem_t =
  iteri n (fun i m => storeW8 m (p + i) v) m.

(* Ghost flag: every array index and memory offset of the extracted code is
   checked against its bound; the flag stays true only if all were in bounds. *)
module UGhost = {
  var safe : bool
}.
