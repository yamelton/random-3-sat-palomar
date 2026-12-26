module
public import Lean
@[expose] public section

/-!
The Lean 4.35 exporter prints a natural literal in decimal. Splitting a long
word into fixed-size leaves bounds the work of each decimal conversion.
Balanced joins keep the depth logarithmic. Each consumer still checks its
own predicate on the resulting natural by kernel reduction.
-/
namespace TrackBatch.CertificateWord
open Lean

def join (bits lo hi : Nat) : Nat := Nat.add lo (Nat.shiftLeft hi bits)

def chunkBits := 8192

/-- Keep ordinary small literals, including loop indices, unchanged. -/
partial def encode (n : Nat) : Expr :=
  if n.log2 < chunkBits then mkRawNatLit n
  else
    let bits := ((n.log2 / chunkBits + 1) / 2) * chunkBits
    let lo := n &&& ((1 <<< bits) - 1)
    let hi := n >>> bits
    mkApp3 (mkConst ``join) (mkRawNatLit bits) (encode lo) (encode hi)

/-! The array entries reserve space for intermediate products. In many
inputs only a few of these bits vary. Align q strips of a vector at
offsets 0, b, 2b, ... in each digit of width w, with b = w / q. To undo
this, repeat the packed strip, keep the low b bits of each w-bit digit
and restore the common bias. At most four shift-and-union steps are
needed, independent of the number of digits.

The generator compares the entire reconstructed integer with its input.
The kernel still checks the original arithmetic predicates on that integer.
-/

def ones (w n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)

def period (w n q : Nat) : Nat := w * ((n + q - 1) / q) + w / q

def twice (p x : Nat) := Nat.lor x (Nat.shiftLeft x p)

def spread (p q x : Nat) : Nat :=
  let a := twice p x
  bif Nat.ble q 2 then a else
  let b := twice (2*p) a
  bif Nat.ble q 4 then b else
  let c := twice (4*p) b
  bif Nat.ble q 8 then c else twice (8*p) c

def restore (w n q offset packed : Nat) : Nat :=
  let u := ones w n
  let mask := Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.div w q)) 1) u
  Nat.add (Nat.land (spread (period w n q) q packed) mask) (Nat.mul offset u)

def pack (w n q offset z : Nat) : Nat := Id.run do
  let p := period w n q
  let mask := (1 <<< p) - 1
  let mut r := z - offset * ones w n
  let mut out := 0
  for _ in [:q] do
    out := out ||| (r &&& mask)
    r := r >>> p
  return out

def tryPack (w n q offset z : Nat) : Option Nat :=
  let x := pack w n q offset z
  if restore w n q offset x = z then some x else none

theorem tryPack_exact {w n q offset z x : Nat}
    (h : tryPack w n q offset z = some x) : restore w n q offset x = z := by
  unfold tryPack at h
  dsimp only at h
  split at h
  · cases h
    assumption
  · contradiction

/-- Try the indicated compression factors in order. A value that does
not fit uses the plain balanced encoding. The bias is per digit. -/
def lanes (w n bias z : Nat) (factors : List Nat) : Expr := Id.run do
  if z.log2 < chunkBits || w == 0 || n == 0 then return encode z
  for q in factors do
    if 2 ≤ q && q ≤ 16 && q ≤ w then
      let offset := bias - (1 <<< (w/q-1))
      if let some v := tryPack w n q offset z then
        return mkApp5 (mkConst ``restore) (mkRawNatLit w) (mkRawNatLit n) (mkRawNatLit q)
          (mkRawNatLit offset) (encode v)
  return encode z

def literalParam (e : Expr) : CoreM Nat := do
  let .lit (.natVal n) := e | throwError "expected a literal word parameter"
  return n

/-- Recover a proposed word when producing the next certificate. -/
partial def read (e : Expr) : CoreM Nat := do
  if let .lit (.natVal n) := e then return n
  if e.isAppOfArity ``restore 5 then
    let #[w,n,q,b,x] := e.getAppArgs | throwError "expected five word parameters"
    return restore (← literalParam w) (← literalParam n) (← literalParam q) (← literalParam b) (← read x)
  let_expr TrackBatch.CertificateWord.join shift lo hi := e
    | throwError "expected a certificate word"
  let .lit (.natVal bits) := shift | throwError "expected a literal shift count"
  return join bits (← read lo) (← read hi)

end TrackBatch.CertificateWord
