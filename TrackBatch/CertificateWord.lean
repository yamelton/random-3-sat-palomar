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

/-- Recover a proposed word when producing the next certificate. -/
partial def read (e : Expr) : CoreM Nat := do
  if let .lit (.natVal n) := e then return n
  let_expr TrackBatch.CertificateWord.join shift lo hi := e
    | throwError "expected a certificate word"
  let .lit (.natVal bits) := shift | throwError "expected a literal shift count"
  return join bits (← read lo) (← read hi)

end TrackBatch.CertificateWord
