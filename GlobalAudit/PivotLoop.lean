module
public import GlobalAudit.GramData
import all GlobalAudit.GramData
@[expose] public section


namespace SPA.Global
open ThreeBox

abbrev SquareBox (n : Nat) := Vector (Vector I n) n

def entry {n : Nat} (a : SquareBox n) (i j : Fin n) := (a.get i).get j

/-- Store the interval Schur complement after one positive pivot.
Array-backed rows evaluate each entry just once per elimination level. -/
def schurBox {n : Nat} (a : SquareBox (n+1)) (inv : I) : SquareBox n :=
  Vector.ofFn fun i =>
    let weight := mul (entry a i.succ 0) inv
    Vector.ofFn fun j =>
      sub (entry a i.succ j.succ) (mul weight (entry a j.succ 0))

def pivotLoop (floor : I) : (n : Nat) → SquareBox n → Option I
  | 0, _ => some invalid
  | n+1, a => do
    let p := entry a 0 0
    guard (below floor p)
    let tail ← pivotLoop floor n (schurBox a (recipPos p))
    return if n=0 then lowerPt p else minI (lowerPt p) tail

def fromTriangle (dim : Nat) (matrix : Box) : SquareBox dim :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    matrix[triangle (max i.val j.val) (min i.val j.val)]!

def triangularPivots (dim : Nat) (matrix : Box) (floor : I) :=
  pivotLoop floor dim (fromTriangle dim matrix)

end SPA.Global
