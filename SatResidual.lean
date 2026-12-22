module
public import Std
@[expose] public section


/-! Integer quadrature over a large double rule. The alternative
form of the sums uses a running total to avoid deep recursion. -/
namespace ThreeSat.Residual

abbrev Batch := List (Int × Int)

def rounded (d s x y : Int) := s - s*(x*(d-y))/(x*(d-y)+d*y)
def gaps (d s : Int) (L : Batch) : Batch :=
  L.flatMap fun p => L.map fun q => (rounded d s p.1 q.1,p.2*q.2)
def weight (L : Batch) := L.foldl (fun u p => u+p.2) (0:Int)
def absolute (L : Batch) := L.foldl (fun u p => u+max p.2 (-p.2)) (0:Int)
def move (D : Int) (L : Batch) := L.map fun p => (p.1,p.2*(4*p.1-3*D)/(3*D))
def bound (D : Int) : Nat → Batch → Int
  | 0,L => 2 * absolute L
  | n+1,L => max (weight L) (-(weight L)) + 2*L.length + bound D n (move D L)

def estimate (D : Int) (n : Nat) : Nat → Batch → Int
  | 0,L => absolute L
  | k+1,L =>
      let hi := L.filter fun p => decide (D < 2*p.1)
      let lo := (L.filter fun p => decide (2*p.1 ≤ D)).map fun p => (2*p.1,p.2)
      bound D n hi + estimate D n k lo

def test (D C : Int) (Q R : Batch) :=
  let Z := Q ++ R.map (fun p => (p.1,-p.2))
  (Z.all fun p => decide (0 ≤ p.1 ∧ p.1 ≤ D)) && decide (estimate D 42 46 Z ≤ C)

end ThreeSat.Residual
