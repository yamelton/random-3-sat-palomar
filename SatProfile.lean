module
public import SatCalc.Log
import all SatCalc.Log
@[expose] public section


/-! Integer upper bounds for the Schur comparison. The Newton
iterates only propose a bracket which is checked at each entry. -/
namespace ThreeSat.Profile

def unitCost : Int := 1000000
def newton (x : Int) : Nat → Int
  | 0 => 2^(x.natAbs.log2/2+1)
  | j+1 => let t := newton x j; (t+x/t)/2

def ceilingCost (a b d : Int) (j : Nat) :=
  unitCost*a*b^j/d^(j+1)+1

def normalCost (D s A B : Int) (j : Nat) :=
  ceilingCost (20*A*B) (B*(20*D-s*A)) (s*A*(D-B)+20*B*D) j

def sharedCost (D s q : Int) (j : Nat) :=
  ceilingCost (20*(q+1)) (20*D-s*q) (20*D+s*(D-(q+1))) j

def joint (D s A B q : Int) (j : Nat) :=
  20*normalCost D s A B j + 11*sharedCost D s q j

def price (D A B : Int) (j : Nat) : Int :=
  let q := newton (A*B) 10
  if 0 ≤ q ∧ q*q ≤ A*B ∧ A*B ≤ (q+1)*(q+1) then
    28*joint D 20 A B q j + 69*joint D 11 A B q j + 3*joint D 0 A B q j
  else 10^10

def totalPrice (D : Int) (L : List (Int × Int)) (j : Nat) :=
  FixedLog.total L fun x => FixedLog.total L fun y => price D x y j

def budget : Nat → Int
  | 0 => 1810
  | 1 => 970
  | 2 => 610
  | 3 => 420
  | 4 => 310
  | 5 => 245
  | _ => 210

def verify (D : Int) (L : List (Int × Int)) : Bool :=
  let m := (L.map Prod.snd).sum
  (List.range 7).all fun j => decide
    (100*totalPrice D L j ≤ budget j * (30*unitCost*m^2))

end ThreeSat.Profile
