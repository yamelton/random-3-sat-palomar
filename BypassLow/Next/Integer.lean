module
public import SatProfile
import all SatProfile
@[expose] public section


/-! The two cost functions and Newton proposal are the original ones.
Only the outer weights, guard fallback, normalization and budgets change. -/
namespace BypassNext.Profile
open ThreeSat
open ThreeSat.Profile (unitCost normalCost sharedCost newton)

def joint (D s A B q : Int) (j : Nat) :=
  338*normalCost D s A B j + 171*sharedCost D s q j

def price (D A B : Int) (j : Nat) : Int :=
  let q := newton (A*B) 10
  if 0 ≤ q ∧ q*q ≤ A*B ∧ A*B ≤ (q+1)*(q+1) then
    528*joint D 17 A B q j + 462*joint D 10 A B q j + 10*joint D 0 A B q j
  else 10^12

def totalPrice (D : Int) (L : List (Int × Int)) (j : Nat) :=
  FixedLog.total L fun x => FixedLog.total L fun y => price D x y j

def budget : Nat → Int
  | 0 => 18179
  | 1 => 9334
  | 2 => 5547
  | 3 => 3617
  | 4 => 2533
  | 5 => 1882
  | 6 => 1469
  | 7 => 1196
  | _ => 1008

def verify (D : Int) (L : List (Int × Int)) : Bool :=
  let m := (L.map Prod.snd).sum
  (List.range 9).all fun j => decide
    (100*totalPrice D L j ≤ budget j * (480*unitCost*m^2))

end BypassNext.Profile
