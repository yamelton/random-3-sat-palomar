module
public import SatSignal
import all SatSignal
@[expose] public section


/-! We use all signs in the second coordinate and only the positive
half of the first frequency axis, with the corresponding double weight. -/
namespace ThreeSat.Midpoint

open Radar Weights Enclosure Packet

def pick (A : Chart) (i : Nat) := (beam A i).key
def distinct (A : Chart) := ((List.range A.size).map (pick A)).Nodup
instance (A : Chart) : Decidable (distinct A) := by unfold distinct; infer_instance

def mate (i : Nat) := if i % 2 = 0 then i+1 else i-1

def arranged (a : Bool) (A : Chart) :=
  rangeAll A.size fun i =>
    if a then decide (0 ≤ (pick A i).2) else
      decide (pick A (mate i) = reflect (pick A i))

def major (p : Key) :=
  let z := Weights.freq D0 p.2
  if p.1 = 0 then (1+(z*z).scale 4).scale 27
  else if p.1 = 1 then (z*z).scale 85
  else Box.int 27

def weight (a : Bool) (p : Key) :=
  (wt a D0 p).scale (if a then 2 else 1)

def upper (a : Bool) (A : Chart) :=
  rangeAll A.size fun i =>
    decide ((weight a (pick A i)).hi*W^2 ≤ (beam A i).wt^2 * D)

def lower (a : Bool) (p : Key) :=
  let u := weight a p
  let v := if a then u * major p else u
  max 0 v.lo

def subtotal (a : Bool) (A : Chart) (n : Nat) := total n fun i => lower a (pick A i)
def base : Int := 83535026125

def covers (A B : Chart) (n m : Nat) (k : Int) :=
  decide (n ≤ A.size ∧ m ≤ B.size ∧ m % 2 = 0 ∧
    (base*1000 + 1000 - k) * D^2 ≤ (10^12) * subtotal true A n * subtotal false B m)

end ThreeSat.Midpoint
