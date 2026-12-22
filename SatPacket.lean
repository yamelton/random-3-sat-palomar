module
public import SatBall
import all SatBall
@[expose] public section


/-! Integer power rules. Column zero of the certification checks
concerns the cost, column one the information coordinate. -/
namespace ThreeSat.Packet

open Enclosure

def prec : Int := 2^90

structure Mark where
  degree : Nat
  coeff : Int
  angle : Int
  deriving Inhabited, Repr

abbrev Nodes := Array Mark

def read (N : Nodes) (i : Nat) := N.getD i default

def Mark.scale (m : Mark) := Box.rat m.coeff prec
def Mark.factor (m : Mark) := Box.rat m.angle prec
def Mark.power (m : Mark) (a : Bool) (y : Box) :=
  if a then (y.pow m.degree)-y else y.pow m.degree

def offset (b : Bool) (k : Nat) :=
  if b then 1 + Box.rat ((k:Int)-31) 120 else Box.rat ((k:Int)-31) 240

def collect (n : Nat) (f : Nat → Box) : Box :=
  (Array.range n).foldl (fun x i => x+f i) 0

def rangeAll (n : Nat) (f : Nat → Bool) := (List.range n).all f

def readTerm (a : Bool) (m : Mark) (y : Box) :=
  let v := m.scale
  let t := v*v*m.power a y
  (t,t*m.factor)

def values (a : Bool) (N : Nodes) (x : Box) :=
  let t := (-x).evalExp
  let V := N.map fun m => readTerm a m (1-t)
  let c := collect N.size fun i => (V.getD i default).1
  let h := collect N.size fun i => (V.getD i default).2
  if a then
    (c + x*t,h - (t-((-x).scale 2 |>.div 3).evalExp).scale 3)
  else
    (t*t*t*c-t*t,t*t*h-((-x).scale 3 |>.div 2).evalExp)

def limit (a : Bool) : Nat := if a then 56 else 26

def allX (a : Bool) (f : Bool → Nat → Bool) :=
  rangeAll 304 (f false) && rangeAll (limit a*120+64) (f true)

def pass (a : Bool) (N : Nodes) :=
  allX a fun b k =>
    let t := values a N (offset b k)
    decide (t.1.size*10^13 ≤ (if a then 4 else 2)*D ∧ t.2.size*10^12 ≤ 2*D)

def shape (a : Bool) (N : Nodes) :=
  decide (0 < N.size ∧ N.size ≤ 200) &&
  rangeAll N.size fun i =>
    let m := read N i
    decide ((if a then 2 else 0) ≤ m.degree ∧ m.degree ≤ 2^61 ∧
      0 < m.coeff ∧ m.coeff ≤ (if a then 1 else 4000)*prec ∧
      0 < m.angle ∧ m.angle ≤ (if a then 10^6 else 2)*prec)

end ThreeSat.Packet
