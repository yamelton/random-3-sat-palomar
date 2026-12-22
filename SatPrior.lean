module
public import SatPole
import all SatPole
@[expose] public section


/-! Rounding a positive square root, and all prior moments used in
the finite comparison. All bounds start with squared moments. -/
namespace ThreeSat.Prior

open Radar Enclosure Packet

def lowRoot (x : Int) :=
  let v := Linear.pivot x 11 - 1
  if v*v ≤ x then v else 0
def highRoot (x : Int) :=
  let v := Linear.pivot x 11 + 1
  if 0 ≤ v ∧ x ≤ v*v then v else x+1

def root (x : Box) := Box.tie (lowRoot (x.lo*D)) (highRoot (x.hi*D))

def clamp (k : Nat) (x : Box) :=
  let y := (x*x).grow (3*D/10^11+1)
  Box.tie (max 0 y.lo) (min y.hi ((Box.rat 2 k).pow 2).hi)

def raw (L : Phase.Panel) (k : Nat) :=
  L.map fun p => (Box.rat p.1 (2^65)).pow k
def scaled (L : Phase.Panel) (k : Nat) :=
  L.map fun p => ((Box.rat p.1 (2^65)).pow k).scale p.2
def combine (a b : List Box) := (Phase.blend a b 0).div (2^65)

structure PriorTable where
  polar : Array Box
  diag : Array (Array Box)
  deriving Inhabited

def readAt (P : PriorTable) (pol : Bool) (i j : Nat) :=
  if pol then get P.polar j else get (get P.diag i) j

def table (L : Phase.Panel) (N M : Nodes) :=
  let y := arr M.size fun j => raw L (read M j).degree
  let row := fun n =>
    let x := scaled L n
    arr M.size fun j => clamp (n+(read M j).degree) (combine x (get y j))
  PriorTable.mk (row 1) (arr N.size fun i => row (read N i).degree)

def weight (m : Mark) := m.scale*m.scale*m.factor
def total (N M : Nodes) (f : Nat → Nat → Box) :=
  collect N.size fun i => collect M.size fun j => f i j

def mass (P : PriorTable) (M : Nodes) :=
  collect M.size fun j => weight (read M j)*readAt P true 0 j

def H (P : PriorTable) (N M : Nodes) :=
  total N M fun i j =>
    weight (read N i)*weight (read M j)*(readAt P true i j-readAt P false i j)

def coarse (P : PriorTable) (N M : Nodes) :=
  decide ((mass P M).hi*10^6 ≤ 254690*D ∧ (H P N M).hi*10^10 ≤ 1990851100*D)

end ThreeSat.Prior
