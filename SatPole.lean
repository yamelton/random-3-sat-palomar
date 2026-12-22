module
public import SatTint
import all SatTint
@[expose] public section


/-! Endpoints of the intervals enclosing anchor exponents and the
upper bound on the exponent of an arbitrary calibrated refinement. -/
namespace ThreeSat.Tint
open Enclosure Radar Weights

def R : Int := 2^46
def rank (pol : Bool) (p q : Key) := if pol then q.1 + 1 else p.1 + q.1
def drift (pol : Bool) (p q : Key) :=
  if pol then (1+2*q.2).natAbs else (1+p.2+q.2).natAbs*2

def ceiling (T : Phase.Table) (j : Nat) :=
  min 0 ((Phase.cell T j 0).hi*R/D + 1)
def roof (T : Phase.Table) (gas : Int) (zero : Bool) (j : Nat) :=
  let v := ceiling T (j+1)
  if zero then min (ceiling T j) (v+gas) else v

def bot (T : Phase.Table) (j k : Nat) :=
  max (-26*R) ((Phase.cell T j k).lo*R/D)
def top (T : Phase.Table) (j k : Nat) :=
  min (ceiling T j) ((Phase.cell T j k).hi*R/D + 1)

end ThreeSat.Tint

