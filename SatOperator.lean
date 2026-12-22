module
public import SatSignal
import all SatSignal
@[expose] public section


/-! A certificate on the real input space of each proposed matrix. -/
namespace ThreeSat.Radar

open Linear

def column (A : Chart) (b : Bool) (i : Nat) :=
  tab A.size fun j => val (coord (beam A j) b) i

def transpose (n : Nat) (A : Chart) : Parts A.size :=
  arr n fun i => (split A.size radix (column A false i),split A.size radix (column A true i))

def scalar {n : Nat} (a b : Split n × Split n) :=
  exactDot radix a.1 b.1 + exactDot radix a.2 b.2

def ceiling (a : Bool) : Int := if a then 1026 else 1014
def gramTest {n : Nat} (b : Bool) (T : Parts n) (i j : Nat) :=
  ((if i=j then ceiling b*2^94 else 0) - 1000*scalar (get T i) (get T j))/(1000*2^38)

def opCheck (b : Bool) (n : Nat) (A : Chart) :=
  check n (gramTest b (transpose n A)) (2^46) (2^36)

end ThreeSat.Radar
