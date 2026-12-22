module
public import SatHigh
import all SatHigh
@[expose] public section


/-! Eliminating the second group of columns. All entries use the
same denominators. The extra diagonal allowance pays for rounding. -/
namespace ThreeSat.Cascade
open Enclosure Radar Linear Packet
open Tint (R)
open Limit (scale)

def bits : Int := 2^43
def denom : Int := bits * Slope.unit
def cut : Int := R*S^2/bits

def pairColumn (B : Chart) (v : Big) (i j l : Nat) :=
  signed (beam B l) i * signed (beam B l) j * val v (j/2) / cut

abbrev Sheets (s : Nat) := Array (Array (Pack s))
def sheets (B : Chart) (s m : Nat) (v : Big) : Sheets s :=
  arr small fun i =>
    arr (small+more m) fun j => row s (pairColumn B v i j)

abbrev Block := Array Big
def item (C : Block) (i j : Nat) := val (get C i) j
def mixed {s : Nat} (p : Sheets s) (m : Nat) (q : Big) : Block :=
  let u := pack s q
  arr small fun i =>
    tab (small+more m) fun j =>
      2 * dot (get (get p i) j) u

def within (C : Block) (m i j : Nat) :=
  total (more m) fun k => item C i (small+k) * item C j (small+k)

def roundS (m : Nat) (b : Band) (C : Block) (i j : Nat) :=
  let u := denom*(scale-b.f)
  let t := 100000 * item C i j * u + 100010 * scale * within C m i j + delta (denom*u) i j
  t*R/(100000*denom*u)

def combined (m : Nat) (b : Band) (C : Block) : Block :=
  arr small fun i => tab small fun j => roundS m b C i j

def smallForms (B : Chart) (m : Nat) (b : Band) (v : Big) (q : Array Big) :=
  let w := sheets B b.s m v
  arr b.r fun k => combined m b (mixed w m (get q k))

end ThreeSat.Cascade

