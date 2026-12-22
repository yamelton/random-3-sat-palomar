module
public import SatPhase
import all SatPhase
@[expose] public section


/-! A lower bound on the cubic multiplier. Modes 0 through 7
retain individual frequencies. In higher modes a whole row at a
fixed mode shares one bound. -/
namespace ThreeSat.Discount

open Enclosure Phase Weights

def G : Nat := 2893
def mode (i : Nat) := if i < 2880 then i/360 else i-2880+8
def index (i : Nat) : Int := if i < 2880 then ((i%360:Nat):Int)-180 else 0
def coord (i : Nat) : Key := (mode i,index i)
def block (i : Nat) :=
  if i < 2880 then [coord i] else
    (List.range 360).map fun (x : Nat) => (mode i,(x:Int)-180)

def unit : Int := 2^16
def ceilExp (u : Box) : Int := (unit*u.evalExp.hi)/D + 1
def above (v : Box) : Int := min unit (ceilExp ⟨max (-26*D) (min 0 v.hi),0⟩)

def move (p : Key) :=
  let v := base p.1
  let w := freq 20 p.2
  ceilExp ((v*v + w*w) * Box.rat 338 10000)

abbrev ExpGrid := Array (Array Int)
def read (T : ExpGrid) (j k : Nat) := lookup (lookup T j) k

def caps (L : Panel) :=
  let m := levels 20 41 1 L
  let f := levels 20 8 161 L
  arr 41 fun j =>
    if j < 8 then arr 161 fun k => above (cell f j k)
    else arr 1 fun _ => above (cell m j 0)

def moves := arr G fun i => move (coord i)

def blendUp (a b : Int) := (2*a+b)/3 + 1
def charge (T : ExpGrid) (M : Array Int) (i j : Nat) :=
  let n := mode i + mode j
  let t := (1+index i+index j).natAbs * 2
  let g := read T (mode j+(if mode i=0 then 0 else 1)) 0
  if n < 8 && t ≤ 160 then
    let b := read T n t
    blendUp b (min g ((b*lookup M i)/unit + 1))
  else blendUp (read T n 0) g

def reduce (q : Int) :=
  let d := 1000*unit
  let v := 282*q
  max 0 ((1000*(unit-q)*(d*d+d*v+v*v))/(718*d*d))

def price (T : ExpGrid) (M : Array Int) (i j : Nat) :=
  reduce (charge T M i j)

end ThreeSat.Discount
