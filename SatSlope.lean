module
public import SatPole
import all SatPole
@[expose] public section


/-! Compact tables of upper and lower exponentials on a dyadic mesh.
A second table bounds the divided difference of the exponential. -/
namespace ThreeSat.Slope
open Radar Enclosure Tint

def Z : Int := 2^96
def P : Int := 2^14
def unit : Int := 2^16
def L : Int := 2^10
def maxP : Nat := 26*2^14
def maxH : Nat := 52*2^10

structure Up where
  top : Int
  err : Int
  deriving Inhabited, Repr

def up (x : Box) : Up :=
  let v := x.hi*Z/D+1
  ⟨v,v-x.lo*Z/D⟩

def positive (x : Int) := up (Box.rat x R).evalExp

def small (i : Nat) := (Box.rat i P).evalExp
def large (i : Nat) := (Box.rat (i*1024-(maxP:Int)) P).evalExp

def exps (n : Nat) :=
  let a := arr (n/1024+1) large
  let b := arr 1024 small
  arr (n+1) fun i => up (get a (i/1024)*get b (i%1024))

def gamma (i : Nat) : Int :=
  if i=0 then Z else
    let x := Box.rat i L
    let y := (1-(1+x)*(-x).evalExp).scale 2
    (up (y.quot (x*x))).top

structure Guide where
  exp : Array Up
  curve : Linear.Big
  deriving Inhabited

def guide (n m : Nat) : Guide :=
  ⟨exps n,Linear.tab (m+1) gamma⟩

structure Fixed where
  u : Int
  e : Int
  eu : Up
  deriving Inhabited, Repr

structure Roof where
  g : Int
  eg : Int
  deriving Inhabited, Repr

def fixed (T : Phase.Table) (j k : Nat) : Fixed :=
  let u := Tint.top T j k
  ⟨u,min R (u - bot T j k), positive u⟩

def roof (T : Phase.Table) (g : Int) (zero : Bool) (k : Nat) : Roof :=
  let x := Tint.roof T g zero k
  ⟨x,(positive x).top⟩

abbrev Catalog := Array (Array Fixed)
def catalog (T : Phase.Table) := arr J fun j => arr K fun k => fixed T j k

abbrev Ceils := Array Roof × Array Roof
def ceils (T : Phase.Table) (g : Int) : Ceils :=
  (arr 41 (roof T g false),arr 41 (roof T g true))

def atFixed (a : Catalog) (pol : Bool) (p q : Weights.Key) :=
  get (get a (rank pol p q)) (drift pol p q)
def atRoof (b : Ceils) (p q : Weights.Key) :=
  get (if p.1=0 then b.2 else b.1) q.1

def price (T : Guide) (x : Fixed) (y : Roof) (p : Int) :=
  let j := ((y.g - x.u - p*(R/P))/(R/L)).toNat
  let u := Linear.val T.curve j
  min unit ((y.eg*u*unit)/(Z*Z)+1)

end ThreeSat.Slope

