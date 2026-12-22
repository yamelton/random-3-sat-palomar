module
public import SatHigh
import all SatHigh
@[expose] public section


/-! The scalar interval test. Each linear term is charged either by
its one-sided support function or by completing the square. -/
namespace ThreeSat.Value
open Enclosure Radar Packet Prior
open Limit (scale span)
open Tint (R)
open Cascade (Band)

def precise (x d : Int) := Box.rat x d
def xAt (p : Limit.Marked) := precise p.x R
def dAt (p : Limit.Marked) := precise p.d R
def vAt (p : Limit.Marked) := precise p.v R

def larger (a b : Box) := Box.tie (max a.lo b.lo) (max a.hi b.hi)
def tilt (b : Band) := precise b.tilt (10^12)
def angle (b : Band) := precise b.theta scale
def dual (v : Int) := (precise v S).grow (3*D/10^9+1)

structure Term where
  cost : Box
  height : Box
  linear : Box
  squared : Box
  deriving Inhabited, Repr

def leftSide (b : Band) (y z : Box) :=
  decide (2*b.eps*y.hi ≤ scale*z.hi)

def term (b : Band) (p : Limit.Marked) (t f a h r : Box) (u : Int) : Term :=
  let x := xAt p
  let d := dAt p
  let v := vAt p
  let y := t*(r-x) + dual u + tilt b * f
  let y₀ := t*(a-x*x)
  let y₁ := t*(v*v-x*x)
  let z := larger 0 (larger (y*y₀) (y*y₁))
  let w := (d*y).pow 2
  let cost := (t*t*(r-x).pow 2*(r+x.scale 2)).div 3
  let height := t*f*(h-x*x)
  if leftSide b z w then ⟨cost,height,z,0⟩ else ⟨cost,height,0,w⟩

def row (N M : Nodes) (P : PriorTable) (G : Limit.Grid) (b : Band) (Y : Limit.Inputs)
    (i j : Nat) :=
  let m := read N i
  let n := read M j
  let t := m.scale*n.scale
  let f := t*(m.factor*n.factor)
  term b (Limit.getAt G i j) t f (readAt P false i j) (readAt P true i j)
    (root (readAt P b.pol i j)) (Limit.atX Y i j)

def terms (N M : Nodes) (P : PriorTable) (G : Limit.Grid) (b : Band) (Y : Limit.Inputs) :=
  arr N.size fun i => arr M.size fun j => row N M P G b Y i j

def totals (N M : Nodes) (f : Nat → Nat → Term) : Term :=
  ⟨Prior.total N M (fun i j => (f i j).cost),
   Prior.total N M (fun i j => (f i j).height),
   Prior.total N M (fun i j => (f i j).linear),
   Prior.total N M (fun i j => (f i j).squared)⟩

def combine (N M : Nodes) (P : PriorTable) (G : Limit.Grid) (b : Band) (Y : Limit.Inputs) :=
  let a := terms N M P G b Y
  totals N M fun i j => get (get a i) j

def Hd := Box.rat 16 (10^10)
def eps (b : Band) := Box.rat b.eps scale
def Ed := Box.rat 11 (10^7)
def omitted (b : Band) := Box.rat b.omitted (10^12) + Box.rat 16 (10^9)

def one (b : Band) (v : Box) :=
  tilt b*v+(angle b*v.pow 2).div 4

def both (b : Band) (x : Box) :=
  larger (one b (Box.rat b.h0 span-Hd-x)) (one b (Box.rat b.h1 span+Hd-x))

def finish (b : Band) (q : Slope.Totals) (t : Term) :=
  let a := root (precise q.a (S^2))
  let e := root (precise q.e (Slope.E0^2))
  let delta := root (precise q.b (Slope.B0^2))
  let value := precise q.v Slope.V0
  let extra := Ed*(a+Ed.div 2)+delta*(e+Ed)
  let g := root t.squared + Box.rat 102 100 * (Ed+delta)
  value + extra + omitted b + Phase.rateBox *
    (t.linear + (g.pow 2).quot (eps b) + both b t.height - t.cost)

def score (N M : Nodes) (P : PriorTable) (G : Limit.Grid) (b : Band) (v : Slope.Result) :=
  finish b v.sum (combine N M P G b v.dual)

end ThreeSat.Value

