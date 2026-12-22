module
public import SatCondense
import all SatCondense
@[expose] public section


/-! The retained matrix is indexed by the first five columns,
in row major order. -/
namespace ThreeSat.Cascade
open Enclosure Radar Linear Packet
open Tint (R)
open Limit (scale)

def fDen : Int := prec^4
def fNum (N M : Nodes) (i j : Nat) :=
  let p := read N i
  let q := read M j
  p.coeff*q.coeff*p.angle*q.angle

def piece (N M : Nodes) (G : Limit.Grid) (i j : Nat) :=
  fNum N M i j * (Limit.getAt G i j).d
def remainder (N M : Nodes) (G : Limit.Grid) :=
  total N.size fun i =>
    total (M.size-first) fun j => piece N M G i (first+j)^2
def angle (N M : Nodes) (G : Limit.Grid) (b : Band) :=
  decide (b.theta1*b.theta*remainder N M G ≤
    (b.theta-b.theta1)*(b.res-b.eps)*(R*fDen)^2)

def weighted (p : Beam) (C : Block) (j w x : Nat) :=
  let d := 2*(x%first)
  let i := x/first
  (item C (2*j+w) d * val p.re i + item C (2*j+w) (d+1) * val p.im i) / R

abbrev Forms := Array Block

def entries (A : Chart) (t : Forms) (r n : Nat) :=
  arr first fun j => arr (n*first) fun x =>
    let f := fun w => split r radix
      (tab r fun k => weighted (beam A k) (get t k) j w x)
    (f 0, f 1)

def reduced {r : Nat} (a : Parts r) (w : Array (Parts r)) : Grid :=
  fun x y =>
    let p := get a (x/first)
    let q := get (get w (x%first)) y
    exactDot radix p.1 q.1 + exactDot radix p.2 q.2

def reducedScale : Int := R^2*S^2*fDen^2

def hvec (N M : Nodes) (G : Limit.Grid) :=
  tab (N.size*first) fun x => piece N M G (x/first) (x%first)

def after (G : Limit.Grid) (b : Band) (J : Grid) (c : Big) : Grid :=
  let d := fun x => (Limit.getAt G (x/first) (x%first)).d
  fun x y =>
    let v := delta (scale-b.eps) x y * reducedScale +
      b.theta1 * val c x * val c y * S^2 - bar * d x * d y * J x y * fDen^2
    v*Linear.norm/(scale*reducedScale)

def lowCheck (A : Chart) (N M : Nodes) (G : Limit.Grid) (b : Band) (t : Forms) :=
  let j := reduced (Roll.transpose A b.r N.size) (entries A t b.r N.size)
  Linear.check (N.size*first) (after G b j (hvec N M G)) slack tol

def verify (A B : Chart) (N M : Nodes) (G : Limit.Grid) (b : Band) (q : Array Big) :=
  let v := radii N M G b
  scales N M G b v && angle N M G b &&
    highCheck B M.size b.s b v (maxQ q b.r b.s) &&
    lowCheck A N M G b (smallForms B M.size b v q)

end ThreeSat.Cascade
