module
public import SatSlope
import all SatSlope
public import SatRoll
import all SatRoll
@[expose] public section


/-! One application of the scalar quadratic upper bound at every
retained frequency, followed by the transpose map. -/
namespace ThreeSat.Slope
open Radar Enclosure Linear
open Tint (R)

def E0 : Int := W^2*P
def A0 : Int := W^2*Z^2
def B0 : Int := A0*R
def V0 : Int := A0*E0

def steer (zone : Int) (p : Beam) := decide (zone < (1+2*p.key.2))
def choose (x : Fixed) (y : Roof) (v z : Int) (cut : Bool) :=
  let step := (z*(E0/S)+v/2)/v
  let c := min ((y.g-x.u)/(R/P)) (if cut then min (-4*P) step else step)
  max (-26*P) c

structure Cell where
  q : Int
  a : Int
  b : Int
  v : Int
  e : Int
  deriving Inhabited, Repr

def quad (T : Guide) (x : Fixed) (y : Roof) (v z p : Int) : Cell :=
  let ep := get T.exp (p+maxP).toNat
  let q := price T x y p
  let e := z*(E0/S) - v*p
  let c := ep.top-Z
  let f := x.eu.top*c
  let a := v*f
  let t := v*v*x.eu.top*(c-p*(Z/P))*P
  let w := q*e*(A0/(2*unit*E0))
  let err := v*((x.eu.top*ep.err + x.eu.err*mag c)*R + mag f*x.e)
  ⟨q,(a+2*w)/(A0/S),err+B0/S,t+(a+w)*e,e⟩

def compute (T : Guide) (a : Catalog) (b : Ceils) (pol : Bool) (zone : Int)
    (p q : Beam) (z : Int) :=
  let x := atFixed a pol p.key q.key
  let y := atRoof b p.key q.key
  let v := p.wt*q.wt
  quad T x y v z (choose x y v z (steer zone p))

structure Totals where
  v : Int
  a : Int
  b : Int
  e : Int
  deriving Inhabited, Repr

def tally (n : Nat) (f : Nat → Totals) : Totals :=
  ⟨total n (fun i => (f i).v), total n (fun i => (f i).a),
   total n (fun i => (f i).b), total n (fun i => (f i).e)⟩

def addend (x : Cell) : Totals := ⟨x.v,x.a^2,x.b^2,x.e^2⟩

structure Group where
  prices : Big
  dual : Big × Big
  sum : Totals
  deriving Inhabited

def group (m s : Nat) (L : Array Cell) (bt : Parts s) : Group :=
  let alpha := tab s fun l => (get L l).a
  ⟨tab s (fun l => (get L l).q),Roll.transposeRow m alpha bt,
    tally s (fun l => addend (get L l))⟩

structure Result where
  prices : Array Big
  dual : Limit.Inputs
  sum : Totals
  deriving Inhabited

def grid (T : Guide) (a : Catalog) (b : Ceils) (pol : Bool) (zone : Int)
    (A B : Chart) (n m r s : Nat) (F : Phase.Table) : Array Group :=
  let ta := prepare n A
  let tb := prepare m B
  let bt := Roll.transpose B s m
  let y := Roll.bundle n m (Roll.first F)
  arr r fun k =>
    let zz := Roll.roll s (get ta k) y tb
    let row := arr s fun l =>
      compute T a b pol zone (beam A k) (beam B l) (val zz l)
    group m s row bt

def answer (A : Chart) (n m r : Nat) (g : Array Group) : Result :=
  ⟨arr r (fun i => (get g i).prices),
    Roll.back r n m A (fun i => (get g i).dual),
    tally r (fun i => (get g i).sum)⟩

end ThreeSat.Slope

