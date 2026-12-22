module
public import SatLift
import all SatLift
@[expose] public section


/-! The second block of the matrix check. Column pairs are ordered
by real, negative imaginary part, and the first five are kept. -/
namespace ThreeSat.Cascade
open Enclosure Radar Linear Packet
open Tint (R)
open Limit (scale)

structure Band where
  pol : Bool
  h0 : Int
  h1 : Int
  r : Nat
  s : Nat
  omitted : Int
  zone : Int
  t : Int
  gas : Int
  eps : Int
  theta : Int
  theta1 : Int
  res : Int
  tilt : Int
  f : Int
  deriving Inhabited, Repr

def bar : Int := 12800353
def amp : Int := 1026
def first : Nat := 5
def small : Nat := 2*first
def more (m : Nat) := 2*(m-first)

def params (b : Band) :=
  decide (0 < b.eps ∧ b.eps < b.res ∧ b.res < scale ∧
    0 < b.theta ∧ 0 < b.theta1 ∧ b.theta1 ≤ b.theta ∧
    0 < b.f ∧ b.f*10 ≤ 9*scale)

def maximum (n : Nat) (f : Nat → Int) :=
  (Array.range n).foldl (fun x i => max x (f i)) 0

def radii (N M : Nodes) (G : Limit.Grid) (b : Band) :=
  tab M.size fun j =>
    if j<first then R else
      let v := maximum N.size fun i => (Limit.getAt G i j).d
      Prior.highRoot (bar*amp*v^2/(1000*(scale-b.res))+1)

def scales (N M : Nodes) (G : Limit.Grid) (b : Band) (v : Big) :=
  rangeAll M.size fun j =>
    if j < first then decide (val v j = R) else
      decide (0 < val v j) && rangeAll N.size fun i =>
        decide (bar*amp*(Limit.getAt G i j).d^2 ≤ 1000*(scale-b.res)*(val v j)^2)

def signed (p : Beam) (j : Nat) :=
  if j%2=0 then val p.re (j/2) else -val p.im (j/2)

def column (B : Chart) (s i : Nat) :=
  tab s fun l => signed (beam B l) i

def maxQ (q : Array Big) (r s : Nat) :=
  tab s fun l => maximum r fun k => val (get q k) l

structure Long (s : Nat) where
  h : Split s
  l : Pack s
  deriving Inhabited

def extended (s : Nat) (y : Big) : Long s :=
  ⟨split s radix (y.map (· / radix)),pack s (y.map (· % radix))⟩

def exact {s : Nat} (x : Split s) (y : Long s) :=
  radix*exactDot radix x y.h + oneDot radix y.l x

def upperRow (s : Nat) (B : Chart) (u : Big) (i : Nat) :=
  let v := column B s (small+i)
  (split s radix v,extended s (tab s fun l => val v l * val u l))

def highRows (B : Chart) (m s : Nat) (u : Big) :=
  arr (more m) fun i => upperRow s B u i

def high {s : Nat} (b : Band) (v : Big) (z : Array (Split s × Long s)) : Grid :=
  let base := R^2*S^2*Slope.unit
  fun i j =>
    let w := 2 * val v (first+i/2) * val v (first+j/2)
    let e := exact (get z i).1 (get z j).2
    ((delta b.f i j * base - w*e*scale)*Linear.norm)/(base*scale)

def slack : Int := 2^45
def tol : Int := 2^32

def highCheck (B : Chart) (m s : Nat) (b : Band) (v u : Big) :=
  Linear.check (more m) (high b v (highRows B m s u)) slack tol

end ThreeSat.Cascade
