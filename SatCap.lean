module
public import SatPrior
import all SatPrior
@[expose] public section


/-! Upper bounds for the mixed moments from the shortfall, the
zeroth column and the prior, and the proposed diagonal scaling. -/
namespace ThreeSat.Limit

open Radar Enclosure Packet Prior
open Tint (R)

structure Coeff where
  B : Nat → Nat
  R : Nat → Nat
  L : Nat → Nat

def span : Int := 10^8
def scale : Int := 10^6
def loss (h : Int) := 19908512-h

def tax (M : Nodes) (i k : Nat) (N : Nodes) :=
  if (read N k).degree ≤ (read N i).degree then
    Prior.weight (read N k)*Prior.weight (read M 0) else 0

def base (P : PriorTable) (N M : Nodes) (h : Int) (i : Nat) :=
  let v := collect N.size fun k => tax M i k N
  let z := collect N.size fun k => tax M i k N * readAt P false k 0
  if 1 ≤ v.lo then ((Box.rat (loss h) span + z).quot v).hi else D

def bend (c : Coeff) (h : Int) (k l : Nat) :=
  let b := (c.B (k+2+l):Int)
  let r := (c.R k:Int)
  let s := (c.L l:Int)
  (b^2*span+r*s*loss h)*D/(10^18*span)+1

def best (c : Coeff) (h : Int) (l : Nat) : Nat → Int
  | 0 => D
  | k+1 => min (best c h l k) (bend c h k l)

def side (c : Coeff) (h : Int) (n l : Nat) :=
  if l ≤ 24 then best c h l (min (n-1) 71) else D

def upper (c : Coeff) (h : Int) (n l : Nat) (a b : Int) :=
  let z := min (side c h n l) (min a b)
  highRoot (z*R^2/D+1)

def diag (x v : Int) :=
  highRoot (3*(x+v)^2*R/(4*(x+2*v))+1)

structure Marked where
  x : Int
  v : Int
  d : Int
  deriving Inhabited, Repr

def proper (p : Marked) :=
  decide (0 ≤ p.x ∧ 0 < p.d ∧ 100*p.d ≤ 68*R ∧
    3*(p.x+p.v)^2*R ≤ 4*p.d^2*(p.x+2*p.v))

abbrev Grid := Array (Array Marked)
def getAt (G : Grid) (i j : Nat) := get (get G i) j
def fine (N M : Nodes) (G : Grid) :=
  rangeAll N.size fun i => rangeAll M.size fun j => proper (getAt G i j)

abbrev Inputs := Array Linear.Big
def atX (X : Inputs) (i j : Nat) := Linear.val (get X i) j

def rows (c : Coeff) (P : PriorTable) (N M : Nodes) (h : Int) (X : Inputs) : Grid :=
  arr N.size fun i =>
    let a := base P N M h i
    arr M.size fun j =>
      let v := upper c h (read N i).degree (read M j).degree a (readAt P true i j).hi
      let x := atX X i j
      ⟨x, v, diag x v⟩

def gasCheck (high t gas : Int) :=
  let u := Box.rat t scale
  let a := (u*u+u+1).pow 2
  let b := u.pow 4 * (u.scale 2 + 1)
  let d := u.scale 2 * (u+1).pow 2 * (u*u + Box.int 2)
  decide (0 < t ∧
    ((Box.rat gas R)*d - Phase.rateBox*(a*(Box.rat high span)+b*(Box.rat 2547 10000))).lo ≥ 0)

end ThreeSat.Limit

