module
public import TrackSlope.Raw
import all TrackSlope.Raw
public import TrackSlope.Ball
import all TrackSlope.Ball
@[expose] public section


/-! Unroll the exponential evaluation at a variable fixed-point input.
The checked program is shared by the gamma and catalog computations. -/
namespace TrackSlope.Raw
open Lean TrackStability TrackPower

def D := lit (2^260)

structure V where
  c : S
  e : N

namespace V

def one := V.mk ⟨D,0⟩ 0
def zero := V.mk ⟨0,0⟩ 0
def add (x y : V) := V.mk (x.c.add y.c) (x.e+y.e)
def neg (x : V) := V.mk x.c.neg x.e
def scale (x : V) (m : N) := V.mk (x.c.scale m) (x.e*m)
def div (x : V) (m : N) := V.mk (x.c.div m) (x.e/m+2)
def mul (x y : V) := V.mk ((x.c.mul y.c).div D) ((x.c.mag*y.e+x.e*(y.c.mag+y.e))/D+2)
def grow (x : V) (m : N) := V.mk x.c (x.e+m)

def series (x : V) : Nat → V × V
  | 0 => (one,zero)
  | n+1 =>
    let a := series x n
    ((a.1.mul x).div (lit (n+1)),a.2.add a.1)

def squares (x : V) : Nat → V
  | 0 => x
  | n+1 => let y := squares x n; y.mul y

def exp (x : V) := squares (((series (x.div (lit (2^26))) 20).2).grow 1) 26

def take (b : Expr) : V :=
  let c := mkApp (mkConst ``B.c) b
  ⟨⟨⟨mkApp (mkConst ``Z.p) c⟩,⟨mkApp (mkConst ``Z.n) c⟩⟩,⟨mkApp (mkConst ``B.e) b⟩⟩

def put (v : V) := mkApp2 (mkConst ``B.mk) (mkApp2 (mkConst ``Z.mk) v.c.p.e v.c.n.e) v.e.e

def first (v : V) := (v.c.p+v.e-v.c.n)/lit (2^164)+1
def last (v : V) := (v.c.p-(v.c.n+v.e))/lit (2^164)
def testTop (v : V) (u : N) := conj (v.c.n.le (v.c.p+v.e)) (v.first.eq u)
def testUp (v : V) (h e : N) :=
  conj (conj ((v.c.n+v.e).le v.c.p) (v.first.eq h)) ((v.last+e).eq h)

end V

def gamma (i : N) :=
  let x := (V.mk ⟨i*D,0*D⟩ 0).div 1024
  let y := (V.one.add (((V.one.add x).mul x.neg.exp).neg)).scale 2
  y.mul (V.take (mkApp (mkConst ``TrackSlope.reciprocal) (x.mul x).put))

def positive (n : N) := ((V.mk ⟨0*D,n*D⟩ 0).div (lit (2^46))).exp

def programs (nm pm : Name) : CoreM Unit := do
  let out := mkConst ``B
  specialize nm [(`i,nt)] out (gamma (input 0)).put (mkConst ``TrackSlope.gammaB)
  specialize pm [(`n,nt)] out (positive (input 0)).put (mkConst ``TrackSlope.positive)

end TrackSlope.Raw
