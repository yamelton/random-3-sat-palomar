module
public import TrackPower.Split
import all TrackPower.Split
@[expose] public section


/-! Generate arithmetic expressions for fast conversion. The generator is
outside the trusted argument. The resulting three-variable lambda is
checked by reflexivity against the original natural-number rule. -/
namespace TrackPower.Make
open Lean ThreeSat.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

structure W where
  out : Expr

def w (n : ℕ) := W.mk (mkRawNatLit n)
instance (n : ℕ) : OfNat W n := ⟨w n⟩
def op (nm : Name) (x y : W) : W :=
  ⟨mkApp2 (mkConst nm) x.out y.out⟩
instance : Add W := ⟨op ``Nat.add⟩
instance : Mul W := ⟨op ``Nat.mul⟩
instance : Sub W := ⟨op ``Nat.sub⟩
instance : Div W := ⟨op ``Nat.div⟩
def dW := W.mk (mkConst ``d)

structure A where
  p : W
  n : W
  e : W

namespace A


def one := A.mk (1*dW) 0 0
def zero := A.mk (0*dW) 0 0
def add (x y : A) := A.mk (x.p+y.p) (x.n+y.n) (x.e+y.e)
def neg (x : A) := A.mk x.n x.p x.e
def sub (x y : A) := x.add y.neg
def mag (x : A) := (x.p-x.n)+(x.n-x.p)
def size (x : A) := x.mag+x.e
def mul (x y : A) :=
  let u := x.p*y.p + x.n*y.n
  let v := x.p*y.n + x.n*y.p
  A.mk ((u-v)/dW) ((v-u+(dW-1))/dW) ((x.mag*y.e+x.e*y.size)/dW+2)
def div (x : A) (k : W) :=
  A.mk ((x.p-x.n)/k) ((x.n-x.p+(k-1))/k) (x.e/k+2)
def coef (c : Int) :=
  let v := TrackStability.Z.int c
  (A.mk (w v.p*dW) (w v.n*dW) 0).div (w (2^90))
end A

structure U where
  m : W
  e : W

namespace U

def into (x : U) (b : Bool) := if b then A.mk 0 x.m x.e else A.mk x.m 0 x.e
def mul (x y : U) (b : Bool) :=
  U.mk (if b then (x.m*y.m+(dW-1))/dW else x.m*y.m/dW)
    ((x.m*y.e+x.e*(y.m+y.e))/dW + 2)
def ladder (x : U) (b : Bool) (k : Nat) : Nat → U
  | 0 => ⟨dW,0⟩
  | j+1 =>
    if k=0 then ⟨dW,0⟩ else
    let a := ladder x b (k/2) j
    let u := a.mul a false
    if k%2=0 then u else u.mul x b
def pow (x : U) (b : Bool) (k : Nat) :=
  (x.ladder b k 62).into (if k%2=0 then false else b)
end U

def contrib (a neg : Bool) (x : U) (m : Mark) :=
  let v := A.coef m.coeff
  let p := x.pow neg m.degree
  let t := (v.mul v).mul (if a then p.sub (x.into neg) else p)
  (t,t.mul (A.coef m.angle))

def A.encode (x : A) :=
  mkApp2 (mkConst ``B.mk)
    (mkApp2 (mkConst ``TrackStability.Z.mk) x.p.out x.n.out) x.e.out

def groupCode (a neg : Bool) (l : List Mark) : Expr :=
  let x := U.mk ⟨mkBVar 1⟩ ⟨mkBVar 0⟩
  let s := l.foldl (fun r m =>
    let e := contrib a neg x m
    (r.1.add e.1,r.2.add e.2)) (A.zero,A.zero)
  let n := mkConst ``Nat
  let t := mkConst ``B
  ShareCommon.shareCommon' <|
    mkLambda `m .default n <| mkLambda `e .default n <|
      mkApp4 (mkConst ``Prod.mk [.zero,.zero]) t t s.1.encode s.2.encode

def data (a : Bool) := if a then left else right
def bool (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)
def listExpr (a : Bool) := mkApp2 (mkConst ``Array.toList [.zero])
  (mkConst ``Mark) (mkConst (if a then ``left else ``right))
def original (a neg : Bool) := mkApp3 (mkConst ``rule) (bool a) (bool neg) (listExpr a)
def yes (p : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) p (bool true)
def byRefl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (bool true)

def register (nm : Name) (code target ty : Expr) : CoreM Unit := do
  let t ← IO.monoMsNow
  addDecl (.defnDecl {name:=nm,levelParams:=[],type:=ty,value:=code,hints:=.regular 24,safety:=.safe})
  IO.println s!"{nm}: expression registered in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush
  let h ← IO.monoMsNow
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst nm) target
  let r := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst nm)
  addDecl (.thmDecl {name:=nm ++ `correct,levelParams:=[],type:=eq,value:=r})
  IO.println s!"{nm}: symbolic equivalence checked in {(← IO.monoMsNow)-h} ms."
  (← IO.getStdout).flush

end TrackPower.Make
