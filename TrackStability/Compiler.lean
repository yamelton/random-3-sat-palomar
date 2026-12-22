module
public import TrackStability.Square
import all TrackStability.Square
@[expose] public section


/-!
Symbolically specialize a cell test to a row. The three inputs are the
center coordinates and the half width. Building an expression with
primitive Nat operations allows reuse of the same straight-line program
at every leaf. The generated definitions are checked by the kernel for
definitional equality against the unspecialized evaluator. Every proof
of a small adaptive subtree is also checked by kernel conversion.
-/
namespace TrackStability.Compiler

open Lean ThreeSat.Stability
structure Word where
  toExpr : Expr
def word (n : Nat) : Word := ⟨mkRawNatLit n⟩
instance (n : Nat) : OfNat Word n := ⟨word n⟩
def op (f : Name) (x y : Word) : Word := ⟨mkApp2 (mkConst f) x.toExpr y.toExpr⟩
instance : Add Word := ⟨op ``Nat.add⟩
instance : Sub Word := ⟨op ``Nat.sub⟩
instance : Mul Word := ⟨op ``Nat.mul⟩
instance : Div Word := ⟨op ``Nat.div⟩
structure Z where
  p : Word
  n : Word

namespace Z

def pos (a : Word) : Z := ⟨a,0⟩
def int : ℤ → Z
  | .ofNat n => ⟨word n,0⟩
  | .negSucc n => ⟨0,word (n+1)⟩

def mag (x : Z) := x.p-x.n + (x.n-x.p)
def minus (x : Z) := Z.mk x.n x.p
def add (x y : Z) := Z.mk (x.p + y.p) (x.n + y.n)
def mul (x y : Z) := Z.mk (x.p*y.p + x.n*y.n) (x.p*y.n + x.n*y.p)
def smul (x : Z) (m : Word) := Z.mk (x.p * m) (x.n * m)
def quot (x y : Z) :=
  let q := Z.mk ((x.p-x.n)/y.mag) ((x.n-x.p + (y.mag-1))/y.mag)
  let m := (y.n-y.p) / y.mag
  let k := 1 - m
  Z.mk (k*q.p+m*q.n) (k*q.n+m*q.p)
def trunc (x : Z) :=
  Z.mk ((x.p-x.n)/68719476736) ((x.n-x.p + 68719476735)/68719476736)
def check (x : Z) (r : Word) := mkApp2 (mkConst ``Nat.ble) (r+x.n).toExpr x.p.toExpr
end Z

structure Box where
  c : Z
  a : Z
  b : Z
  e : Word

namespace Box
def s : Word := 68719476736
def const (k : ℤ) := Box.mk ((Z.int k).smul s) (.pos 0) (.pos 0) 0
def rad (x : Box) := x.a.mag + x.b.mag + x.e
def bound (x : Box) := x.c.mag + x.rad
instance : Add Box := ⟨fun x y => ⟨x.c.add y.c,x.a.add y.a,x.b.add y.b,x.e+y.e⟩⟩
instance : Sub Box := ⟨fun x y => ⟨x.c.add y.c.minus,x.a.add y.a.minus,x.b.add y.b.minus,x.e+y.e⟩⟩
instance : Mul Box := ⟨fun x y =>
  ⟨(x.c.mul y.c).trunc, ((x.a.mul y.c).add (x.c.mul y.a)).trunc,
    ((x.b.mul y.c).add (x.c.mul y.b)).trunc,
    (x.c.mag * y.e+y.c.mag * x.e+x.rad*y.rad)/s + 4⟩⟩

def guess (x y : Box) :=
  let q := (x.c.smul s).quot y.c
  Box.mk q (((x.a.smul s).add (q.mul y.a).minus).quot y.c)
    (((x.b.smul s).add (q.mul y.b).minus).quot y.c) 0

def quot (x y : Box) :=
  let q := x.guess y
  { q with e := 2*(x-q*y).bound }

def times (n : Word) (x : Box) := Box.mk (x.c.smul n) (x.a.smul n) (x.b.smul n) (n*x.e)

end Box

open Box

def one := const 1
def g₀ := Box.mk (.pos (7*s/25)) (.pos 0) (.pos 0) 1
def a₀ := Box.mk (.pos (2*s/5)) (.pos 0) (.pos 0) 1

def dual (r : Row) (U V x : Box) :=
  const r.c + x*(const r.v1 + x*(const r.v2 + x*(const r.v3 + x*(const r.v4 + x*const r.v5)))) +
    U*(const r.m10 + V*const r.m11 + U*(const r.m20 + V*(const r.m21 + V*const r.m22)))

structure Coefs where
  pow : Box
  plus : Box
  total : Box
  minus : Box

def init : Coefs := ⟨one,one,one,one⟩

def step (u D E : Box) (j : Nat) (z : Coefs) : Coefs :=
  let p := z.pow * u
  let k := times (word (j+2)) p
  let t := D*z.plus + k
  ⟨p, t, z.total + t, E*z.minus + k⟩

def atOrder (u D E : Box) : Nat → Coefs
  | 0 => init
  | j+1 => step u D E j (atOrder u D E j)

def power (x : Box) : Nat → Box
  | 0 => one
  | j+1 => power x j * x

def iCoef (j : Nat) (u w : Box) :=
  let F := one-u-w
  let u' := one-u
  let w' := one-w
  let v := one-g₀*w
  let z := one-g₀*u
  let D := (u+g₀*F).quot v
  let E := ((one-g₀)*u).quot z
  let cs := atOrder u D E j
  (u'*u'*w').quot v * cs.total + (u*u*u').quot z * cs.minus

def jCoef (j : Nat) (u w : Box) :=
  let F := one-u-w
  let v := one-a₀*u
  F.quot v * power ((w+a₀*F).quot v) j

/-- Parameterize the ordered half of the field square by A=x and B=xy.
The full square follows by symmetry. The new denominator is always ≥ 1. -/
def test (f : Box → Box → Box) (r : Row) (x y : Box) : Expr :=
  let V := x*y
  let Z := one+y-V
  let u := (one-V).quot Z
  let w := ((one-x)*y).quot Z
  let residual := dual r x V u + dual r V x w - times 1000000 (f u w + f w u)
  residual.c.check residual.rad

def live (i j w : Word) (row : Nat) :=
  let x := Box.mk (.pos i) (.pos w) (.pos 0) 0
  let y := Box.mk (.pos j) (.pos 0) (.pos w) 0
  if row < 50 then test (iCoef row) rowsI[row]! x y
  else test (jCoef (row-50)) rowsJ[row-50]! x y

def compiled (row : Nat) : Expr :=
  let v := live ⟨mkBVar 2⟩ ⟨mkBVar 1⟩ ⟨mkBVar 0⟩ row
  let t := mkConst ``Nat
  mkLambda `i .default t <| mkLambda `j .default t <| mkLambda `w .default t v


def program (row : Nat) := Name.num `TrackStability.program row
def certified (row : Nat) := Name.num `TrackStability.certified row

def boolTy := mkConst ``Bool
def trueVal := mkConst ``Bool.true
def yes (v : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) boolTy v trueVal
def reflTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) boolTy trueVal

def specialize (row : Nat) : CoreM Unit := do
  let nm := program row
  let ty := mkConst ``TrackStability.Verifier
  let v := ShareCommon.shareCommon' (compiled row)
  addDecl (.defnDecl {
    name:=nm, levelParams:=[], type:=ty, value:=v, hints:=.regular 24, safety:=.safe})
  let orig := mkApp (mkConst ``TrackStability.live) (mkRawNatLit row)
  let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty (mkConst nm) orig
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty (mkConst nm)
  addDecl (.thmDecl {name:=nm ++ `correct,levelParams:=[],type:=eq,value:=refl})

def block (nm : Name) (f : Expr) (n i j : Nat) : CoreM Expr := do
  let v := mkApp4 (mkConst ``TrackStability.sweep) f (mkRawNatLit n) (mkRawNatLit i) (mkRawNatLit j)
  addDecl (.thmDecl {name:=nm, levelParams:=[], type:=yes v, value:=reflTrue})
  return mkConst nm

/-- Smaller blocks keep the kernel's reduction caches bounded. High orders
have the most subdivisions near the edge where the second coordinate vanishes. -/
def split (row n j : Nat) : Bool :=
  if row < 7 || row ≥ 50 then n > 10
  else if row < 23 then n > 11
  else n > 11 || (n > 9 && j < 2*half n)

def proveSquare (nm : Name) (f : Expr) (row : Nat) : Nat → Nat → Nat → CoreM Expr
  | 0,i,j => block nm f 0 i j
  | n+1,i,j => do
    unless split row (n+1) j do return ← block nm f (n+1) i j
    let w := half n
    let ll ← proveSquare (.num nm 0) f row n (i-w) (j-w)
    let lr ← proveSquare (.num nm 1) f row n (i-w) (j+w)
    let rl ← proveSquare (.num nm 2) f row n (i+w) (j-w)
    let rr ← proveSquare (.num nm 3) f row n (i+w) (j+w)
    return mkApp8 (mkConst ``TrackStability.join) f (mkRawNatLit n)
      (mkRawNatLit i) (mkRawNatLit j) ll lr rl rr

def runRow (row : Nat) : CoreM Unit := do
  unless row < 58 do throwError "Invalid row {row}"
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let nm := program row
  let f := mkConst nm
  specialize row
  let p ← proveSquare (nm ++ `block) f row 14 34359738368 34359738368
  let v := mkApp4 (mkConst ``TrackStability.sufficient) (mkRawNatLit row) f
    (mkConst (nm ++ `correct)) p
  let ty := yes (mkApp (mkConst ``TrackStability.passed) (mkRawNatLit row))
  addDecl (.thmDecl {name:=certified row, levelParams:=[], type:=ty, value:=v})
  IO.println s!"Checked row {row} in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."
  (← IO.getStdout).flush

def assemble (start size : Nat) (nm : Name) : CoreM Unit := do
  let a := mkRawNatLit start
  let mut h := mkApp (mkConst ``TrackStability.initial) a
  for i in [0:size] do
    h := mkApp4 (mkConst ``TrackStability.next) a (mkRawNatLit i) h (mkConst (certified (start+i)))
  let ty := mkApp2 (mkConst ``TrackStability.Checked) a (mkRawNatLit size)
  addDecl (.thmDecl {name:=nm, levelParams:=[], type:=ty, value:=h})

end TrackStability.Compiler
