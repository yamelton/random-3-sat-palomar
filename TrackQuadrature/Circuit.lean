module
public import TrackQuadrature.Literal
import all TrackQuadrature.Literal
public import TrackQuadrature.Phase
import all TrackQuadrature.Phase
@[expose] public section


/-! Specialize the arithmetic kernels into expression DAGs built from
the kernel's natural number primitives. Specialization is certified by
a definitional equality on the whole function, with open arguments. -/
namespace TrackQuadrature.Kernel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

structure W where e : Expr
def w (n : ℕ) : W := ⟨nat n⟩
instance (n : ℕ) : OfNat W n := ⟨w n⟩
def op (f : Name) (a b : W) : W := ⟨mkApp2 (mkConst f) a.e b.e⟩
instance : Add W := ⟨op ``Nat.add⟩
instance : Sub W := ⟨op ``Nat.sub⟩
instance : Mul W := ⟨op ``Nat.mul⟩
instance : Div W := ⟨op ``Nat.div⟩

def minW (x y : W) := x-(x-y)
def maxW (x y : W) := x+(y-x)
def ceilW (x : W) (d : ℕ) := (x+w (d-1))/w d
def u := w U

structure WB where l : W
                   h : W
structure WD where p : W
                   n : W
structure WA where l : WD
                   h : WD
structure WC where re : WA
                   im : WA

def WB.toExpr (x : WB) := mkApp2 (mkConst ``B.mk) x.l.e x.h.e
def WD.toExpr (x : WD) := mkApp2 (mkConst ``D.mk) x.p.e x.n.e
def WA.toExpr (x : WA) := mkApp2 (mkConst ``A.mk) x.l.toExpr x.h.toExpr
def WC.toExpr (x : WC) := mkApp2 (mkConst ``C.mk) x.re.toExpr x.im.toExpr
def WB.from (x : Expr) : WB := ⟨⟨.proj ``B 0 x⟩,⟨.proj ``B 1 x⟩⟩
def WD.from (x : Expr) : WD := ⟨⟨.proj ``D 0 x⟩,⟨.proj ``D 1 x⟩⟩
def WA.from (x : Expr) : WA := ⟨WD.from (.proj ``A 0 x),WD.from (.proj ``A 1 x)⟩
def WC.from (x : Expr) : WC := ⟨WA.from (.proj ``C 0 x),WA.from (.proj ``C 1 x)⟩

def WD.pos (x : WD) := x.p-x.n
def WD.neg (x : WD) := x.n-x.p
def WD.lower (x : WD) (d : ℕ) : WD := ⟨x.pos/w d,ceilW x.neg d⟩
def WD.upper (x : WD) (d : ℕ) : WD := ⟨ceilW x.pos d,x.neg/w d⟩
def WD.plus (x y : WD) : WD := ⟨x.p+y.p,x.n+y.n⟩
def WD.minus (x y : WD) : WD := ⟨x.p+y.n,x.n+y.p⟩

def WA.plus (x y : WA) : WA := ⟨x.l.plus y.l,x.h.plus y.h⟩
def WA.minus (x y : WA) : WA := ⟨x.l.minus y.h,x.h.minus y.l⟩
def WA.clip (a : WA) : WA := ⟨⟨a.l.pos,minW a.l.neg u⟩,⟨minW a.h.pos u,a.h.neg⟩⟩
def WA.times (x y : WA) : WA :=
  let lo : WD := ⟨x.l.pos*y.l.pos+x.h.neg*y.h.neg,maxW (x.h.pos*y.l.neg) (x.l.neg*y.h.pos)⟩
  let hi : WD := ⟨maxW (x.h.pos*y.h.pos) (x.l.neg*y.l.neg),x.l.pos*y.h.neg+x.h.neg*y.l.pos⟩
  ⟨lo.lower U,hi.upper U⟩
def WA.mass (b : WB) (x : WA) : WA :=
  ⟨⟨b.l*x.l.pos/u,ceilW (b.h*x.l.neg) U⟩,⟨ceilW (b.h*x.h.pos) U,b.l*x.h.neg/u⟩⟩
def WC.turn (x y : WC) : WC :=
  ⟨((x.re.times y.re).minus (x.im.times y.im)).clip,
    ((x.re.times y.im).plus (x.im.times y.re)).clip⟩

def WB.series (x : WB) : WB := Id.run do
  let mut sl := u
  let mut sh := u
  let mut pl := u
  let mut ph := u
  for i in [1:57] do
    pl := pl*x.l/w (U*i)
    ph := ceilW (ph*x.h) (U*i)
    sl := sl+pl
    sh := sh+ph
  return ⟨sl,sh⟩

def argType (inputs : List Name) (result : Name) :=
  inputs.foldr (fun n t => mkForall `x .default (mkConst n) t) (mkConst result)
def argLambda (inputs : List Name) (rhs : Expr) :=
  inputs.foldr (fun n t => mkLambda `x .default (mkConst n) t) rhs

def compileF (name orig : Name) (inputs : List Name) (result : Name) (body : Expr) : CoreM Unit := do
  let ty := argType inputs result
  putDef name ty (argLambda inputs body)
  check (name ++ `ok) ty (mkConst orig) (mkConst name)

def compile : CoreM Unit := do
  let a := WC.from (mkBVar 0)
  let b := WC.from (mkBVar 1)
  compileF `TrackQuadrature.Fast.double ``phaseDouble [``C] ``C (a.turn a).toExpr
  compileF `TrackQuadrature.Fast.odd ``phaseOdd [``C,``C] ``C (b.turn a).toExpr
  compileF `TrackQuadrature.Fast.series ``B.expSum [``B] ``B (WB.series (WB.from (mkBVar 0))).toExpr
  compileF `TrackQuadrature.Fast.mass ``A.mass [``B,``A] ``A
    (WA.mass (WB.from (mkBVar 1)) (WA.from (mkBVar 0))).toExpr

end TrackQuadrature.Kernel
