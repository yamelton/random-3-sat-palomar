module
public import TrackQuadrature.Header
import all TrackQuadrature.Header
public import TrackQuadrature.Damp
import all TrackQuadrature.Damp
@[expose] public section


/-! Helper for exact kernel replays. Computed values merely suggest
literals. Each equality must pass addDecl with an Eq.refl proof. -/
namespace TrackQuadrature.Kernel
open Lean SPA
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def nat := mkRawNatLit
def univ := Level.succ .zero
def listType (t : Expr) := mkApp (mkConst ``List [Level.zero]) t
def nilE (t : Expr) := mkApp (mkConst ``List.nil [.zero]) t
def consE (t a l : Expr) := mkApp3 (mkConst ``List.cons [.zero]) t a l
def list (t : Name) (xs : List Expr) :=
  xs.foldr (consE (mkConst t)) (nilE (mkConst t))
def bE (a : B) := mkApp2 (mkConst ``B.mk) (nat a.l) (nat a.h)
def dE (a : D) := mkApp2 (mkConst ``D.mk) (nat a.p) (nat a.n)
def aE (a : A) := mkApp2 (mkConst ``A.mk) (dE a.l) (dE a.h)
def cE (a : C) := mkApp2 (mkConst ``C.mk) (aE a.re) (aE a.im)
def mE (a : M) := mkApp3 (mkConst ``M.mk) (bE a.mass) (bE a.root) (cE a.base)
def pointE (p : Point) := mkApp2 (mkConst ``Point.mk) (bE p.x) (bE p.w)
def headerE (a : Header) :=
  mkApp5 (mkConst ``Header.mk) (list ``M (a.ms.map mE)) (bE a.ey) (bE a.ey2)
    (bE a.clause) (bE a.field)

def eqT (t lhs rhs : Expr) := mkApp3 (mkConst ``Eq [univ]) t lhs rhs
def refl (t y : Expr) := mkApp2 (mkConst ``Eq.refl [univ]) t y

def timed {α} (name : Name) (f : CoreM α) : CoreM α := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let y ← f
  IO.println s!"{name} in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats"
  (← IO.getStdout).flush
  return y

def putDef (n : Name) (t rhs : Expr) : CoreM Unit := do
  addDecl (.defnDecl {name:=n,levelParams:=[],type:=t,value:=rhs,hints:=.regular 24,safety:=.safe})

def prove (n : Name) (t proof : Expr) : CoreM Unit := do
  addDecl (.thmDecl {name:=n,levelParams:=[],type:=t,value:=proof})

def check (n : Name) (t lhs rhs : Expr) : CoreM Unit := timed n do
  prove n (eqT t lhs rhs) (refl t rhs)

def yes (n : Name) (lhs : Expr) := check n (mkConst ``Bool) lhs (mkConst ``Bool.true)

def lit (n : Name) (t lhs rhs : Expr) : CoreM Unit := do
  putDef n t rhs
  check (n ++ `eq) t lhs (mkConst n)
end TrackQuadrature.Kernel
