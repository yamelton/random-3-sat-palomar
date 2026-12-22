module
public import Lean
public import TrackReference.Codec
import all TrackReference.Codec
public meta import TrackReference.Codec
@[expose] public section


namespace TrackReference.Packet
open Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def strings := mkConst `String
def ints := mkConst `Int
def lst (t : Expr) := mkApp (mkConst `List [.zero]) t
def nilE (t : Expr) := mkApp (mkConst `List.nil [.zero]) t
def consE (t x l : Expr) := mkApp3 (mkConst `List.cons [.zero]) t x l
def asList (t : Expr) (xs : Array Expr) := xs.foldr (consE t) (nilE t)

def eq (ty lhs rhs : Expr) := mkApp3 (mkConst `Eq [.succ .zero]) ty lhs rhs
def refl (ty x : Expr) := mkApp2 (mkConst `Eq.refl [.succ .zero]) ty x

def sint (w : Int) : Expr :=
  match w with
  | .ofNat n => mkApp (mkConst `Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst `Int.negSucc) (mkRawNatLit n)

def define (name : Name) (ty body : Expr) : CoreM Expr := do
  addDecl (.defnDecl {
    name:=name, levelParams:=[], type:=ty, value:=body,
    hints:=.regular 1, safety:=.safe})
  return mkConst name

def certify (name : Name) (ty proof : Expr) : CoreM Expr := do
  addDecl (.thmDecl {name:=name,levelParams:=[],type:=ty,value:=proof})
  return mkConst name

def note (name : Name) (t h : Nat) : CoreM Unit := do
  IO.println s!"{name} in {(← IO.monoMsNow)-t} ms {(← IO.getNumHeartbeats)-h} hb"
  (← IO.getStdout).flush

def source (n : Name) : CoreM String := do
  let .defnInfo d ← getConstInfo n | throwError "expected definition {n}"
  let e := d.value.find? fun e =>
    match e with
    | .lit (.strVal s) => s.length > 10000
    | _ => false
  let some (.lit (.strVal s)) := e | throwError "no table in {n}"
  return s

end TrackReference.Packet
