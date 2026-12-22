module
public import Lean
@[expose] public section


/-! Build a balanced selector for a nonempty array of closed expressions.
Every subtree is a closed lambda. At each application only one test and
one recursive branch need reduction. The caller verifies the outputs. -/
namespace TrackSlope.Lookup
open Lean

def tree (ty : Expr) (rows : Array Expr) : Nat → Nat → Nat → Expr
  | 0,start,_ => mkLambda `i .default (mkConst ``Nat) rows[start]!
  | fuel+1,start,n =>
    if n < 2 then mkLambda `i .default (mkConst ``Nat) rows[start]! else
    let m := n / 2
    let i := mkBVar 0
    let test := mkApp2 (mkConst ``Nat.ble) (mkRawNatLit (start+m)) i
    let l := tree ty rows fuel start m
    let r := tree ty rows fuel (start+m) (n-m)
    let body := mkApp4 (mkConst ``Bool.rec [.succ .zero])
      (mkLambda `z .default (mkConst ``Bool) ty) (mkApp l i) (mkApp r i) test
    mkLambda `i .default (mkConst ``Nat) body

def define (name : Name) (ty : Expr) (rows : Array Expr) : CoreM Unit := do
  if rows.isEmpty then throwError "Selector requires at least one entry."
  let body := tree ty rows rows.size 0 rows.size
  let t := mkForall `i .default (mkConst ``Nat) ty
  addDecl (.defnDecl {name:=name,levelParams:=[],type:=t,value:=body,hints:=.regular 24,safety:=.safe})

def numbers (name root : Name) (n : Nat) : CoreM Unit :=
  define name (mkConst ``Nat) ((Array.range n).map (fun i => mkConst (.num root i)))

end TrackSlope.Lookup
