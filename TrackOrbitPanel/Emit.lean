module
public import TrackOrbitPanel.Word
import all TrackOrbitPanel.Word
@[expose] public section


/-! Helpers for writing closed numeral tables from candidate data. The
subsequent theorems check the values, independently of these generators. -/
namespace OrbitPanel.Emit
open Lean
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- All values must be closed terms of a common type. Use a balanced
conditional tree so a point lookup needs only logarithmically many branches. -/
def lookup (type : Expr) (values : Array Expr) : Expr :=
  let rec tree (start len fuel : Nat) : Expr :=
    match fuel with
    | 0 => values[start]!
    | f+1 =>
      if len ≤ 1 then values[start]! else
      let left := len/2
      let cond := mkApp2 (mkConst `Nat.ble) (mkRawNatLit (start+left)) (mkBVar 0)
      mkApp4 (mkConst `cond [.succ .zero]) type cond
        (tree (start+left) (len-left) f) (tree start left f)
  mkLambda `i .default (mkConst `Nat) (tree 0 values.size (values.size.log2+1))

def numbers (a : Array Nat) := lookup (mkConst `Nat) (a.map mkRawNatLit)

def checked (name : Name) (test : Expr) : CoreM Unit := do
  let t ← IO.monoMsNow
  let b := mkConst `Bool
  let y := mkConst `Bool.true
  addDecl (.thmDecl {
    name,levelParams:=[],
    type:=mkApp3 (mkConst `Eq [.succ .zero]) b test y,
    value:=mkApp2 (mkConst `Eq.refl [.succ .zero]) b y})
  IO.println s!"Kernel checked {name} in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

end OrbitPanel.Emit

