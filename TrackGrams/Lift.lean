module
public import TrackGrams.DataPrep
import all TrackGrams.DataPrep
public import TrackGrams.Table
import all TrackGrams.Table
public import TrackGrams.Frame
import all TrackGrams.Frame
@[expose] public section


namespace TrackGrams.Accessibility
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

/-- Extend the earlier conservative replacement of well-founded recursion. -/
def extend (tests : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut done : NameMap Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`TrackGrams).isPrefixOf mod then continue
    for ci in data.constants do
      if (`TrackGrams.Accessible).isPrefixOf ci.name then
        done := done.insert (ci.name.replacePrefix `TrackGrams.Accessible .anonymous) ci.name
  done := done.insert `WellFounded.fix `TrackGrams.Accessible.WellFounded.fix
  let (_,s) ← (tests.forM (fun n => do
    let m ← visit n
    if m == n then
      let some d := env.find? n | throw <| IO.userError s!"Unknown test {n}"
      let us := d.levelParams.map Level.param
      let type := Expr.forallE `q pickTy d.type .default
      let value := Expr.lam `q pickTy (mkConst n us) .default
      push (.defnDecl {name:=`TrackGrams.Accessible ++ n, levelParams:=d.levelParams, type, value, hints:=.regular 1, safety:=.safe}))).run {env,done}
  for d in s.generated do addDecl d

def reduced (n : Name) : Expr := mkApp (mkConst (`TrackGrams.Accessible ++ n)) (pick 0)

def checked (tag typeName test : Name) : CoreM Unit := do
  let alt := reduced test
  let typ := mkConst typeName
  let valid := mkApp2 (mkConst `TrackGrams.Table.Valid) typ (mkConst test)
  let validAlt := mkApp2 (mkConst `TrackGrams.Table.Valid) typ alt
  let .ok t := Kernel.check (← getEnv) {} valid
    | throwError "Malformed type for transferred check"
  let eq := mkApp3 (mkConst `Eq [.succ .zero]) t validAlt valid
  addDecl (.thmDecl {name:=tag ++ `test_eq, levelParams:=[], type:=eq,value:=mkApp2 (mkConst `Eq.refl [.succ .zero]) t valid})

end TrackGrams.Accessibility

