module
import all Init.Data.Array.Basic
import all Init.Data.Range.Basic
public import KernelReduction
import all KernelReduction
public meta import KernelReduction
@[expose] public section


/-! Common definitions for independent kernel jobs. Use the same
accessibility conversion as KernelReduction and share the definitions
across jobs. This file does not decide any of the 79 equalities. -/
open Lean Conversion Conversion.WFConversion
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace K3Shards

def accessibleIds : List Nat := [4,5,6,7,10,12,16,26,27,30,33,34,35,36,61,71,117]

def tests (key : Name) : CoreM (List Name) := do
  let .defnInfo d ← getConstInfo key | throwError "Expected a definition {key}"
  bits d.value

def index : CoreM (List (Nat × Name)) := do
  let all ← tests `Random3SAT.checker
  let rest ← tests `Random3SAT.remaining
  unless all.length == 129 && rest.length == 79 && all.eraseDups.length == 129 &&
      all.filter rest.contains == rest do throwError "Checker changed"
  return (List.range' 1 all.length |>.zip all).filter (fun p => rest.contains p.2)

def prepare : CoreM Unit := do
  let env ← getEnv
  let mut done : NameMap Name := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name != `KernelReduction then continue
    for ci in data.constants do
      if (`Lifted).isPrefixOf ci.name then
        done := done.insert (ci.name.replacePrefix `Lifted .anonymous) ci.name
  unless done.contains `WellFounded.fix do throwError "Missing the initial recursion conversion"
  let keys := (← index).filterMap fun (i,n) => if accessibleIds.contains i then some n else none
  let (_,s) ← (keys.forM fun n => do
    let m ← visit n
    unless m == n || m == `Lifted ++ n do throw <| IO.userError s!"No conversion for {n}").run {env,done}
  for d in s.generated do addDecl d
  IO.println s!"Prepared {s.generated.size} declarations for {keys.length} tests."

def key (i : Nat) := Name.num `K3Shards.proof i

def prove (i : Nat) (expected : String) (wf : Bool) : CoreM Unit := do
  let some n := (← index).lookup i | throwError "Invalid shard {i}"
  unless Isolate.releaseName n == expected do throwError "Unexpected test {n}"
  let t ← IO.monoMsNow
  IO.println s!"Started {i} {n}"
  (← IO.getStdout).flush
  if wf && (← getEnv).contains (`Lifted ++ n) then
    let m := `Lifted ++ n
    let tmp := Name.num `K3Shards.reduced i
    let full := mkApp (mkConst m) (pick 0)
    let old := mkApp (mkConst m) (pick 1)
    let B := mkConst `Bool
    let T := mkConst `Bool.true
    addDecl (.thmDecl {name:=tmp, levelParams:=[], type:=yes full, value:=reflTrue})
    let heq := mkApp2 (mkConst `Eq.refl [.zero]) pickTy (pick 1)
    let eq := mkApp6 (mkConst `congrArg [.zero,.succ .zero]) pickTy B
      (pick 1) (pick 0) (mkConst m) heq
    let proof := mkApp6 (mkConst `Eq.trans [.succ .zero]) B old full T eq (mkConst tmp)
    addDecl (.thmDecl {name:=key i, levelParams:=[], type:=yes (mkConst n), value:=proof})
  else
    addDecl (.thmDecl {name:=key i, levelParams:=[], type:=yes (mkConst n), value:=reflTrue})
  validate (← getEnv) (key i)
  IO.println s!"Verified {i} {n} in {(← IO.monoMsNow) - t} ms"

end K3Shards

run_cmd Lean.Elab.Command.liftCoreM K3Shards.prepare

