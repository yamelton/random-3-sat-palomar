module
public import TrackBatch.FormsGenerator
import all TrackBatch.FormsGenerator
public meta import TrackBatch.FormsGenerator
public import TrackBatch.Proposal09
import all TrackBatch.Proposal09
public meta import TrackBatch.Proposal09
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

namespace PortTests.Sheets
open Lean TrackBatch TrackBatch.Forms TrackBatch.Forms.Generation
open TrackBatch.Index.Build

/-! Check a complete block of real and reflected beams with the original
weight predicates. A short odd block also exercises the unpaired last cell. -/
run_cmd Lean.Elab.Command.liftCoreM do
  let w ← readRaw (← readDefinition ``TrackHigh.W09.radWord)
  let v := radii (TrackPower.Dense.digit 52 w)
  let rows ← rearRows 200
  let terms := rows.map fun (e,m) => sheet v e m
  let bs := (← readDefinition (TrackMidpoint.Build.packGroups true)).appFn!.appArg!
  let rad := mkConst (radName "09")
  let _ ← block "sample" rad bs 0 terms
  let _ ← block "partial" rad bs 0 (terms.extract 0 17)
  let mut xs := cells 0 terms
  let mut count : Nat := 0
  for _ in [:terms.size] do
    let x := xs.appFn!.appArg!.appArg!
    if x.isAppOfArity ``reflected 2 then count := count + 1
    xs := xs.appArg!
  unless count == 100 do throwError "expected 100 reflected sheets, got {count}"
  IO.println s!"checked {count} reflected pairs"
  let fallback := reflectedExpr (sheetExpr 0) 0 0
  unless (← readRaw fallback) == 0 do throwError "invalid fallback"

#print axioms TrackBatch.Forms.Scale.checked
end PortTests.Sheets
