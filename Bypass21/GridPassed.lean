module
public import Bypass21.GridData
import all Bypass21.GridData
public meta import Bypass21.GridData
@[expose] public section

namespace Bypass21.Grid
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
run_cmd Lean.Elab.Command.liftCoreM do
  let t ← IO.monoMsNow
  TrackTint.Build.prove `Bypass21.Grid.verified (Lean.mkConst ``test) 1775 5
  IO.println s!"Checked all supplemental majorants in {(← IO.monoMsNow)-t} ms."
theorem passed : Passed := verified
#print axioms passed
end Bypass21.Grid
