module
public import TrackStability.FirstI
import all TrackStability.FirstI
public meta import TrackStability.FirstI
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  for i in [23:50] do TrackStability.Compiler.runRow i
  TrackStability.Compiler.assemble 0 50 `TrackStability.checkedI

theorem TrackStability.passed039 :
    decide ((List.range 50).all ThreeSat.Stability.Check.testI = true) = true :=
  TrackStability.finishI TrackStability.checkedI

#print axioms TrackStability.passed039
