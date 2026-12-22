module
public import TrackStability.Compiler
import all TrackStability.Compiler
public meta import TrackStability.Compiler
@[expose] public section


set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  for i in [50:58] do TrackStability.Compiler.runRow i
  TrackStability.Compiler.assemble 50 8 `TrackStability.checkedJ

theorem TrackStability.passed043 :
    decide ((List.range 8).all ThreeSat.Stability.Check.testJ = true) = true :=
  TrackStability.finishJ TrackStability.checkedJ

#print axioms TrackStability.passed043
