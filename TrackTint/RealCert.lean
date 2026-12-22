module
public import TrackTint.Compiler
import all TrackTint.Compiler
public meta import TrackTint.Compiler
public import TrackTint.Inputs
import all TrackTint.Inputs
public meta import TrackTint.Inputs
public import TrackTint.RealData
import all TrackTint.RealData
public meta import TrackTint.RealData
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option pp.maxSteps 5000

namespace TrackTint

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.specialize 0 81 7 `TrackTint.markTable `TrackTint.realWords `TrackTint.realProgram
  Compiler.verify 0 81 7 `TrackTint.markTable `TrackTint.realWords
    `TrackTint.realProgram `TrackTint.realChecked 8

theorem real_ok (j : ℕ) (hj : j < 81) : RealRow j (realAt j) := by
  rw [realAt_eq j hj]
  exact real_row mark_ok realChecked realFits j hj

#print axioms real_ok

end TrackTint
