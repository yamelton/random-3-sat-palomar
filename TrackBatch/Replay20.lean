module
public import TrackBatch.FormsRoundProgram
import all TrackBatch.FormsRoundProgram
public meta import TrackBatch.FormsRoundProgram
public import TrackBatch.Proposal20
import all TrackBatch.Proposal20
public meta import TrackBatch.Proposal20
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W20.radWord)
  TrackBatch.Forms.Generation.sheets "20" ThreeSat.Window.band20.s (TrackPower.Dense.digit 52 w)

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackBatch.Forms.Generation.Round.replay "20" ThreeSat.Window.band20.r ThreeSat.Window.band20.s ThreeSat.Window.band20.f.toNat

#print axioms TrackBatch.Forms.form20.parts.ok
#print axioms TrackBatch.Forms.form20.words.ok
