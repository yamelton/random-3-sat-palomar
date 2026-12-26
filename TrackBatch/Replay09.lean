module
public import TrackBatch.FormsRoundProgram
import all TrackBatch.FormsRoundProgram
public meta import TrackBatch.FormsRoundProgram
public import TrackBatch.Proposal09
import all TrackBatch.Proposal09
public meta import TrackBatch.Proposal09
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W09.radWord)
  TrackBatch.Forms.Generation.sheets "09" ThreeSat.Window.band09.s (TrackPower.Dense.digit 52 w)

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackBatch.Forms.Generation.Round.replay "09" ThreeSat.Window.band09.r ThreeSat.Window.band09.s ThreeSat.Window.band09.f.toNat

#print axioms TrackBatch.Forms.form09.parts.ok
#print axioms TrackBatch.Forms.form09.words.ok
