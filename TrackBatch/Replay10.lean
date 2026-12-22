module
public import TrackBatch.FormsRoundProgram
import all TrackBatch.FormsRoundProgram
public meta import TrackBatch.FormsRoundProgram
public import TrackBatch.Proposal10
import all TrackBatch.Proposal10
public meta import TrackBatch.Proposal10
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W10.radWord)
  TrackBatch.Forms.Generation.sheets "10" ThreeSat.Window.band10.s (TrackPower.Dense.digit 52 w)

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackBatch.Forms.Generation.Round.replay "10" ThreeSat.Window.band10.r ThreeSat.Window.band10.s ThreeSat.Window.band10.f.toNat

#print axioms TrackBatch.Forms.form10.parts.ok
#print axioms TrackBatch.Forms.form10.words.ok
