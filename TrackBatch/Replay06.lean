module
public import TrackBatch.FormsRoundProgram
import all TrackBatch.FormsRoundProgram
public meta import TrackBatch.FormsRoundProgram
public import TrackBatch.Proposal06
import all TrackBatch.Proposal06
public meta import TrackBatch.Proposal06
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W06.radWord)
  TrackBatch.Forms.Generation.sheets "06" ThreeSat.Window.band06.s (TrackPower.Dense.digit 52 w)

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackBatch.Forms.Generation.Round.replay "06" ThreeSat.Window.band06.r ThreeSat.Window.band06.s ThreeSat.Window.band06.f.toNat

#print axioms TrackBatch.Forms.form06.parts.ok
#print axioms TrackBatch.Forms.form06.words.ok
