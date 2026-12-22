module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point15
import all TrackPower.Point15
public meta import TrackPower.Point15
public import TrackGrams.Radii15
import all TrackGrams.Radii15
public meta import TrackGrams.Radii15
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W15.radWord)
  TrackBatch.Forms.Generation.evaluate "15" ThreeSat.Window.band15.r ThreeSat.Window.band15.s ThreeSat.Window.band15.f.toNat (TrackPower.Dense.digit 52 w)
