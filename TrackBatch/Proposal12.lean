module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point12
import all TrackPower.Point12
public meta import TrackPower.Point12
public import TrackGrams.Radii12
import all TrackGrams.Radii12
public meta import TrackGrams.Radii12
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W12.radWord)
  TrackBatch.Forms.Generation.evaluate "12" ThreeSat.Window.band12.r ThreeSat.Window.band12.s ThreeSat.Window.band12.f.toNat (TrackPower.Dense.digit 52 w)
