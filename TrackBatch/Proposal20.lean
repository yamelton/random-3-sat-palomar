module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point20
import all TrackPower.Point20
public meta import TrackPower.Point20
public import TrackGrams.Radii20
import all TrackGrams.Radii20
public meta import TrackGrams.Radii20
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W20.radWord)
  TrackBatch.Forms.Generation.evaluate "20" ThreeSat.Window.band20.r ThreeSat.Window.band20.s ThreeSat.Window.band20.f.toNat (TrackPower.Dense.digit 52 w)
