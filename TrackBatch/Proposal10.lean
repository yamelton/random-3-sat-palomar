module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point10
import all TrackPower.Point10
public meta import TrackPower.Point10
public import TrackGrams.Radii10
import all TrackGrams.Radii10
public meta import TrackGrams.Radii10
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W10.radWord)
  TrackBatch.Forms.Generation.evaluate "10" ThreeSat.Window.band10.r ThreeSat.Window.band10.s ThreeSat.Window.band10.f.toNat (TrackPower.Dense.digit 52 w)
