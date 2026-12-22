module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point08
import all TrackPower.Point08
public meta import TrackPower.Point08
public import TrackGrams.Radii08
import all TrackGrams.Radii08
public meta import TrackGrams.Radii08
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W08.radWord)
  TrackBatch.Forms.Generation.evaluate "08" ThreeSat.Window.band08.r ThreeSat.Window.band08.s ThreeSat.Window.band08.f.toNat (TrackPower.Dense.digit 52 w)
