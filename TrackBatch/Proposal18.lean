module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point18
import all TrackPower.Point18
public meta import TrackPower.Point18
public import TrackGrams.Radii18
import all TrackGrams.Radii18
public meta import TrackGrams.Radii18
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W18.radWord)
  TrackBatch.Forms.Generation.evaluate "18" ThreeSat.Window.band18.r ThreeSat.Window.band18.s ThreeSat.Window.band18.f.toNat (TrackPower.Dense.digit 52 w)
