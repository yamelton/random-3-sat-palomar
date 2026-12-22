module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point04
import all TrackPower.Point04
public meta import TrackPower.Point04
public import TrackGrams.Radii04
import all TrackGrams.Radii04
public meta import TrackGrams.Radii04
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W04.radWord)
  TrackBatch.Forms.Generation.evaluate "04" ThreeSat.Window.band04.r ThreeSat.Window.band04.s ThreeSat.Window.band04.f.toNat (TrackPower.Dense.digit 52 w)
