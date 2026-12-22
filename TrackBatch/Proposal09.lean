module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point09
import all TrackPower.Point09
public meta import TrackPower.Point09
public import TrackGrams.Radii09
import all TrackGrams.Radii09
public meta import TrackGrams.Radii09
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W09.radWord)
  TrackBatch.Forms.Generation.evaluate "09" ThreeSat.Window.band09.r ThreeSat.Window.band09.s ThreeSat.Window.band09.f.toNat (TrackPower.Dense.digit 52 w)
