module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point05
import all TrackPower.Point05
public meta import TrackPower.Point05
public import TrackGrams.Radii05
import all TrackGrams.Radii05
public meta import TrackGrams.Radii05
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W05.radWord)
  TrackBatch.Forms.Generation.evaluate "05" ThreeSat.Window.band05.r ThreeSat.Window.band05.s ThreeSat.Window.band05.f.toNat (TrackPower.Dense.digit 52 w)
