module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point19
import all TrackPower.Point19
public meta import TrackPower.Point19
public import TrackGrams.Radii19
import all TrackGrams.Radii19
public meta import TrackGrams.Radii19
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W19.radWord)
  TrackBatch.Forms.Generation.evaluate "19" ThreeSat.Window.band19.r ThreeSat.Window.band19.s ThreeSat.Window.band19.f.toNat (TrackPower.Dense.digit 52 w)
