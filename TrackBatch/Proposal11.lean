module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point11
import all TrackPower.Point11
public meta import TrackPower.Point11
public import TrackGrams.Radii11
import all TrackGrams.Radii11
public meta import TrackGrams.Radii11
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W11.radWord)
  TrackBatch.Forms.Generation.evaluate "11" ThreeSat.Window.band11.r ThreeSat.Window.band11.s ThreeSat.Window.band11.f.toNat (TrackPower.Dense.digit 52 w)
