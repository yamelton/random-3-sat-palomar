module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point07
import all TrackPower.Point07
public meta import TrackPower.Point07
public import TrackGrams.Radii07
import all TrackGrams.Radii07
public meta import TrackGrams.Radii07
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W07.radWord)
  TrackBatch.Forms.Generation.evaluate "07" ThreeSat.Window.band07.r ThreeSat.Window.band07.s ThreeSat.Window.band07.f.toNat (TrackPower.Dense.digit 52 w)
