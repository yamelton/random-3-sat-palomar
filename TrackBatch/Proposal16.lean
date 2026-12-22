module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point16
import all TrackPower.Point16
public meta import TrackPower.Point16
public import TrackGrams.Radii16
import all TrackGrams.Radii16
public meta import TrackGrams.Radii16
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W16.radWord)
  TrackBatch.Forms.Generation.evaluate "16" ThreeSat.Window.band16.r ThreeSat.Window.band16.s ThreeSat.Window.band16.f.toNat (TrackPower.Dense.digit 52 w)
