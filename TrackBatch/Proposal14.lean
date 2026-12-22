module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point14
import all TrackPower.Point14
public meta import TrackPower.Point14
public import TrackGrams.Radii14
import all TrackGrams.Radii14
public meta import TrackGrams.Radii14
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W14.radWord)
  TrackBatch.Forms.Generation.evaluate "14" ThreeSat.Window.band14.r ThreeSat.Window.band14.s ThreeSat.Window.band14.f.toNat (TrackPower.Dense.digit 52 w)
