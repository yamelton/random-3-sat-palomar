module
public import TrackBatch.FormsProposal
import all TrackBatch.FormsProposal
public meta import TrackBatch.FormsProposal
public import TrackPower.Point17
import all TrackPower.Point17
public meta import TrackPower.Point17
public import TrackGrams.Radii17
import all TrackGrams.Radii17
public meta import TrackGrams.Radii17
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W17.radWord)
  TrackBatch.Forms.Generation.evaluate "17" ThreeSat.Window.band17.r ThreeSat.Window.band17.s ThreeSat.Window.band17.f.toNat (TrackPower.Dense.digit 52 w)
