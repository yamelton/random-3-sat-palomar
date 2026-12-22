module
public import TrackBatch.FormsRoundProgram
import all TrackBatch.FormsRoundProgram
public meta import TrackBatch.FormsRoundProgram
public import TrackBatch.FormsSheetsProgram
import all TrackBatch.FormsSheetsProgram
public meta import TrackBatch.FormsSheetsProgram
public import TrackBatch.Proposal04
import all TrackBatch.Proposal04
public meta import TrackBatch.Proposal04
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W04.radWord)
  TrackBatch.Forms.Generation.Sheets.sheets "04" ThreeSat.Window.band04.s (TrackPower.Dense.digit 52 w)

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackBatch.Forms.Generation.Round.replay "04" ThreeSat.Window.band04.r ThreeSat.Window.band04.s ThreeSat.Window.band04.f.toNat

#print axioms TrackBatch.Forms.form04.parts.ok
#print axioms TrackBatch.Forms.form04.words.ok
