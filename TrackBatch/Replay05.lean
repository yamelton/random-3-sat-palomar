module
public import TrackBatch.FormsRoundProgram
import all TrackBatch.FormsRoundProgram
public meta import TrackBatch.FormsRoundProgram
public import TrackBatch.FormsSheetsProgram
import all TrackBatch.FormsSheetsProgram
public meta import TrackBatch.FormsSheetsProgram
public import TrackBatch.Proposal05
import all TrackBatch.Proposal05
public meta import TrackBatch.Proposal05
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W05.radWord)
  TrackBatch.Forms.Generation.Sheets.sheets "05" ThreeSat.Window.band05.s (TrackPower.Dense.digit 52 w)

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackBatch.Forms.Generation.Round.replay "05" ThreeSat.Window.band05.r ThreeSat.Window.band05.s ThreeSat.Window.band05.f.toNat

#print axioms TrackBatch.Forms.form05.parts.ok
#print axioms TrackBatch.Forms.form05.words.ok
