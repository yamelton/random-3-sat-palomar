module
public import TrackBatch.FormsRoundProgram
import all TrackBatch.FormsRoundProgram
public meta import TrackBatch.FormsRoundProgram
public import TrackBatch.FormsSheetsProgram
import all TrackBatch.FormsSheetsProgram
public meta import TrackBatch.FormsSheetsProgram
public import TrackBatch.Proposal18
import all TrackBatch.Proposal18
public meta import TrackBatch.Proposal18
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option exponentiation.threshold 1024

run_cmd Lean.Elab.Command.liftCoreM do
  let w ← TrackBatch.Index.Build.readRaw (← TrackBatch.Index.Build.readDefinition ``TrackHigh.W18.radWord)
  TrackBatch.Forms.Generation.Sheets.sheets "18" ThreeSat.Window.band18.s (TrackPower.Dense.digit 52 w)

run_cmd Lean.Elab.Command.liftCoreM <|
  TrackBatch.Forms.Generation.Round.replay "18" ThreeSat.Window.band18.r ThreeSat.Window.band18.s ThreeSat.Window.band18.f.toNat

#print axioms TrackBatch.Forms.form18.parts.ok
#print axioms TrackBatch.Forms.form18.words.ok
