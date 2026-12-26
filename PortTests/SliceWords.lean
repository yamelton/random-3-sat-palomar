module
public import TrackBatch.WideTagged
import all TrackBatch.WideTagged
public meta import TrackBatch.WideTagged
public import TrackBatch.GridA1
import all TrackBatch.GridA1
public meta import TrackBatch.GridA1
public import TrackBatch.GridB1
import all TrackBatch.GridB1
public meta import TrackBatch.GridB1
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200
open Lean TrackBatch TrackBatch.Index.Build TrackBatch.Slices.Generation
/-! Exercise the final short block and check the readback used by the
following matrix products on both actual slice widths. -/
run_cmd Lean.Elab.Command.liftCoreM do
  for a in [true,false] do
    TrackBatch.Wide.Generation.Tagged.generate a false true 21 22 9
    let row := lineName a false true 21
    let mut folded := 0
    for j in [:9] do
      let e ← readDefinition (Name.num row j)
      let x := e.appFn!.appArg!
      if x.isAppOfArity ``TrackBatch.CertificateWord.restore 5 then folded := folded+1
      let w ← readRaw x
      let t ← readRaw e.appArg!
      unless Wide.mass (Slices.width a) w == t do throwError "bad word at {row}, column {j}"
    if folded == 0 then throwError "no packed cells"
    let n := row ++ `ok
    IO.println s!"{n}: packed {folded}/9 cells, axioms {← collectAxioms n}"
