module
public import TrackPower.VerifiedVectors
import all TrackPower.VerifiedVectors
public meta import TrackPower.VerifiedVectors
@[expose] public section


namespace TrackPower.Moment
open Lean ThreeSat Packet Reference Generate
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  let s := mkConst ``TrackPower.Moment.Vector
  let q := listTy (mkConst ``Ends)
  let g := mkApp (mkConst ``line) (mkConst ``C)
  let nm := `TrackPower.Moment.P
  constant nm q (outLit (line cols pole))
  verify (nm ++ `ok) q (mkApp g (mkConst ``pole)) (mkConst nm)
  literalMap `TrackPower.Moment.T s q g (mkConst ``R) outLit (line cols) rows 3

theorem data_eq : Prior.initial = restore P T :=
  encoded _ _ _ _ C.ok R.ok P.ok T.ok

#print axioms data_eq
end TrackPower.Moment

