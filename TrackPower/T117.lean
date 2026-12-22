module
public import TrackPower.Charges
import all TrackPower.Charges
public meta import TrackPower.Charges
public import TrackPower.VerifiedTable
import all TrackPower.VerifiedTable
public meta import TrackPower.VerifiedTable
@[expose] public section


namespace TrackPower.Moment
open Lean ThreeSat Packet Reference Generate
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def packB (x : B) :=
  mkApp2 (mkConst ``B.mk)
    (mkApp2 (mkConst ``TrackStability.Z.mk) (mkRawNatLit x.c.p) (mkRawNatLit x.c.n))
    (mkRawNatLit x.e)

noncomputable def charges := left.toList.zip T

run_cmd Lean.Elab.Command.liftCoreM do
  let q := listTy (mkConst ``Ends)
  let a := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Mark) q
  let b := mkConst ``B
  let g := mkApp (mkConst ``price) (mkConst ``P)
  let p := line cols pole
  let t := rows.map (line cols)
  literalMap `TrackPower.Moment.payments a b g (mkConst ``charges)
    packB (price p) (left.toList.zip t) 3

theorem passed117 : decide (Prior.coarse Prior.initial left right = true) = true :=
  sufficient P T payments data_eq (by decide +kernel) payments.ok
    (by decide +kernel) (by decide +kernel)

#print axioms passed117
end TrackPower.Moment

