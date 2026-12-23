module
import all Init.Data.String.Iterate
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.Array.Basic
import all Init.Data.Range.Basic
public import TrackPanels.Certifier
import all TrackPanels.Certifier
public meta import TrackPanels.Certifier
public import Shards.Scalar
import all Shards.Scalar
public meta import Shards.Scalar
@[expose] public section


/-! The row inequalities, profile sum and previously certified segment tests. -/
namespace TrackPanels
open Lean Certifier
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  prepare
  for i in [0:40] do verify 3 i
  finish 3 40 `TrackPanels.rows3
  for i in [0:16] do verify 4 i
  finish 4 16 `TrackPanels.rows4
  reuseShape
  check `TrackPanels.famThree (mkApp (mkConst `TrackPanels.familyTest) (mkRawNatLit 3))
  check `TrackPanels.famFour (mkApp (mkConst `TrackPanels.familyTest) (mkRawNatLit 4))

run_cmd Lean.Elab.Command.liftCoreM <| K3Shards.scalar `TrackPanels.tickTotal `TrackPanels.tickChecked

theorem v3 : Valid 3 := validFor 3 (Or.inl rfl) famThree rows3
theorem v4 : Valid 4 := validFor 4 (Or.inr rfl) famFour rows4
theorem verifiedProfile : Profile :=
  ⟨ticksFor 3 rows3,ticksFor 4 rows4,tickChecked,of_decide_eq_true shapeChecked⟩

theorem passed025 :
    decide ((List.range 40).all (SPA.Global.domainTest 3)=true ∧
      (List.range 16).all (SPA.Global.domainTest 4)=true) = true :=
  domainEvidence v3 v4

#print axioms v3
#print axioms v4
#print axioms verifiedProfile
#print axioms passed025
end TrackPanels
