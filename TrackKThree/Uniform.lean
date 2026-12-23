module
public import TrackKThree.Pivot
import all TrackKThree.Pivot
public meta import TrackKThree.Pivot
public import SurveyLink.Window
import all SurveyLink.Window
public meta import SurveyLink.Window
@[expose] public section


/-! Specialize the two-arity auxiliary proofs to their 3-SAT applications.
Every generated declaration has the original type specialized to arity three.
Reducing the explicit case split removes the 4-SAT certificates from the proof.
All resulting terms are submitted to Lean.addDecl. -/

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
namespace TrackKThree.Uniform

def specialized : List Name := [
  `SPA.Global.small_data_ok, `SPA.Global.panel_input_facts, `SPA.Global.small_moment_input,
  `SPA.Global.groupBox_present, `SPA.Global.panel_upper_positive, `SPA.Global.small_density_range,
  `SPA.Global.panel_scale_pos, `SPA.Global.panel_moment_bound, `SPA.Global.small_rate_frame,
  `SPA.Global.panel_weight_pos, `SPA.Global.small_panel_contraction,
  `SurveyPropagation.small_mean_positive, `SurveyPropagation.smallPanel,
  `SurveyPropagation.small_region_of_orbits, `SurveyPropagation.panel_residual_budget,
  `SPA.Global.small_orbit_rows, `SurveyPropagation.small_orbits]

def clients : List Name := [
  `ThreeSat.Link.panel_mem, `ThreeSat.Link.weight_bound, `ThreeSat.Link.selected_dominates,
  `ThreeSat.Link.pivot_score, `ThreeSat.Link.survey_contraction, `ThreeSat.Link.err_le,
  `ThreeSat.Link.pair_le, `ThreeSat.Link.upper_moment,
  `TrackKThree.Pivot.families, `TrackKThree.Pivot.pivot_bound, `TrackKThree.Pivot.slope_min]

def target (n : Name) : Name := `TrackKThree.AtThree ++ n

def parameters : Array Expr :=
  let k := mkNatLit 3
  let eq (j : Expr) := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat) k j
  let r := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) k
  #[k,mkApp3 (mkConst `Or.inl) (eq k) (eq (mkNatLit 4)) r]

def restrict (e : Expr) : Expr :=
  e.replace fun a =>
    if a.isAppOfArity `Or.casesOn 6 then
      let xs := a.getAppArgs
      if xs[3]!.isAppOfArity `Or.inl 3 then some (xs[4]!.beta #[xs[3]!.appArg!]) else none
    else if a.isAppOfArity `Or.rec 6 then
      let xs := a.getAppArgs
      if xs[5]!.isAppOfArity `Or.inl 3 then some (xs[3]!.beta #[xs[5]!.appArg!]) else none
    else none

def rewrite (e : Expr) : Expr :=
  e.replace fun a =>
    if a.isApp && a.appFn!.isApp then
      match a.appFn!.appFn! with
      | .const n [] => if specialized.contains n then some (mkConst (target n)) else none
      | _ => none
    else none

def make (n : Name) (special : Bool) : CoreM Unit := do
  let ci ← getConstInfo n
  let some val := ci.value? true | throwError "No proof term at {n}"
  unless ci.levelParams.isEmpty do throwError "Polymorphic source {n}"
  let mut ty := ci.type
  let mut proof := val
  if special then
    if n == `SurveyPropagation.small_orbits then
      let .thmInfo th ← getConstInfo `SPA.Global.small_orbits_of_image | throwError "Missing orbit lemma"
      proof := th.value.beta #[mkConst `SPA.Global.Reference.real_orbit_image]
    ty := ty.bindingBody!.instantiate1 parameters[0]!
    ty := ty.bindingBody!.instantiate1 parameters[1]!
    proof := proof.beta parameters
    proof := restrict proof
  ty := rewrite ty
  proof := rewrite proof
  for d in proof.getUsedConstants do
    if specialized.contains d || [`SPA.Global.four_checked_tests,`SPA.Global.four_input_tests,
        `SPA.Global.four_entry_and_invariance].contains d then
      throwError "Still refers to {d} in {n}"
  match ci with
  | .thmInfo _ =>
    addDecl <| .thmDecl {name:=target n,levelParams:=[],type:=ty,value:=proof}
  | .defnInfo d =>
    addDecl <| .defnDecl {name:=target n,levelParams:=[],type:=ty,value:=proof,hints:=d.hints,safety:=.safe}
  | _ => throwError "Unexpected declaration type at {n}"
  IO.println s!"Checked {target n}."

def build : CoreM Unit := do
  for n in specialized do make n true
  for n in clients do make n false

def rules : List (Name × Name) :=
  [(`SurveyPropagation.three_sharper_bracket,`TrackKThree.Pivot.three_sharper_bracket),
   (`ThreeSat.Link.positive_to_right,`TrackKThree.Pivot.positive_to_right),
   (`ThreeSat.Link.slope_bound,`TrackKThree.Pivot.slope_bound)] ++
  clients.map (fun n => (n,target n))

run_cmd Lean.Elab.Command.liftCoreM build

end TrackKThree.Uniform
