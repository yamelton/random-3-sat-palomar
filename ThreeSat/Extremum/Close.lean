module
public import MeasurePort
public import ThreeSat.Extremum.Bias
import all ThreeSat.Extremum.Bias
public import ThreeSat.Weak.Coordinates
import all ThreeSat.Weak.Coordinates
@[expose] public section


/-! Compact coordinates for the prior. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


open ThreeSat.Weak

@[fun_prop] theorem closed_m : Measurable closedMsg :=
  msg_inducing.continuous.measurable

def reopen (t : UnitInterval) : Msg :=
  ⟨if t.val < 1 then t.val else 0, by
    split
    next ht => exact ⟨t.2.1,ht⟩
    next => exact ⟨le_rfl,zero_lt_one⟩⟩

@[fun_prop] theorem reopen_m : Measurable reopen := by
  unfold reopen
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_subtype_coe measurable_const

@[simp] theorem reopen_closed (z : Msg) : reopen (closedMsg z) = z := by
  ext
  simp [reopen,closedMsg,z.2.2]

theorem msg_ext {μ ν : Measure Msg} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ i, moment μ i = moment ν i) : μ = ν := by
  haveI : IsProbabilityMeasure (μ.map closedMsg) :=
    Measure.isProbabilityMeasure_map closed_m.aemeasurable
  haveI : IsProbabilityMeasure (ν.map closedMsg) :=
    Measure.isProbabilityMeasure_map closed_m.aemeasurable
  have hh : μ.map closedMsg = ν.map closedMsg := by
    apply powers.ext
    intro i
    rw [integral_map closed_m.aemeasurable (powers.cont _).measurable.aestronglyMeasurable,
      integral_map closed_m.aemeasurable (powers.cont _).measurable.aestronglyMeasurable]
    exact he i
  have hx := congrArg (Measure.map reopen) hh
  simpa only [Measure.map_map reopen_m closed_m,show reopen ∘ closedMsg = id
    from funext reopen_closed,Measure.map_id] using hx

theorem general {E : Experiment} (h : E.Calibrated) {f : Msg → ℝ} (hf : Measurable f)
    (hi : Integrable f E.prior) : Mean E.law (fun p => (X p-x p)*f p.1) 0 := by
  have hi' := (mean_pull measurable_fst (show E.law.map Prod.fst = E.prior from rfl)
    (Mean.of_int hi)).integrable
  have he := test_zero (μ := E.law) powers (X_meas.sub x_meas)
    (fun p => by simp only [Pi.sub_apply]; linarith only [(Xr p).1,(xr p).2])
    (closed_m.comp measurable_fst) (Experiment.orthogonal h) (hf.comp reopen_m)
  simpa only [Function.comp_apply,reopen_closed] using! he (by
    simp only [Function.comp_apply,reopen_closed]; exact hi')

abbrev Duo := Point × Point

def tags (w : Duo) : Square := (closedMsg w.1.1,closedMsg w.2.1)
def pair (w : Duo) := (liftPre w.1,liftPre w.2)
def first (p : UnitInterval) : Factor :=
  ⟨1-(reopen p).val,sub_pos.mpr (reopen p).2.2,sub_le_self _ (reopen p).2.1⟩

@[fun_prop] theorem tags_m : Measurable tags := by unfold tags; fun_prop
@[fun_prop] theorem pair_m : Measurable pair := by unfold pair; fun_prop
@[fun_prop] theorem first_m : Measurable first := by
  unfold first; apply Measurable.subtype_mk
  exact measurable_const.sub (measurable_subtype_coe.comp reopen_m)

variable {E : Experiment}

theorem duo_test {f : Duo → ℝ} (hf : Measurable f) (hn : ∀ p, -1 ≤ f p)
    (he : ∀ i j : ℕ, Mean (E.law.prod E.law)
      (fun p => f p * (x p.1^i*x p.2^j)) 0)
    {g : Pair → ℝ} (hg : Measurable g)
    (hi : Integrable (fun p => g (pair p)) (E.law.prod E.law)) :
    Mean (E.law.prod E.law) (fun p => f p * g (pair p)) 0 := by
  let v (z : Square) := g (first z.1,first z.2)
  have hv : Measurable v := by unfold v; fun_prop
  have hw (p : Duo) : v (tags p) = g (pair p) := by
    unfold v tags first
    simp only [reopen_closed]; rfl
  have hh := test_zero (μ := E.law.prod E.law) Weak.mixed hf hn tags_m
    (fun i => he i.1 i.2) hv (by simp_rw [hw]; exact hi)
  simpa only [hw] using hh

end ThreeSat.Extremum
