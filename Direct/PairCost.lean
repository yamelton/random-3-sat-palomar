module
public import Direct.Union
import all Direct.Union
@[expose] public section


/-! Two warning fields have an integrable logarithmic cost as soon
as the clause logarithm is integrable. This requires no inverse moment. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat.Upper (moments row response signMoment gapMoment)
open OAI.FixedClauseThreshold (limitingCenter)

open ThreeSat ThreeSat.Tree ProbabilityTheory

theorem pair_charge {ν : Survey} (hi : Integrable clauseLog (triples ν)) :
    let T (p : Message × Message) := charge (p.1:ℝ) p.2
    let m := (warnings ν).prod (warnings ν)
    Integrable T m ∧ (∫ p, T p ∂m) ≤ clauseCost ν := by
  let m := (warnings ν).prod (warnings ν)
  let a (j : ℕ) := moment ν (j+1)^4 / (j+1:ℝ)
  have he (j : ℕ) : Mean m (fun p => ((p.1:ℝ)*(p.2:ℝ))^j) (moment ν j ^ 4) := by
    refine ((warning_moment ν j).prod (warning_moment ν j)).congr ?_ ?_
    · intro p
      rw [mul_pow]
    ring
  have hh (j : ℕ) : a j ≤ moment ν (j+1)^3 / (j+1:ℝ) := by
    have hu : moment ν (j+1) ≤ 1 := by
      rw [← (expectation ν (j+1)).eq]
      have h := integral_mono (expectation ν (j+1)).integrable
        (integrable_const (1:ℝ)) (fun x => pow_le_one₀ x.2.1 x.2.2.le)
      simpa using h
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_succ _ 3]
    exact mul_le_of_le_one_right (pow_nonneg (Stability.moment_nonneg _ _) _) hu
  have hc := clause_series ν hi
  have ha : Summable a := .of_nonneg_of_le
    (fun j => div_nonneg (by positivity) (by positivity)) hh hc.summable
  have H : Mean m (fun p => charge (p.1:ℝ) p.2) (∑' j, a j) := by
    refine Mean.series (fun j => (he (j+1)).div (j+1:ℝ)) ?_ ?_ ha
    · intro j p
      exact div_nonneg (pow_nonneg (mul_nonneg p.1.2.1 p.2.2.1) _) (by positivity)
    intro p
    have h := Stability.mul_mem p.1.2 (Ico_subset_Icc_self p.2.2)
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_nonneg h.1]
    exact h.2
  exact ⟨H.integrable,H.eq.trans_le (hasSum_le hh ha.hasSum hc)⟩

theorem aggregate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {f : Ω → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Ico (0:ℝ) 1)
    {ν : Survey} (a : ℝ≥0)
    (hi : Integrable (fun p : Ω × Message => charge (f p.1) p.2) (μ.prod (warnings ν))) :
    let T (p : Ω × Factor) := charge (f p.1) (1-(p.2:ℝ))
    let m := μ.prod (signs ν a)
    Integrable T m ∧ (∫ p, T p ∂m) ≤
      a * ∫ p, charge (f p.1) (p.2:ℝ) ∂μ.prod (warnings ν) := by
  intro T m
  have hm : StronglyMeasurable T := by apply Measurable.stronglyMeasurable; unfold T charge; fun_prop
  have he (x : Ω) : Integrable (fun y => T (x,y)) (signs ν a) :=
    charge_int (hr x) (by fun_prop)
      fun y => ⟨sub_nonneg.mpr y.2.2, sub_le_self _ y.2.1.le⟩
  have hn (x : Ω) (y : Factor) : 0 ≤ T (x,y) :=
    (charge_bounds (hr x) ⟨sub_nonneg.mpr y.2.2, sub_le_self _ y.2.1.le⟩).1
  have hu (x : Ω) : (∫ y, T (x,y) ∂signs ν a) ≤
      a * ∫ w, charge (f x) (w:ℝ) ∂warnings ν := charge_sign ν a (hr x)
  have hM := hi.integral_prod_left.const_mul (a:ℝ)
  have hT : Integrable T m := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ he,?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn _ _)]
    refine hM.mono' hm.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hn x))]
    exact hu x
  refine ⟨hT, ?_⟩
  rw [integral_prod T hT, integral_prod _ hi, ← integral_const_mul]
  exact integral_mono hT.integral_prod_left hM hu

end Random3SAT.Direct
