module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import ThreeSat.Reference.Pair
import all ThreeSat.Reference.Pair
@[expose] public section


/-! The two-field test changes by at most twice the change of
intensity. The comparison works term by term in the Poisson law. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability ProbabilityTheory
noncomputable section

def fieldsAt (r : ℝ≥0) (μ : Measure Msg) := mix r μ signOutput
variable {μ : Measure Msg} [IsProbabilityMeasure μ] {a b : ℝ≥0}

instance fieldsAt_prob : IsProbabilityMeasure (fieldsAt a μ) := mix_prob _ _ sign_meas

theorem expectation (ν : Measure Factor) [IsProbabilityMeasure ν]
    {f : Factor → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂ν) ∈ Icc (0:ℝ) 1 := by
  have hh := Mean.of_int (bounded' (μ:=ν) hf hr)
  exact ⟨hh.nonneg (fun x => (hr x).1),hh.mono (Mean.const _ _) (fun x => (hr x).2)⟩

theorem one_sided (μ : Measure Msg) [IsProbabilityMeasure μ] (hab : a ≤ b)
    {f : Factor → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂fieldsAt a μ) - (∫ x, f x ∂fieldsAt b μ) ≤ (b:ℝ)-a := by
  have hi (r : ℝ≥0) : Integrable f (fieldsAt r μ) := bounded' hf hr
  have hh : exp ((a:ℝ)-b)*(∫ x, f x ∂fieldsAt a μ) ≤ (∫ x, f x ∂fieldsAt b μ) := by
    refine hasSum_le ?_ ((mix_series a μ sign_meas hf (hi a)).mul_left _)
      (mix_series b μ sign_meas hf (hi b))
    intro n
    dsimp only
    rw [← mul_assoc,poissonPMFReal,poissonPMFReal,← mul_div_assoc,← mul_assoc,← exp_add,
      show (a:ℝ)-b+-(a:ℝ)=-(b:ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.coe_nonneg hab _) (exp_pos _).le) (by positivity))
      (integral_nonneg (fun _ => (hr _).1))
  have hg := expectation (fieldsAt a μ) hf hr
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((a:ℝ)-b)) hg.1
  have hd : (a:ℝ) ≤ b := hab
  linarith only [hh,he,mul_le_of_le_one_right (sub_nonneg.mpr hd) hg.2]

theorem single_rate (μ : Measure Msg) [IsProbabilityMeasure μ] (hab : a ≤ b)
    {f : Factor → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    |(∫ x, f x ∂fieldsAt a μ) - (∫ x, f x ∂fieldsAt b μ)| ≤ (b:ℝ)-a := by
  refine abs_le.mpr ⟨?_,one_sided μ hab hf hr⟩
  have hh := one_sided μ hab (show Measurable (fun x => 1-f x) by fun_prop)
    (fun x => ⟨sub_nonneg.mpr (hr x).2,sub_le_self _ (hr x).1⟩)
  rw [integral_sub (integrable_const _) (bounded' hf hr),
    integral_sub (integrable_const _) (bounded' hf hr)] at hh
  simp at hh
  linarith

theorem change_rate (μ : Measure Msg) [IsProbabilityMeasure μ] (a b : ℝ≥0)
    {f : Factor → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    |(∫ x, f x ∂fieldsAt a μ) - (∫ x, f x ∂fieldsAt b μ)| ≤ |(a:ℝ)-b| := by
  rcases le_total a b with h|h
  · rw [abs_sub_comm (a:ℝ),abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b from h))]
    exact single_rate μ h hf hr
  rw [abs_sub_comm (∫ x, f x ∂fieldsAt a μ),abs_of_nonneg (sub_nonneg.mpr
    (show (b:ℝ) ≤ a from h))]
  exact single_rate μ h hf hr

theorem two_rate (μ : Measure Msg) [IsProbabilityMeasure μ] (a b : ℝ≥0)
    {f : Pair → ℝ} (hf : Measurable f) (hr : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    |(∫ z, f z ∂(fieldsAt a μ).prod (fieldsAt a μ)) -
     (∫ z, f z ∂(fieldsAt b μ).prod (fieldsAt b μ))| ≤ 2*|(a:ℝ)-b| := by
  have ih (r s : ℝ≥0) := bounded' (μ:=(fieldsAt r μ).prod (fieldsAt s μ)) hf hr
  rw [two_mul]
  refine (abs_sub_le _ (∫ z, f z ∂(fieldsAt a μ).prod (fieldsAt b μ)) _).trans (add_le_add ?_ ?_)
  · rw [integral_prod_symm f (ih a a),integral_prod_symm f (ih a b)]
    exact change_rate μ a b hf.stronglyMeasurable.integral_prod_left'.measurable
      (fun y => expectation _ (by fun_prop) (fun x => hr (x,y)))
  · rw [integral_prod f (ih a b),integral_prod f (ih b b)]
    exact change_rate μ a b hf.stronglyMeasurable.integral_prod_right'.measurable
      (fun x => expectation _ (by fun_prop) (fun y => hr (x,y)))

theorem moment_rate (μ : Measure Msg) [IsProbabilityMeasure μ] (a b : ℝ≥0) (n : ℕ) :
    |moment (output (fieldsAt a μ)) n - moment (output (fieldsAt b μ)) n| ≤ 2*|(a:ℝ)-b| := by
  have hi : Measurable (fun x : Msg => (x:ℝ)^n) := by fun_prop
  unfold Stability.moment output
  rw [integral_map message_measurable.aemeasurable hi.aestronglyMeasurable,
    integral_map message_measurable.aemeasurable hi.aestronglyMeasurable]
  refine two_rate _ _ _ (hi.comp message_measurable) (fun z => ?_)
  exact ⟨pow_nonneg (message z).2.1 _,pow_le_one₀ (message z).2.1 (message z).2.2.le⟩

end
end ThreeSat.Reference
