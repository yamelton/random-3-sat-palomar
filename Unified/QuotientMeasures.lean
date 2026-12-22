module
public import Unified.QuotientLocal
import all Unified.QuotientLocal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section


/-!
Regularity of positive moments and determinacy for the actual continuous interval.
The hypotheses on atoms are asymmetric. Logarithmic summability needs no mass at one.
Recovery of the intensity requires no mass at zero, even when total mass is unknown.
-/
noncomputable section
namespace Unified.Quotient
open Set Filter Topology MeasureTheory
open scoped unitInterval

def moments (μ : Measure I) (n : ℕ) := ∫ x, (x : ℝ)^(n+1) ∂μ
def L (x : I) := -Real.log (1 - (x : ℝ))
variable {μ ν : Measure I}

theorem log_moment_sum (h : ∀ᵐ x : I ∂μ, (x : ℝ) < 1) (hi : Integrable L μ) :
    HasSum (fun n => moments μ n / den n) (∫ x, L x ∂μ) := by
  let f (n : ℕ) (x : I) := (x : ℝ)^(n+1) / den n
  have ha : ∀ᵐ x : I ∂μ, HasSum (fun n => f n x) (L x) := by
    refine h.mono ?_
    intro x hx
    exact Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg x.2.1).trans_lt hx)
  have he : Integrable (fun x => ∑' n, f n x) μ :=
    hi.congr (ha.mono fun _ e => e.tsum_eq.symm)
  have hc : ∀ n, AEStronglyMeasurable (f n) μ := fun n =>
    ((continuous_subtype_val.pow (n+1)).div_const _).aestronglyMeasurable
  have hn : ∀ n, ∀ᵐ x : I ∂μ, ‖f n x‖ ≤ f n x := fun n =>
    Eventually.of_forall fun x => le_of_eq (Real.norm_of_nonneg
      (div_nonneg (pow_nonneg x.2.1 _) (den_pos n).le))
  have hs := hasSum_integral_of_dominated_convergence f hc hn
    (ha.mono fun _ e => e.summable) he ha
  simpa only [f, integral_div, moments] using hs

private lemma cont_int (μ : Measure I) [IsFiniteMeasure μ] {f : I → ℝ}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem moments_regular [IsFiniteMeasure μ]
    (h : ∀ᵐ x : I ∂μ, (x : ℝ) < 1) (hi : Integrable L μ) : Regular (moments μ) := by
  refine ⟨fun n => integral_nonneg (fun x => pow_nonneg x.2.1 _),
    ⟨∫ _ : I, (1 : ℝ) ∂μ, fun n => ?_⟩, (log_moment_sum h hi).summable⟩
  exact integral_mono (cont_int μ (continuous_subtype_val.pow (n+1)))
    (integrable_const _) (fun x => pow_le_one₀ x.2.1 x.2.2)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma weighted_continuous (ρ : Measure I) [IsFiniteMeasure ρ] :
    Continuous (fun f : C(I, ℝ) => ∫ x, (x : ℝ) * f x ∂ρ) := by
  apply LipschitzWith.continuous (K := ⟨ρ.real univ, measureReal_nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm, NNReal.coe_mk]
  erw [← integral_sub (cont_int ρ (continuous_subtype_val.mul f.continuous))
    (cont_int ρ (continuous_subtype_val.mul g.continuous))]
  rw [mul_comm _ ‖f - g‖]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply]; rw [← mul_sub, norm_mul, Real.norm_of_nonneg x.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) x.2.2).trans ((f-g).norm_coe_le_norm x)

private lemma weighted_poly (h : moments μ = moments ν) (p : Polynomial ℝ) :
    (∫ x, (x : ℝ) * p.eval (x : ℝ) ∂μ) = ∫ x, (x : ℝ) * p.eval (x : ℝ) ∂ν := by
  have hp (ρ : Measure I) [IsFiniteMeasure ρ] (q : Polynomial ℝ) :
      Integrable (fun x : I => (x : ℝ) * q.eval (x : ℝ)) ρ :=
    cont_int ρ (continuous_subtype_val.mul (q.continuous.comp continuous_subtype_val))
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    simp only [Polynomial.eval_add, mul_add, integral_add (hp μ p) (hp μ q),
      integral_add (hp ν p) (hp ν q), a, b]
  | monomial n a =>
    have e (x : I) : (x : ℝ) * (a * (x : ℝ)^n) = a * (x : ℝ)^(n+1) := by ring
    simp only [Polynomial.eval_monomial, e, integral_const_mul]
    exact congrArg (a * ·) (congrFun h n)

private lemma weighted_eq (h : moments μ = moments ν) (f : C(I, ℝ)) :
    (∫ x, (x : ℝ) * f x ∂μ) = ∫ x, (x : ℝ) * f x ∂ν := by
  have hc := isClosed_eq (weighted_continuous μ) (weighted_continuous ν)
  refine closure_minimal ?_ hc (continuousMap_mem_polynomialFunctions_closure 0 1 f)
  rintro _ ⟨p, -, rfl⟩
  exact weighted_poly h p

private def truncated (f : C(I, ℝ)) (n : ℕ) : C(I, ℝ) :=
  ⟨fun x => f x / ((x : ℝ) + 1 / den n),
    f.continuous.div (continuous_subtype_val.add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos x.2.1 (one_div_pos.mpr (den_pos n))).ne')⟩

private lemma recover (h : ∀ᵐ x : I ∂μ, 0 < (x : ℝ)) (f : C(I, ℝ)) :
    Tendsto (fun n => ∫ x, (x : ℝ) * truncated f n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (continuous_subtype_val.mul (truncated f n).continuous).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    have hp := one_div_pos.mpr (den_pos n)
    have hq := add_pos_of_nonneg_of_pos x.2.1 hp
    change ‖(x : ℝ) * (f x / ((x : ℝ) + 1 / den n))‖ ≤ ‖f‖
    rw [norm_mul, norm_div, Real.norm_of_nonneg x.2.1, Real.norm_of_nonneg hq.le,
      ← mul_div_assoc, div_le_iff₀ hq, mul_comm ‖f‖]
    exact mul_le_mul (le_add_of_nonneg_right hp.le) (f.norm_coe_le_norm x)
      (norm_nonneg _) hq.le
  · refine h.mono fun x hx => ?_
    have he : Tendsto (fun n : ℕ => (x : ℝ) + 1 / den n) atTop (𝓝 (x : ℝ)) := by
      simpa only [add_zero] using!
        (tendsto_const_nhds (x := (x : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have e := (tendsto_const_nhds (x := (x : ℝ))).mul
      ((tendsto_const_nhds (x := f x)).div he hx.ne')
    rw [mul_div_cancel₀ _ hx.ne'] at e
    exact e

/-- No prescribed common total mass. Only absence of an atom at zero is needed. -/
theorem moments_determinate (hμ : ∀ᵐ x : I ∂μ, 0 < (x : ℝ)) (hν : ∀ᵐ x : I ∂ν, 0 < (x : ℝ))
    (h : moments μ = moments ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have e := recover hμ f.toContinuousMap
  simp_rw [weighted_eq h] at e
  exact tendsto_nhds_unique e (recover hν f.toContinuousMap)

end Unified.Quotient
