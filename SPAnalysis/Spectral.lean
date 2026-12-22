module
public import SPAnalysis.Kernels
import all SPAnalysis.Kernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval NNReal

namespace SurveyPropagation.Fourier

/-- The cellwise lower matrix bound, tested on an arbitrary real vector.
The polynomial features used in the checker are continuous. The weight
may be bounded below separately on each cell. -/
theorem gram_cell {d : ℕ} {l r c : ℝ} (hlr : l < r) (hc : 0 ≤ c)
    (weight : ℝ → ℝ) (polys : Fin d → ℝ → ℝ) (v : Fin d → ℝ)
    (hw : Continuous weight) (hp : ∀ i, Continuous (polys i))
    (hb : ∀ t ∈ Icc l r, c ≤ weight t) :
    c*(r-l)*(∑ i, v i*((∫ t in l..r, polys i t)/(r-l)))^2 ≤
      ∫ t in l..r, weight t*(∑ i, v i*polys i t)^2 := by
  let f (t : ℝ) := ∑ i, v i*polys i t
  let μ := (∫ t in l..r, f t)/(r-l)
  have hf : Continuous f := continuous_finset_sum _ (fun i _ => continuous_const.mul (hp i))
  have hμ : (r-l)*μ = ∫ t in l..r, f t := by dsimp [μ]; field_simp [(sub_pos.mpr hlr).ne']
  have integrable' (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable g volume l r := hg.intervalIntegrable _ _
  have hnon : 0 ≤ ∫ t in l..r, (f t)^2 - (2*μ)*f t + μ^2 := by
    apply intervalIntegral.integral_nonneg hlr.le
    intro t _
    nlinarith [sq_nonneg (f t-μ)]
  erw [intervalIntegral.integral_add (f := fun t => (f t)^2-(2*μ)*f t) (g := fun _ => μ^2)
    (integrable' _ ((hf.pow 2).sub (continuous_const.mul hf))) (integrable' _ continuous_const),
    intervalIntegral.integral_sub (f := fun t => (f t)^2) (g := fun t => (2*μ)*f t) (integrable' _ (hf.pow 2)) (integrable' _ (continuous_const.mul hf)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const, smul_eq_mul,← hμ] at hnon
  have hh : (r-l)*μ^2 ≤ ∫ t in l..r, (f t)^2 := by linarith only [hnon]
  have cmp : (∫ t in l..r, c*(f t)^2) ≤ ∫ t in l..r, weight t*(f t)^2 := by
    apply intervalIntegral.integral_mono_on hlr.le (integrable' _ (continuous_const.mul (hf.pow 2)))
      (integrable' _ (hw.mul (hf.pow 2)))
    exact fun t ht => mul_le_mul_of_nonneg_right (hb t ht) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at cmp
  have val : (∑ i, v i*((∫ t in l..r, polys i t)/(r-l))) = μ := by
    unfold μ f
    rw [intervalIntegral.integral_finsetSum (f := fun i t => v i * polys i t) (fun i _ => integrable' _ (continuous_const.mul (hp i)))]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [val,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh hc).trans cmp

/-- Nonnegative, frequency-dependent damping of the actual pair of fields. -/
def damping (rate : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (2*(rate:ℝ)*((∫ p, mark (node n t) p ∂(w : Measure Message)).re-1))

private def complement (p : Message) : Factor := ⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩

private theorem mark_int (w : Law) (n : ℕ) (t : ℝ) : Integrable (mark (node n t)) (w : Measure Message) := by
  have hm : Measurable (mark (node n t)) := by unfold mark; fun_prop
  apply (integrable_const (μ := (w : Measure Message)) (1:ℝ)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun p => norm_mode_le_one (z := node n t) (show 0 ≤ (n:ℝ)/2 by positivity) (complement p)

theorem damping_le_one (rate : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) : damping rate w n t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply sub_nonpos.mpr
  have h := integral_mono ((mark_int w n t).re) (integrable_const 1) (fun p => (Complex.re_le_norm _).trans (norm_mode_le_one (z := node n t)
    (show 0 ≤ (n:ℝ)/2 by positivity) (complement p)))
  simpa only [integral_re (mark_int w n t),integral_const,probReal_univ,one_smul] using! h

theorem damping_frequency (rate : ℝ≥0) (w : Law) (n : ℕ) (t : ℝ) :
    0 < damping rate w n t ∧ damping rate w n t ≤ damping rate w n 0 := by
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (by positivity))⟩
  change RCLike.re (∫ p, mark (node n t) p ∂(w : Measure Message)) ≤ RCLike.re (∫ p, mark (node n 0) p ∂(w : Measure Message))
  rw [← integral_re (mark_int w n t),← integral_re (mark_int w n 0)]
  apply integral_mono (mark_int w n t).re (mark_int w n 0).re
  intro p
  change (mark (node n t) p).re ≤ (mark (node n 0) p).re
  apply (Complex.re_le_norm _).trans
  unfold mark
  rw [Complex.norm_exp]
  have realNode : node n 0 = ((n:ℝ)/2:ℝ) := by apply Complex.ext <;> simp [node]
  rw [realNode,← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.ofReal_re]
  simp [Complex.mul_re,node]

end SurveyPropagation.Fourier
