module
public import SPAnalysis.MomentPoisson
import all SPAnalysis.MomentPoisson
public import SPAnalysis.PoissonCopies
import all SPAnalysis.PoissonCopies
@[expose] public section


noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology NNReal
namespace SurveyPropagation.Fourier

private def fieldCell (r N : ℕ) (t : ℝ) (ab : Factor × Factor) :=
  Real.cos (t*fieldDifference ab)*finiteMomentSpectrum (fieldAmplitude ab.1 ab.2) r N t

private def weight (r n : ℕ) (t : ℝ) := ((r:ℝ)+1)/4*continuousMomentMode r n t

private def major (r N : ℕ) (t : ℝ) := ∑ n ∈ Finset.range (N+1), |weight r n t|

private theorem major_summable (r N : ℕ) {D : ℝ} (d : 0<D) :
    Summable (fun j : ℤ => major r N ((j:ℝ)/D)) := by
  apply summable_sum
  intro n _
  apply Summable.abs
  cases n with
  | zero => simpa [weight,finiteMomentSpectrum] using spectrum_samples 1 r 0 d
  | succ n =>
    have h := (spectrum_samples 1 r (n+1) d).sub (spectrum_samples 1 r n d)
    refine h.congr (fun j => ?_)
    simp [finiteMomentSpectrum,Finset.sum_range_succ,weight]

private theorem field_cell_expansion (r N : ℕ) (t : ℝ) (ab : Factor × Factor) :
    fieldCell r N t ab=∑ n ∈ Finset.range (N+1), weight r n t *
      ((fieldAmplitude ab.1 ab.2)^n*Real.cos (t*fieldDifference ab)) := by
  rw [fieldCell,finiteMomentSpectrum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro _ _
  unfold weight; ring

private theorem field_test_bound (n : ℕ) (t : ℝ) (ab : Factor × Factor) :
    |(fieldAmplitude ab.1 ab.2)^n*Real.cos (t*fieldDifference ab)| ≤ 1 := by
  have a0 : 0≤fieldAmplitude ab.1 ab.2 := Real.sqrt_nonneg _
  have a1 : fieldAmplitude ab.1 ab.2≤1 := by
    simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ ab.1.2.2 ab.2.2.1.le ab.2.2.2)
  rw [abs_mul,abs_of_nonneg (pow_nonneg a0 n)]
  exact mul_le_one₀ (pow_le_one₀ a0 a1) (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem cell_bound (r N : ℕ) (t : ℝ) (ab : Factor × Factor) :
    |fieldCell r N t ab| ≤ major r N t := by
  rw [field_cell_expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (field_test_bound n t ab)

private theorem cell_integral (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (r N : ℕ) (t : ℝ) :
    let μ := (fields k hk α x : Measure (Factor × Factor))
    Integrable (fieldCell r N t) μ ∧
     (∫ ab, fieldCell r N t ab ∂μ)=∑ n ∈ Finset.range (N+1), weight r n t *
       damping (countRate k α) (productLaw (k-1) (by omega) x) n t := by
  let μ := (fields k hk α x : Measure (Factor × Factor))
  let test (n : ℕ) (ab : Factor × Factor) := (fieldAmplitude ab.1 ab.2)^n*Real.cos (t*fieldDifference ab)
  have ti (n : ℕ) : Integrable (test n) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (show Measurable (test n) by
      unfold test fieldAmplitude fieldDifference; fun_prop).aestronglyMeasurable
    exact ae_of_all μ (field_test_bound n t)
  have expansion : fieldCell r N t = fun ab => ∑ n ∈ Finset.range (N+1), weight r n t * test n ab :=
    funext (field_cell_expansion r N t)
  dsimp only
  rw [expansion]
  have ii (n : ℕ) := (ti n).const_mul (weight r n t)
  refine ⟨integrable_finset_sum _ (fun n _ => ii n),?_⟩
  change (∫ ab, ∑ n ∈ Finset.range (N+1), weight r n t * test n ab ∂μ)=_
  rw [integral_finset_sum _ (fun n _ => ii n)]
  apply Finset.sum_congr rfl; intro n _
  rw [integral_const_mul,show (∫ ab, test n ab ∂μ)=_ from fields_cos k hk α x n t]

/-- The mean over actual SP fields of the full periodized spatial kernel
equals the whole sampled sum, with the zero mode evaluated by continuity. -/
theorem expected_moment_grid (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (r N : ℕ) {D : ℝ} (d : 0<D) :
    (∫ ab, ∑' j : ℤ, fieldMomentCopy (2*Real.pi*D) (r+1) N j ab ∂(fields k hk α x : Measure (Factor × Factor))) =
    (∑' j : ℤ, ∑ n ∈ Finset.range (N+1), ((r:ℝ)+1)/4*continuousMomentMode r n ((j:ℝ)/D)*
      damping (countRate k α) (productLaw (k-1) (by omega) x) n ((j:ℝ)/D))/D := by
  let μ := (fields k hk α x : Measure (Factor × Factor))
  let F (j : ℤ) := fieldCell r N ((j:ℝ)/D)
  have h (ab : Factor × Factor) : (∑' j : ℤ, fieldMomentCopy (2*Real.pi*D) (r+1) N j ab)=(∑' j, F j ab)/D := by
    have a1 : fieldAmplitude ab.1 ab.2≤1 := by
      simpa [fieldAmplitude] using Real.sqrt_le_sqrt (mul_le_one₀ ab.1.2.2 ab.2.2.1.le ab.2.2.2)
    exact (moment_poisson_sum (Real.sqrt_nonneg _) a1 d (fieldDifference ab) r N).symm
  have fi (j : ℤ) : Integrable (F j) μ := (cell_integral k hk α x r N _).1
  have integ (j : ℤ) : (∫ ab, ‖F j ab‖ ∂μ) ≤ major r N ((j:ℝ)/D) := by
    have bound := integral_mono_of_nonneg (μ:=μ) (ae_of_all μ (fun a => norm_nonneg (F j a)))
      (integrable_const (major r N ((j:ℝ)/D))) (ae_of_all μ (cell_bound r N ((j:ℝ)/D)))
    simpa using bound
  have s := Summable.of_nonneg_of_le (fun j => integral_nonneg (fun a => norm_nonneg (F j a)))
    integ (major_summable r N d)
  simp_rw [h]
  change (∫ ab, (∑' j : ℤ, F j ab)/D ∂μ)=_
  rw [integral_div,←integral_tsum_of_summable_integral_norm fi s]
  congr 1; apply tsum_congr; intro j
  exact (cell_integral k hk α x r N ((j:ℝ)/D)).2

theorem damped_samples_summable (ρ : ℝ≥0) (w : Law) (r N : ℕ) {D : ℝ} (d : 0<D) :
    Summable fun j : ℤ => ∑ n ∈ Finset.range (N+1), ((r:ℝ)+1)/4*continuousMomentMode r n ((j:ℝ)/D)*
      damping ρ w n ((j:ℝ)/D) := by
  apply (major_summable r N d).of_norm_bounded
  intro j
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [abs_mul,abs_of_nonneg (show 0≤damping ρ w n ((j:ℝ)/D) from Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (damping_le_one ..)

end SurveyPropagation.Fourier
