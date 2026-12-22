module
public import SPAnalysis.ResponseTests
import all SPAnalysis.ResponseTests
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology Interval BigOperators

namespace SurveyPropagation.Response

def rootTest (r : ℕ) (z : Pair) : ℝ := (root z.1 z.2 : ℝ)^r

private def geomRatio (z : Pair) : ℝ := (1-(z.1:ℝ))*(1-(z.2:ℝ))

private def approx : ℕ → Pair → ℝ
  | 0, _ => 0
  | n+1, z => (z.1:ℝ)*(1-(z.2:ℝ))+geomRatio z*approx n z

private theorem approx_poly (n : ℕ) : IsPolynomial (approx n) := by
  have a : IsPolynomial (fun z : Pair => (z.1:ℝ)) := by
    convert IsPolynomial.atom 1 0 using 1; funext z; simp [monomial]
  have b : IsPolynomial (fun z : Pair => (z.2:ℝ)) := by
    convert IsPolynomial.atom 0 1 using 1; funext z; simp [monomial]
  have na := (IsPolynomial.const 1).sub a
  have nb := (IsPolynomial.const 1).sub b
  induction n with
  | zero => exact IsPolynomial.const 0
  | succ n h => exact (a.mul nb).add ((na.mul nb).mul h)

private theorem ratio_mem (z : Pair) : geomRatio z ∈ Ico (0:ℝ) 1 := by
  have a := z.1.2
  have b := z.2.2
  exact ⟨mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2),
    (mul_le_of_le_one_right (sub_nonneg.mpr a.2) (by linarith only [b.1] : 1-(z.2:ℝ) ≤ 1)).trans_lt (by linarith only [a.1])⟩

private theorem difference (n : ℕ) (z : Pair) :
    (root z.1 z.2 : ℝ)-approx n z = geomRatio z^n*(root z.1 z.2:ℝ) := by
  have eqn : (root z.1 z.2 : ℝ)=(z.1:ℝ)*(1-(z.2:ℝ))+geomRatio z*(root z.1 z.2:ℝ) := by
    change (z.1:ℝ)*(1-(z.2:ℝ))/normalizer z.1 z.2 = _
    unfold root geomRatio
    field_simp [ne_of_gt (normalizer_pos z.1 z.2)]
    unfold normalizer
    ring
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    change _-((z.1:ℝ)*(1-(z.2:ℝ))+geomRatio z*approx n z) = _
    rw [pow_succ]
    linear_combination eqn + geomRatio z*ih

private theorem approx_range (n : ℕ) (z : Pair) : approx n z ∈ Icc (0:ℝ) 1 := by
  have rr := (root z.1 z.2).2
  have g := ratio_mem z
  have p : 0 ≤ geomRatio z^n := pow_nonneg g.1 _
  have up : geomRatio z^n ≤ 1 := pow_le_one₀ g.1 g.2.le
  have a := difference n z
  have lo := mul_le_of_le_one_left rr.1 up
  exact ⟨by linarith only [a,lo],by linarith only [a,mul_nonneg p rr.1,rr.2]⟩

private theorem approx_limit (z : Pair) : Tendsto (fun n => approx n z) atTop (𝓝 (root z.1 z.2 : ℝ)) := by
  have g := ratio_mem z
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one g.1 g.2).mul_const (root z.1 z.2:ℝ)
  rw [zero_mul] at h
  have lim := tendsto_const_nhds.sub h (a := (root z.1 z.2:ℝ))
  simp only [sub_zero] at lim
  exact lim.congr fun n => by linarith only [difference n z]

private theorem mean_limit (r : ℕ) (μ : ProbabilityMeasure Pair) :
    Tendsto (fun n => mean μ (fun z => approx n z^r)) atTop (𝓝 (mean μ (rootTest r))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n; exact ((approx_poly n).pow r).meas.aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact ae_of_all _ fun z => by
      have h := approx_range n z
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h.1 _)]; exact pow_le_one₀ h.1 h.2
  · exact ae_of_all _ fun z => (approx_limit z).pow r

private theorem mean_bound (n r : ℕ) (μ : ProbabilityMeasure Pair) :
    |mean μ (fun z => approx n z^r)| ≤ 1 := by
  have hh := norm_integral_le_of_norm_le_const (μ := (μ : Measure Pair)) (C := 1)
    (f := fun z => approx n z^r) (ae_of_all _ fun z => by
      have h := approx_range n z
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h.1 _)]; exact pow_le_one₀ h.1 h.2)
  simpa [mean,Real.norm_eq_abs] using hh

private theorem change_bound (ρ : ℝ≥0) (u v w : Law) (n r : ℕ) :
    |insertionChange ρ w u v (fun z => approx n z^r)| ≤ 4 := by
  unfold insertionChange
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  exact (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans (by
    linarith only [mean_bound n r (markedLaw ρ w v true),mean_bound n r (markedLaw ρ w v false),
      mean_bound n r (markedLaw ρ w u true),mean_bound n r (markedLaw ρ w u false)])

private theorem change_limit (ρ : ℝ≥0) (u v w : Law) (r : ℕ) :
    Tendsto (fun n => insertionChange ρ w u v (fun z => approx n z^r)) atTop
      (𝓝 (insertionChange ρ w u v (rootTest r))) :=
  ((mean_limit r _).add (mean_limit r _)).sub ((mean_limit r _).add (mean_limit r _))

def clip (s : ℝ) : Icc (0:ℝ) 1 := projIcc 0 1 zero_le_one s

private theorem clip_val {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : (clip s:ℝ)=s := by
  simp [clip,projIcc, min_eq_right hs.2,max_eq_right hs.1]

/-- The change in the actual SP output moment is the segment integral of the
two oriented add-one responses for the Poisson sign fields. -/
theorem variation_integrable (ρ : ℝ≥0) (u v : Law) (r : ℕ) :
    (mean (pairLaw ρ v) (rootTest r)-mean (pairLaw ρ u) (rootTest r) =
      ∫ s in Ioc (0:ℝ) 1, (ρ:ℝ)*insertionChange ρ (mixedWarnings u v (clip s)) u v (rootTest r)) ∧
    IntegrableOn (fun s => (ρ:ℝ)*insertionChange ρ (mixedWarnings u v (clip s)) u v (rootTest r)) (Ioc (0:ℝ) 1) := by
  classical
  choose F G cont deriv values using fun n => polynomial_extension ρ u v ((approx_poly n).pow r)
  have at0 (n : ℕ) : F n 0 = mean (pairLaw ρ u) (fun z => approx n z^r) := by
    simpa only [mixedWarnings_zero] using (values n ⟨0,by constructor <;> norm_num⟩).1
  have at1 (n : ℕ) : F n 1 = mean (pairLaw ρ v) (fun z => approx n z^r) := by
    simpa only [mixedWarnings_one] using (values n ⟨1,by constructor <;> norm_num⟩).1
  have agree (n : ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
      G n s = (ρ:ℝ)*insertionChange ρ (mixedWarnings u v (clip s)) u v (fun z => approx n z^r) := by
    simpa only [clip_val ⟨hs.1.le,hs.2⟩] using (values n (clip s)).2
  have bound (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), ‖G n s‖ ≤ (ρ:ℝ)*4 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    rw [agree n hs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (NNReal.coe_nonneg ρ)]
    exact mul_le_mul_of_nonneg_left (change_bound _ _ _ _ _ _) ρ.2
  have point : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      Tendsto (fun n => G n s) atTop (𝓝 ((ρ:ℝ)*insertionChange ρ (mixedWarnings u v (clip s)) u v (rootTest r))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact ((change_limit ρ u v (mixedWarnings u v (clip s)) r).const_mul (ρ:ℝ)).congr (fun n => (agree n hs).symm)
  have intlim := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (ρ:ℝ)*4)
    (fun n => (cont n).aestronglyMeasurable) (integrableOn_const measure_Ioc_lt_top.ne) bound point
  have ftc (n : ℕ) : (∫ s in Ioc (0:ℝ) 1, G n s) = F n 1-F n 0 := by
    rw [←intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv n s)
      ((cont n).intervalIntegrable 0 1)
  have L := (mean_limit r (pairLaw ρ v)).sub (mean_limit r (pairLaw ρ u))
  refine ⟨tendsto_nhds_unique (L.congr (fun n => by rw [ftc n,at0,at1])) intlim,?_,?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae _ (fun n => (cont n).aestronglyMeasurable) point
  · exact hasFiniteIntegral_of_dominated_convergence (integrableOn_const (C := (ρ:ℝ)*4) measure_Ioc_lt_top.ne).hasFiniteIntegral bound point

theorem variation (ρ : ℝ≥0) (u v : Law) (r : ℕ) :
    mean (pairLaw ρ v) (rootTest r)-mean (pairLaw ρ u) (rootTest r) =
    ∫ s in Ioc (0:ℝ) 1, (ρ:ℝ)*insertionChange ρ (mixedWarnings u v (clip s)) u v (rootTest r) :=
  (variation_integrable ρ u v r).1

theorem output_as_mean (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (r : ℕ) :
    moment (update k hk α x) r = mean (pairLaw (countRate k α) (productLaw (k-1) (by omega) x)) (rootTest r) := by
  simp only [moment,update,ProbabilityMeasure.toMeasure_map,integral_map measurable_root.aemeasurable
    (show AEStronglyMeasurable (fun p : Message => (p:ℝ)^r) _ by fun_prop)]
  rfl

end SurveyPropagation.Response
