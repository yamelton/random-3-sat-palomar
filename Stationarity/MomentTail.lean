module
public import Stationarity.MomentsCompact
import all Stationarity.MomentsCompact
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
@[expose] public section


/-!
# An integrable prior envelope for the posterior series

The index pair `i` represents the report power `i.1 + 2` and prior power
`i.2`. The two axes are bounded by a telescoping sequence and a geometric
series respectively. The prior has no atom at one, explicitly assumed
because Lean defines the reciprocal of zero to be zero.
-/

open MeasureTheory
namespace Stationarity
noncomputable section

def momentWeight (i : ℕ × ℕ) : ℝ := 1 / (((i.1 : ℝ) + 2) * ((i.1 : ℝ) + 1))

theorem momentWeight_pos (i : ℕ × ℕ) : 0 < momentWeight i := by
  unfold momentWeight
  positivity

theorem summable_momentWeight : Summable (fun n : ℕ => momentWeight (n,0)) := by
  apply summable_of_sum_range_le (c := 1) (fun n => (momentWeight_pos (n,0)).le)
  intro k
  let f (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : momentWeight (n,0) = f n - f (n + 1) := by
    simp only [momentWeight,f,Nat.cast_add,Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
    ring
  simp_rw [he]
  rw [Finset.sum_range_sub' f, show f 0 = 1 by simp [f]]
  exact sub_le_self _ (by unfold f; positivity)

theorem mixedMoment_mem_unit (μ : Measure Square) [IsProbabilityMeasure μ] (n l : ℕ) :
    mixedMoment μ n l ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := fun p : Square =>
    mul_nonneg (pow_nonneg p.2.property.1 n) (pow_nonneg p.1.property.1 l)
  refine ⟨integral_nonneg hn, ?_⟩
  have h (p : Square) : (p.2 : ℝ) ^ n * (p.1 : ℝ) ^ l ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg p.2.property.1 n)
      (pow_le_one₀ p.1.property.1 p.1.property.2)).trans
        (pow_le_one₀ p.2.property.1 p.2.property.2)
  have hi := integral_mono_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall hn) (integrable_const (1:ℝ)) (Filter.Eventually.of_forall h)
  simpa [mixedMoment] using hi

theorem mixedMoment_le_prior (μ : Measure Square) [IsProbabilityMeasure μ]
    (hc : Calibrated μ) (n l : ℕ) :
    mixedMoment μ (n + 2) l ≤ mixedMoment μ 0 (l + 1) := by
  rw [← hc l]
  have hi (j : ℕ) : Integrable (fun p : Square => (p.2 : ℝ)^j * (p.1 : ℝ)^l) μ :=
    (((continuous_subtype_val.comp continuous_snd).pow j).mul
      ((continuous_subtype_val.comp continuous_fst).pow l)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  apply integral_mono (hi (n+2)) (hi 1)
  intro p
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one p.2.property.1 p.2.property.2 (by omega))
    (pow_nonneg p.1.property.1 l)

theorem summable_prior_moment {μ : Measure Square} [IsProbabilityMeasure μ]
    (hlt : ∀ᵐ p ∂μ, (p.1 : ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1 : ℝ))⁻¹) μ) :
    Summable (fun l : ℕ => mixedMoment μ 0 l) := by
  apply summable_of_sum_le (c := ∫ p : Square, (1 - (p.1 : ℝ))⁻¹ ∂μ)
    (fun l => (mixedMoment_mem_unit μ 0 l).1)
  intro s
  have hpower (l : ℕ) (_ : l ∈ s) : Integrable (fun p : Square => (p.1 : ℝ)^l) μ :=
    ((continuous_subtype_val.comp continuous_fst).pow l).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [mixedMoment, pow_zero, one_mul]
  rw [← integral_finset_sum s hpower]
  apply integral_mono_ae (integrable_finset_sum s hpower) hi
  filter_upwards [hlt] with p hp
  have hg := hasSum_geometric_of_lt_one p.1.property.1 hp
  exact (hg.summable.sum_le_tsum s (fun j _ => pow_nonneg p.1.property.1 j)).trans_eq hg.tsum_eq

theorem summable_weighted_prior {μ : Measure Square} [IsProbabilityMeasure μ]
    (hlt : ∀ᵐ p ∂μ, (p.1 : ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1 : ℝ))⁻¹) μ) :
    Summable (fun i : ℕ × ℕ => momentWeight i * mixedMoment μ 0 (i.2 + 1)) := by
  have hl : Summable (fun l : ℕ => mixedMoment μ 0 (l+1)) :=
    (summable_nat_add_iff (f := fun l => mixedMoment μ 0 l) 1).2 (summable_prior_moment hlt hi)
  have he := summable_momentWeight.mul_of_nonneg hl (fun n => (momentWeight_pos (n,0)).le)
    (fun l => (mixedMoment_mem_unit μ 0 (l+1)).1)
  simpa only [momentWeight] using he

theorem summable_weighted_moment {μ : Measure Square} [IsProbabilityMeasure μ]
    (hc : Calibrated μ)
    (hlt : ∀ᵐ p ∂μ, (p.1 : ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1 : ℝ))⁻¹) μ) :
    Summable (fun i : ℕ × ℕ => momentWeight i * mixedMoment μ (i.1 + 2) i.2) :=
  (summable_weighted_prior hlt hi).of_nonneg_of_le
    (fun i => mul_nonneg (momentWeight_pos i).le (mixedMoment_mem_unit μ _ _).1)
    (fun i => mul_le_mul_of_nonneg_left (mixedMoment_le_prior μ hc _ _) (momentWeight_pos i).le)

theorem summable_admissible_moment {ρ : ProbabilityMeasure UnitI} {μ : ProbabilityMeasure Square}
    (hμ : μ ∈ admissible ρ)
    (hlt : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x : ℝ) < 1)
    (hi : Integrable (fun x : UnitI => (1 - (x : ℝ))⁻¹) (ρ : Measure UnitI)) :
    Summable (fun i : ℕ × ℕ =>
      momentWeight i * mixedMoment (μ : Measure Square) (i.1 + 2) i.2) := by
  rw [← hμ.1] at hlt hi
  exact summable_weighted_moment hμ.2 (ae_of_ae_map measurable_fst.aemeasurable hlt)
    (hi.comp_measurable measurable_fst)

end
end Stationarity
