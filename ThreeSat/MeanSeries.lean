module
public import ThreeSat.Mean
import all ThreeSat.Mean
@[expose] public section


open MeasureTheory Filter Finset

namespace ThreeSat.Mean

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_sum {f : ι → Ω → ℝ} {a : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Mean μ (f i) (a i)) :
    Mean μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem series {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {a : ℕ → ℝ} (h : ∀ j, Mean μ (f j) (a j))
    (hf : ∀ j x, 0 ≤ f j x) (hg : ∀ x, HasSum (fun j => f j x) (g x))
    (ha : Summable a) : Mean μ g (∑' j, a j) := by
  have sm : AEStronglyMeasurable g μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => ∑ j ∈ range n, f j x) (fun n => ?_) (ae_of_all _ fun x => (hg x).tendsto_sum_nat)
    exact (finite_sum _ (fun j _ => h j)).integrable.aestronglyMeasurable
  have ng (x) : 0 ≤ g x := (hg x).nonneg (fun j => hf j x)
  have he : ENNReal.ofReal (∑' j, a j) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => (h j).nonneg (hf j)) ha]
    have hp (x : Ω) : ENNReal.ofReal (g x) = ∑' j, ENNReal.ofReal (f j x) := by
      rw [← (hg x).tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun j => hf j x) (hg x).summable]
    simp_rw [hp]
    rw [lintegral_tsum (fun j => (h j).integrable.aemeasurable.ennreal_ofReal)]
    apply tsum_congr
    intro j
    rw [← (h j).eq]
    exact ofReal_integral_eq_lintegral_ofReal (h j).integrable (ae_of_all _ (hf j))
  have hi : Integrable g μ := ⟨sm,(hasFiniteIntegral_iff_ofReal (ae_of_all _ ng)).mpr
    (he ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg ng)
    (tsum_nonneg (fun j => (h j).nonneg (hf j)))).mp
  rw [he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ ng)]

theorem series_le {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {a b : ℕ → ℝ} {c : ℝ}
    (h : ∀ j, Mean μ (f j) (a j)) (hf : ∀ j x, 0 ≤ f j x)
    (hg : ∀ x, HasSum (fun j => f j x) (g x))
    (hb : ∀ j, a j ≤ b j) (hc : HasSum b c) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ c := by
  have ha := hc.summable.of_nonneg_of_le (fun j => (h j).nonneg (hf j)) hb
  have h' := series h hf hg ha
  exact ⟨h'.integrable,h'.eq.le.trans (hasSum_le hb ha.hasSum hc)⟩

end ThreeSat.Mean
