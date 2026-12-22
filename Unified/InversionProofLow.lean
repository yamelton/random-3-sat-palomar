module
public import Unified.InversionProofLogistic
import all Unified.InversionProofLogistic
@[expose] public section

/-! Unfolding the frequency weights at index zero. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def weighted (k : ℕ) (μ : Measure ℝ) (w : ℝ → ℝ) : Measure Point :=
  tag k (μ.withDensity fun t => ENNReal.ofReal (w t))

instance (k : ℕ) (μ : Measure ℝ) [SFinite μ] (w : ℝ → ℝ) : SFinite (weighted k μ w) := by
  unfold weighted; infer_instance

theorem weighted_integral {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ t, 0 ≤ w t)
    {k : ℕ} {μ : Measure ℝ} {f : Point → ℂ} (hm : Measurable f)
    {g : ℝ → ℂ} {c : ℂ}
    (e : ∀ᵐ t ∂μ, ↑(w t) * f (k,t) = g t)
    (hi : Integrable g μ) (hc : (∫ t, g t ∂μ) = c) :
    Integrable f (weighted k μ w) ∧ (∫ i, f i ∂weighted k μ w) = c := by
  have E : (fun t => (ENNReal.ofReal (w t)).toReal • f (k,t)) =ᵐ[μ] g := by
    filter_upwards [e] with t ht
    simpa only [ENNReal.toReal_ofReal (hn t),Complex.real_smul] using ht
  have h : ∀ᵐ t ∂μ, ENNReal.ofReal (w t) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [weighted,tag_integrable _ _ hm,tag_int _ _ hm,integral_withDensity_eq_integral_toReal_smul
    hw.ennreal_ofReal h,integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal h]
  exact ⟨hi.congr E.symm,(integral_congr_ae E).trans hc⟩

def lowWeight (s : ℝ) := 1 / (1/4 + s^2)
def low := weighted 0 seed lowWeight
instance : SFinite low := by unfold low; infer_instance

theorem split_low (x s : ℝ) :
    ↑(lowWeight s) * phase x s =
      phase x s / offset s + conj (phase (-x) s / offset s) := by
  have e : conj (phase (-x) s) = phase x s := by
    rw [phase,← Complex.exp_conj,phase]
    simp
  rw [map_div₀,e]
  have h : offset s ≠ 0 := fun h => (offset_pos s).ne' (by rw [h]; rfl)
  have hc : conj (offset s) ≠ 0 := (map_ne_zero _).2 h
  have hh : offset s * conj (offset s) = ↑((1/4:ℝ)+s^2) := by
    unfold offset
    simp only [map_add,map_mul,map_div₀,map_one,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    linear_combination -(s:ℂ)^2 * Complex.I_sq
  rw [lowWeight,Complex.ofReal_div,← hh,Complex.ofReal_one]
  field_simp
  have he : offset s + conj (offset s) = 1 := by
    simp only [offset,map_add,map_mul,map_div₀,map_one,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    ring
  linear_combination -phase x s * he

theorem primitive_real (x : ℝ) :
    Integrable (fun s => ↑(lowWeight s) * phase x s) seed ∧
    (∫ s, ↑(lowWeight s) * phase x s ∂seed) =
      ↑(soft x / Real.exp (x/2) + soft (-x) / Real.exp (-x/2)) := by
  obtain ⟨hi,he⟩ := primitive x
  obtain ⟨hi',he'⟩ := primitive (-x)
  have hj : Integrable (fun s => conj (phase (-x) s / offset s)) seed := by
    apply hi'.mono (Complex.continuous_conj.comp_aestronglyMeasurable hi'.1)
    exact Eventually.of_forall fun s => (Complex.norm_conj _).le
  simp_rw [split_low]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_conj,he,he', Complex.conj_ofReal,Complex.ofReal_add]

end Stationarity.PoissonMix.Inversion
