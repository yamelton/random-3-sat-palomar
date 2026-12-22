module
public import MeasurePort
public import ThreeSat.Thin.Action
import all ThreeSat.Thin.Action
public import ThreeSat.Weak.Cube
import all ThreeSat.Weak.Cube
@[expose] public section


/-! Conditional moment identities on a compact set determine the integrals
against any integrable function of the prior. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


open scoped ENNReal
open TopologicalSpace

section
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω}
  {f : Ω → ℝ} {a : ℝ} {g : Ω → Γ}

def biased (μ : Measure Ω) (f : Ω → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (f x)

theorem prob_bias (hn : ∀ x, 0 ≤ f x) (h : Mean μ f 1) :
    IsProbabilityMeasure (biased μ f) := by
  constructor
  rw [biased,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ hn),h.eq,
    ENNReal.ofReal_one]

theorem bias_eq (μ : Measure Ω) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (v : Ω → ℝ) :
    (∫ x, v x ∂biased μ f) = ∫ x, f x * v x ∂μ := by
  unfold biased
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem bias_int (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) {v : Ω → ℝ} :
    Integrable v (biased μ f) ↔ Integrable (fun x => f x * v x) μ := by
  unfold biased
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem bias_read (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hg : Measurable g)
    {v : Γ → ℝ} (hh : Mean ((biased μ f).map g) v a) :
    Mean μ (fun x => f x * v (g x)) a := by
  have he := mean_pull hg rfl hh
  exact ⟨(bias_int hm hn).mp he.integrable,(bias_eq μ hm hn _).symm.trans he.eq⟩

end

section
variable {Ω Γ ι : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
  [TopologicalSpace Γ] [CompactSpace Γ] [BorelSpace Γ]
  [HasOuterApproxClosed Γ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {g : Ω → Γ}

theorem test_zero (D : Weak.Tests Γ ι) (hm : Measurable f)
    (hn : ∀ x, -1 ≤ f x) (hg : Measurable g)
    (he : ∀ i, Mean μ (fun p => f p * D.funs i (g p)) 0)
    {v : Γ → ℝ} (hv : Measurable v) (hi : Integrable (fun p => v (g p)) μ) :
    Mean μ (fun p => f p * v (g p)) 0 := by
  let w (p : Ω) := f p + 1
  have hz (p : Ω) : 0 ≤ w p := by unfold w; linarith only [hn p]
  have hw : Measurable w := hm.add measurable_const
  obtain ⟨i,hi'⟩ := D.one
  have hf : Mean μ f 0 := (he i).congr (fun p => by simp [hi'])
  have hp := prob_bias hz ((hf.add (Mean.const μ 1)).congr (fun _ => rfl) (by ring))
  haveI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  haveI : IsProbabilityMeasure ((biased μ w).map g) :=
    Measure.isProbabilityMeasure_map hg.aemeasurable
  have hq : (biased μ w).map g = μ.map g := by
    refine D.ext fun j => ?_
    have hj := (D.cont j).measurable
    have hc : Integrable (D.funs j) (μ.map g) :=
      (D.cont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_map hg.aemeasurable hj.aestronglyMeasurable,bias_eq μ hw hz]
    exact ((he j).add (mean_pull hg rfl (Mean.of_int hc))).congr
      (g := fun p => w p * D.funs j (g p)) (fun p => by unfold w; ring)
      (zero_add _) |>.eq
  have he' : Mean (μ.map g) v (∫ p, v (g p) ∂μ) :=
    ⟨(integrable_map_measure hv.aestronglyMeasurable hg.aemeasurable).mpr hi,
      integral_map hg.aemeasurable hv.aestronglyMeasurable⟩
  rw [← hq] at he'
  exact ((bias_read hw hz hg he').sub (Mean.of_int hi)).congr
    (fun p => by unfold w; ring) (sub_self _)

end

end ThreeSat.Extremum
