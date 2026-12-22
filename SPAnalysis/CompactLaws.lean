module
/-
The compact-space argument is adapted from Sébastien Gouëzel's proof of
Prokhorov's theorem in mathlib (commit 6712d822e6ef68, Apache 2.0).
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
-/
public import SPAnalysis.DensityPanels
import all SPAnalysis.DensityPanels
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section


noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal CompactlySupported BoundedContinuousFunction

namespace SurveyPropagation

/-- Weak compactness of probability laws on the compact interval to which
we adjoin the right endpoint of the message space. -/
theorem compact_probability_on_compact (E : Type*) [TopologicalSpace E]
    [CompactSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E] :
    IsCompact (univ : Set (ProbabilityMeasure E)) := by
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro F _
  let bound (g : C_c(E, ℝ)) := ‖BoundedContinuousFunction.mkOfCompact g.toContinuousMap‖
  have L (g : C_c(E, ℝ)) : ∃ v : ℝ, Tendsto
      (fun μ : ProbabilityMeasure E => ∫ x, g x ∂(μ : Measure E)) F (𝓝 v) := by
    let a (μ : ProbabilityMeasure E) := ∫ x, g x ∂(μ : Measure E)
    have b (μ : ProbabilityMeasure E) : ‖a μ‖ ≤ bound g := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc (∫ x, ‖g x‖ ∂(μ : Measure E)) ≤ ∫ _, bound g ∂(μ : Measure E) := by
             apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (integrable_const _)
             exact ae_of_all _ (fun x => (BoundedContinuousFunction.mkOfCompact g.toContinuousMap).norm_coe_le_norm x)
           _ = bound g := by simp
    obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (F.map a)
      (show Icc (-(bound g)) (bound g) ∈ F.map a from
        Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall
          (fun μ : ProbabilityMeasure E => abs_le.mp (by simpa only [← Real.norm_eq_abs] using b μ))))
    exact ⟨v,hv⟩
  choose val lim using L
  let Λ : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := val
      map_add' := fun g h => by
        apply tendsto_nhds_unique (lim (g+h))
        convert (lim g).add (lim h) using 1
        funext μ
        exact integral_add (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
          (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport)
      map_smul' := fun c g => by
        apply tendsto_nhds_unique (lim (c • g))
        convert (lim g).const_mul c using 1
        funext μ
        exact integral_const_mul c _
      monotone' := fun g h le => le_of_tendsto_of_tendsto' (lim g) (lim h)
        (fun μ => integral_mono (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
          (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport) le) }
  let ν := RealRMK.rieszMeasure Λ
  let one : C_c(E, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  have oneval : val one = 1 := tendsto_nhds_unique (lim one) (by simpa [one] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := (F : Filter (ProbabilityMeasure E)))))
  have mass : ν.real univ = 1 := by
    have h := RealRMK.integral_rieszMeasure Λ one
    change (∫ _, (1:ℝ) ∂ν) = val one at h
    simpa [oneval] using h
  have hfinite : ν univ ≠ ∞ := by
    intro h
    simp [measureReal_def,h] at mass
  have probability : IsProbabilityMeasure ν := isProbabilityMeasure_iff.mpr (by
    rw [← ofReal_measureReal hfinite,mass,ENNReal.ofReal_one])
  let μ : ProbabilityMeasure E := ⟨ν, probability⟩
  refine ⟨μ, mem_univ _, ?_⟩
  change Tendsto id F (𝓝 μ)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let h : C_c(E, ℝ) := ⟨g.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
  have e := RealRMK.integral_rieszMeasure Λ h
  change (∫ x, g x ∂ν) = val h at e
  change Tendsto (fun ρ : ProbabilityMeasure E => ∫ x, h x ∂(ρ : Measure E)) F (𝓝 (∫ x, g x ∂ν))
  rw [e]
  exact lim h

end SurveyPropagation
