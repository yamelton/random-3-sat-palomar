module
public import ThreeSat.Law.Measure
import all ThreeSat.Law.Measure
@[expose] public section


/-! Compactness for limits of finite laws. A positive functional is
obtained by taking limits along one ultrafilter. Riesz representation
and first countability then give a single subsequence. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

open CompactlySupported CompactlySupportedContinuousMap

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

theorem limit_exists (P : ℕ → Law Ω) (u : Ultrafilter ℕ) (f : C_c(Ω, ℝ)) :
    ∃ a : ℝ, Tendsto (fun n => (P n).E f) u (𝓝 a) := by
  obtain ⟨B,hb⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have he (n : ℕ) : (P n).E f ∈ Set.Icc (-B) B :=
    abs_le.mp (((P n).E_abs _).trans ((P n).E_le fun x _ =>
      (Real.norm_eq_abs _).symm.le.trans (hb x (Set.mem_univ _))))
  obtain ⟨a,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds
    (u.map (fun n => (P n).E f)) (by
      rw [Ultrafilter.coe_map]; exact tendsto_principal.mpr (Eventually.of_forall he))
  exact ⟨a,h⟩

theorem limit_map (P : ℕ → Law Ω) (u : Ultrafilter ℕ) :
    ∃ Λ : C_c(Ω, ℝ) →ₚ[ℝ] ℝ, ∀ f : C_c(Ω, ℝ),
      Tendsto (fun n => (P n).E f) u (𝓝 (Λ f)) := by
  choose L hL using limit_exists P u
  let L' : C_c(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique (hL (f+g)) (((hL f).add (hL g)).congr'
        (Eventually.of_forall fun n => ((P n).E_add f g).symm))
      map_smul' := fun t f => tendsto_nhds_unique (hL (t • f)) (((hL f).const_mul t).congr'
        (Eventually.of_forall fun n => ((P n).E_scale t f).symm)) }
  exact ⟨PositiveLinearMap.mk₀ L' (fun f hf =>
    ge_of_tendsto' (hL f) fun n => (P n).E_nonneg fun x => hf x),hL⟩

variable [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]

theorem limit_probability (P : ℕ → Law Ω) (u : Ultrafilter ℕ) :
    ∃ μ : ProbabilityMeasure Ω, Tendsto (fun n => (P n).probability) u (𝓝 μ) := by
  obtain ⟨L,hL⟩ := limit_map P u
  let μ := RealRMK.rieszMeasure L
  have ht (f : Ω → ℝ) (hf : Continuous f) :
      Tendsto (fun n => (P n).E f) u (𝓝 (∫ x, f x ∂μ)) := by
    let g : C_c(Ω, ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩
    exact (show (∫ x, f x ∂μ) = L g from RealRMK.integral_rieszMeasure L g).symm ▸ hL g
  have he : (∫ _ : Ω, (1:ℝ) ∂μ) = 1 :=
    tendsto_nhds_unique (ht _ continuous_const) (by simp)
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at he
  have hn : μ Set.univ ≠ ⊤ := by intro e; rw [e,ENNReal.toReal_top] at he; exact zero_ne_one he
  have hm : IsProbabilityMeasure μ :=
    ⟨by rw [← ENNReal.ofReal_toReal hn,he,ENNReal.ofReal_one]⟩
  refine ⟨⟨μ,hm⟩,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro f
  exact (ht f f.continuous).congr' (Eventually.of_forall fun n => ((P n).integral_E f).symm)

theorem compact [FirstCountableTopology (ProbabilityMeasure Ω)] (P : ℕ → Law Ω) :
    ∃ (μ : ProbabilityMeasure Ω) (m : ℕ → ℕ), StrictMono m ∧
      ∀ f : Ω → ℝ, Continuous f →
        Tendsto (fun n => (P (m n)).E f) atTop (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  obtain ⟨μ,hμ⟩ := limit_probability P (Ultrafilter.of atTop)
  obtain ⟨m,hm,hl⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq
    (hμ.mapClusterPt.mono (Ultrafilter.of_le _))
  refine ⟨μ,m,hm,fun f hf => ?_⟩
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl
    (BoundedContinuousFunction.mkOfCompact (⟨f,hf⟩ : C(Ω,ℝ)))
  exact hh.congr' (Eventually.of_forall fun n => (P (m n)).integral_E f)

end ThreeSat.Weak


