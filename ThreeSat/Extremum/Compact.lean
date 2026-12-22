module
public import ThreeSat.Extremum.Close
import all ThreeSat.Extremum.Close
@[expose] public section


/-! Compactness for experiments with a fixed prior. The posterior belongs
to a compact interval. The prior has a fixed law on a half-open interval. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


open ThreeSat.Weak TopologicalSpace CompactlySupported CompactlySupportedContinuousMap

section
variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [T2Space Ω] [BorelSpace Ω]

omit [T2Space Ω] in
theorem limit_map (P : ℕ → ProbabilityMeasure Ω) (u : Ultrafilter ℕ) :
    ∃ Λ : C_c(Ω, ℝ) →ₚ[ℝ] ℝ, ∀ f : C_c(Ω,ℝ),
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure Ω)) u (𝓝 (Λ f)) := by
  have he (f : C_c(Ω,ℝ)) : ∃ a : ℝ,
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure Ω)) u (𝓝 a) := by
    obtain ⟨B,hb⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    have hh (n : ℕ) : (∫ x, f x ∂(P n : Measure Ω)) ∈ Icc (-B) B := by
      rw [Set.mem_Icc,← abs_le,← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := B) ?_).trans (by simp)
      exact ae_of_all _ fun x => hb x (Set.mem_univ _)
    obtain ⟨a,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds
      (u.map (fun n => ∫ x, f x ∂(P n : Measure Ω))) (by
        rw [Ultrafilter.coe_map]; exact tendsto_principal.mpr (Eventually.of_forall hh))
    exact ⟨a,h⟩
  choose L hL using he
  have hi (n : ℕ) (f : C_c(Ω,ℝ)) : Integrable f (P n : Measure Ω) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L' : C_c(Ω,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique (hL (f+g)) (((hL f).add (hL g)).congr'
        (Eventually.of_forall fun n => (integral_add (hi n f) (hi n g)).symm))
      map_smul' := fun t f => tendsto_nhds_unique (hL (t • f)) (((hL f).const_mul t).congr'
        (Eventually.of_forall fun n => (integral_const_mul t _).symm)) }
  exact ⟨PositiveLinearMap.mk₀ L' (fun f hf =>
    ge_of_tendsto' (hL f) fun _ => integral_nonneg (fun x => hf x)),hL⟩

theorem limit_prob (P : ℕ → ProbabilityMeasure Ω) (u : Ultrafilter ℕ) :
    ∃ μ : ProbabilityMeasure Ω, ∀ f : Ω → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure Ω)) u (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  obtain ⟨L,hL⟩ := limit_map P u
  let μ := RealRMK.rieszMeasure L
  have ht (f : Ω → ℝ) (hf : Continuous f) :
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure Ω)) u (𝓝 (∫ x, f x ∂μ)) := by
    let g : C_c(Ω, ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩
    exact (show (∫ x, f x ∂μ) = L g from RealRMK.integral_rieszMeasure L g).symm ▸ hL g
  have he : (∫ _ : Ω, (1:ℝ) ∂μ) = 1 :=
    tendsto_nhds_unique (ht _ continuous_const) (by simp)
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at he
  have hn : μ Set.univ ≠ ⊤ := by intro e; rw [e,ENNReal.toReal_top] at he; exact zero_ne_one he
  exact ⟨⟨μ,⟨by rw [← ENNReal.ofReal_toReal hn,he,ENNReal.ofReal_one]⟩⟩,ht⟩

end

def embed (p : Point) : Weak.Square := (closedMsg p.1,p.2)
def restrict (p : Weak.Square) : Point := (reopen p.1,p.2)
@[fun_prop] theorem embed_m : Measurable embed := by unfold embed; fun_prop
@[fun_prop] theorem restrict_m : Measurable restrict := by unfold restrict; fun_prop

theorem lift_prior {μ : Measure Weak.Square} [IsProbabilityMeasure μ]
    {ν : Measure Msg} (hp : μ.map Prod.fst = ν.map closedMsg) :
    (μ.map restrict).map Prod.fst = ν := by
  rw [Measure.map_map measurable_fst restrict_m,
    show Prod.fst ∘ restrict = reopen ∘ Prod.fst from rfl,← Measure.map_map reopen_m measurable_fst,
    hp,Measure.map_map reopen_m closed_m,show reopen ∘ closedMsg = id from funext reopen_closed,
    Measure.map_id]

theorem lift_mixed {μ : Measure Weak.Square} [IsProbabilityMeasure μ]
    {ν : Measure Msg} (hp : μ.map Prod.fst = ν.map closedMsg) (n l : ℕ) :
    (∫ p, Info.mixed n l p ∂μ.map restrict) = ∫ p, Weak.mixed.funs (l,n) p ∂μ := by
  have he : ∀ᵐ p ∂μ, closedMsg (reopen p.1) = p.1 := by
    refine ae_of_ae_map (μ := μ) (p := fun a => closedMsg (reopen a) = a)
      measurable_fst.aemeasurable ?_
    rw [hp]
    have hu : ∀ᵐ a ∂ν.map closedMsg, a.val < 1 :=
      (ae_map_iff closed_m.aemeasurable
        (measurableSet_lt measurable_subtype_coe measurable_const)).mpr (ae_of_all _ fun z => z.2.2)
    filter_upwards [hu] with z hz
    ext
    simp [closedMsg,reopen,hz]
  rw [integral_map restrict_m.aemeasurable (mixed_meas n l).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  change z.2.val^n * (closedMsg (reopen z.1)).val^l = z.1.val^l*z.2.val^n
  rw [hz,mul_comm]

end ThreeSat.Extremum
