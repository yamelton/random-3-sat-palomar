module
public import SPAnalysis.SeedExpansion
import all SPAnalysis.SeedExpansion
public import SPAnalysis.CoefficientMeasure
import all SPAnalysis.CoefficientMeasure
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators RealInnerProductSpace NNReal ENNReal
namespace SurveyPropagation.Fourier

private def slice (n : ℕ) (f : ℝ → ℝ) (ω : Frequencies) := if ω.1=n then f ω.2 else 0

private theorem mslice (n : ℕ) {f : ℝ → ℝ} (m : Measurable f) : Measurable (slice n f) := by
  apply measurable_from_prod_countable_right
  intro k; by_cases e : k=n <;> simp [slice,e,m,measurable_const]

private theorem integrated_slice (n : ℕ) {f : ℝ → ℝ}
    (i : Integrable (slice n f) frequencyMeasure) :
    (∫ ω, slice n f ω ∂frequencyMeasure) = ∫ t : ℝ, f t := by
  have eqn (k : ℕ) : (∫ t : ℝ, slice n f (k,t)) = if k=n then ∫ t, f t else 0 := by
    by_cases e : k=n <;> simp [slice,e]
  rw [frequencyMeasure,integral_prod _ i,integral_countable i.integral_prod_left]
  simp [eqn,measureReal_def]

/-- The expansion of a single sampled cosine integral in the inserted warning.
At a singular mode the weight may be a compensated cosine. -/
theorem warning_mode_series (n : ℕ) (H : ℝ → ℝ) (hm : Measurable H)
    (hi : Integrable (fun t => density n t*(H t)^2)) (p : Message) :
    HasSum (fun j => (∫ t : ℝ, H t*(density n t*(coefficient (node n t) (j+1)).re))*(p:ℝ)^(j+1))
      (∫ t : ℝ, H t*(density n t*feature n t p)) := by
  let W (t : ℝ) := Real.sqrt (density n t)*H t
  have wm : Measurable W := (density_meas n).sqrt.mul hm
  have mem : MemLp (slice n W) 2 frequencyMeasure := by
    apply (memLp_two_iff_integrable_sq (mslice n wm).aestronglyMeasurable).mpr
    let F := fun ω : Frequencies => (slice n W ω)^2
    have sec (k : ℕ) (t : ℝ) : F (k,t)=if k=n then density n t*(H t)^2 else 0 := by
      by_cases h : k=n <;> simp [F,slice,h,W,mul_pow,Real.sq_sqrt (density_nonneg n t)]
    have fm : Measurable F := (mslice n wm).pow_const 2
    apply (integrate_modes (v:=∫ t : ℝ, density n t*(H t)^2) fm (fun ω => sq_nonneg _) ?_ ?_).1
    · intro k; by_cases e : k=n <;> simp only [sec,e,if_true,if_false] <;> first | exact hi | exact integrable_zero _ _ _
    · have h (k : ℕ) : (∫ t : ℝ, F (k,t)) = if k=n then ∫ t, density n t*(H t)^2 else 0 := by
        by_cases e : k=n <;> simp [sec,e]
      simp_rw [h]; exact hasSum_ite_eq n _
  let v : ModeSpace := mem.toLp _
  have rep : (fun ω => v ω) =ᵐ[frequencyMeasure] slice n W := mem.coeFn_toLp
  have pairing (u : ModeSpace) (g : Frequencies → ℝ)
      (ug : (fun ω => u ω) =ᵐ[frequencyMeasure] fun ω => Real.sqrt (density ω.1 ω.2)*g ω) :
      inner ℝ v u = ∫ t : ℝ, H t*(density n t*g (n,t)) := by
    let f (t : ℝ) := H t*(density n t*g (n,t))
    have eqn : (fun ω : Frequencies => inner ℝ (v ω) (u ω)) =ᵐ[frequencyMeasure] slice n f := by
      filter_upwards [rep,ug] with ω a b
      rcases ω with ⟨k,t⟩
      rw [a,b]
      by_cases e : k=n
      · subst k
        simp only [slice,if_true,f,W,RCLike.inner_apply,conj_trivial]
        linear_combination (H t*g (n,t))*(Real.sq_sqrt (density_nonneg n t))
      · simp [slice,e]
    have pairInt := L2.integrable_inner (𝕜:=ℝ) v u
    rw [L2.inner_def,integral_congr_ae eqn,integrated_slice n (pairInt.congr eqn)]
  have hs := (innerSL ℝ v).hasSum (seed_expansion p)
  simp only [innerSL_apply_apply,real_inner_smul_right,pairing _ _ (seed_rep p),
    pairing _ _ (coordVector_rep _)] at hs
  exact hs.congr_fun (fun j => mul_comm _ _)

end SurveyPropagation.Fourier
