module
public import SPAnalysis.MomentGram
import all SPAnalysis.MomentGram
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace NNReal

namespace SurveyPropagation.Fourier

def unitCoord (j : ℕ) : ModeSpace := Real.sqrt (((j:ℝ)+1)/2) • coordVector j

theorem unitCoord_orthonormal : Orthonormal ℝ unitCoord := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [unitCoord,real_inner_smul_left,real_inner_smul_right,coordinate_inner]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,if_pos rfl,←mul_assoc,←sq,Real.sq_sqrt (by positivity)]
    field_simp
  · simp [h]

theorem att_symmetric (ρ : ℝ≥0) (w : Law) (u v : ModeSpace) :
    ⟪attenuationMap ρ w u,v⟫=⟪u,attenuationMap ρ w v⟫ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [attenuation_rep ρ w u,attenuation_rep ρ w v] with ω hu hv
  rw [hu,hv]; simp [RCLike.inner_apply]; ring

theorem finite_bessel (ρ : ℝ≥0) (w : Law) (s : Finset ℕ) (v : ModeSpace) :
    ∑ j ∈ s, ⟪attenuationMap ρ w (unitCoord j),v⟫^2 ≤ ‖v‖^2 := by
  simp_rw [att_symmetric]
  have b := unitCoord_orthonormal.sum_inner_products_le (s := s) (attenuationMap ρ w v)
  simp only [Real.norm_eq_abs,sq_abs] at b
  exact b.trans (pow_le_pow_left₀ (norm_nonneg _) (attenuation_contracts ..) _)

section FiniteForms
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A synthesis norm bound also bounds its transposed analysis map, on the same finite coordinates. -/
theorem analysis_of_synthesis (s : Finset ι) (V : ι → E) {q : ℝ} (q0 : 0 ≤ q)
    (upper : ∀ c : ι → ℝ, ‖∑ j ∈ s, c j • V j‖^2 ≤ q*∑ j ∈ s, (c j)^2) (g : E) :
    ∑ j ∈ s, (inner ℝ (V j) g)^2 ≤ q*‖g‖^2 := by
  let c (j : ι) := inner ℝ (V j) g
  let y := ∑ j ∈ s, c j • V j
  let A := ∑ j ∈ s, (c j)^2
  have a0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ink : inner ℝ y g=A := by
    simp only [y,A,c,sum_inner,real_inner_smul_left,sq]
  have bound := norm_inner_le_norm (𝕜 := ℝ) y g
  rw [ink,Real.norm_of_nonneg a0] at bound
  have step := (sq_le_sq₀ a0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr bound
  rw [mul_pow] at step
  have endb := mul_le_mul_of_nonneg_right (upper c) (sq_nonneg ‖g‖)
  change ‖y‖^2*‖g‖^2 ≤ (q*A)*‖g‖^2 at endb
  change A ≤ _
  by_cases hp : 0 < A
  · apply (le_of_mul_le_mul_left _ hp : A ≤ q*‖g‖^2)
    nlinarith only [step,endb]
  · have hzero := le_antisymm (not_lt.mp hp) a0
    rw [hzero]; positivity

theorem synthesis_of_analysis (s : Finset ι) (V : ι → E) {q : ℝ} (q0 : 0 ≤ q)
    (upper : ∀ g : E, (∑ j ∈ s, (inner ℝ (V j) g)^2) ≤ q*‖g‖^2) (c : ι → ℝ) :
    ‖∑ j ∈ s, c j • V j‖^2 ≤ q*∑ j ∈ s, (c j)^2 := by
  let y := ∑ j ∈ s, c j • V j
  let S := ∑ j ∈ s, (c j)^2
  have s0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have ink : (∑ j ∈ s, c j*inner ℝ (V j) y)=‖y‖^2 := by
    rw [←real_inner_self_eq_norm_sq]; conv_rhs => lhs; unfold y
    simp only [sum_inner,real_inner_smul_left]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s c (fun j => inner ℝ (V j) y)
  rw [ink] at cs
  have endb := mul_le_mul_of_nonneg_left (upper y) s0
  change ‖y‖^2 ≤ q*S
  by_cases hp : 0 < ‖y‖^2
  · apply (le_of_mul_le_mul_left _ hp : ‖y‖^2 ≤ q*S)
    change (‖y‖^2)^2 ≤ S*_ at cs
    nlinarith only [cs,endb]
  · exact (not_lt.mp hp).trans (mul_nonneg q0 s0)

end FiniteForms

/-- A bound on the first H weighted columns controls every finite section.
The Bessel inequality covers every other coordinate in the same metric. -/
theorem all_finite_sections (ρ : ℝ≥0) (w : Law) (H : ℕ) (a d : ℕ → ℝ)
    (d0 : ∀ i, 0 ≤ d i) {τ σ : ℝ} (t0 : 0 ≤ τ) (s0 : 0 ≤ σ)
    (major : ∀ i, a i ≤ τ + if i<H then d i else 0)
    (head : ∀ c : ℕ → ℝ, ‖∑ i ∈ Finset.range H, c i • (Real.sqrt (d i) • attenuationMap ρ w (unitCoord i))‖^2 ≤
       σ*∑ i ∈ Finset.range H, (c i)^2) (s : Finset ℕ) (g : ModeSpace) :
    (∑ i ∈ s, a i*(inner ℝ (attenuationMap ρ w (unitCoord i)) g)^2) ≤ (τ+σ)*‖g‖^2 := by
  let F (i : ℕ) := (inner ℝ (attenuationMap ρ w (unitCoord i)) g)^2
  have f0 (i : ℕ) : 0 ≤ F i := sq_nonneg _
  have h := analysis_of_synthesis (Finset.range H) _ s0 head g
  simp only [real_inner_smul_left,mul_pow,Real.sq_sqrt (d0 _)] at h
  have tail := mul_le_mul_of_nonneg_left (finite_bessel ρ w s g) t0
  change τ*(∑ i ∈ s, F i) ≤ _ at tail
  have upto : (∑ i ∈ s, (if i<H then d i else 0)*F i) ≤ ∑ i ∈ Finset.range H, d i*F i := by
    classical
    simp_rw [ite_mul,zero_mul,←Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ _; exact mul_nonneg (d0 _) (f0 _)
  calc
    _ ≤ ∑ i ∈ s, (τ+(if i<H then d i else 0))*F i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (major i) (f0 i)
    _ = τ*(∑ i ∈ s, F i) + ∑ i ∈ s, (if i<H then d i else 0)*F i := by
      simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ τ*‖g‖^2+σ*‖g‖^2 := add_le_add tail (upto.trans h)
    _ = _ := by ring

end SurveyPropagation.Fourier
