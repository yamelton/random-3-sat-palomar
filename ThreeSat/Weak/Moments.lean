module
public import ThreeSat.Weak.Compact
import all ThreeSat.Weak.Compact
@[expose] public section


/-! A multiplicatively closed separating family determines a
probability on a compact space and controls every continuous test. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

variable {Ω ι : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [T2Space Ω] [BorelSpace Ω]


structure Tests (Ω ι : Type) [TopologicalSpace Ω] where
  funs : ι → Ω → ℝ
  cont : ∀ i, Continuous (funs i)
  one : ∃ i, ∀ x, funs i x = 1
  mult : ∀ i j, ∃ k, ∀ x, funs k x = funs i x * funs j x
  separates : ∀ x y, x ≠ y → ∃ i, funs i x ≠ funs i y

namespace Tests
variable (D : Tests Ω ι)

def works (R : C(Ω,ℝ) → Prop) (add : ∀ f g, R f → R g → R (f+g))
    (scale : ∀ c : ℝ, ∀ f, R f → R (c • f)) : Subalgebra ℝ C(Ω,ℝ) where
  carrier := {f | ∀ g, R g → R (f*g)}
  add_mem' := fun {f g} hf hg h hh => by rw [add_mul]; exact add _ _ (hf h hh) (hg h hh)
  mul_mem' := fun {f g} hf hg h hh => by rw [mul_assoc]; exact hf _ (hg h hh)
  algebraMap_mem' := fun c h hh => by rw [← Algebra.smul_def]; exact scale c h hh
  zero_mem' := fun h hh => by simpa using scale 0 h hh
  one_mem' := fun h hh => by simpa

omit [MeasurableSpace Ω] [T2Space Ω] [BorelSpace Ω] in
theorem approximate (R : C(Ω,ℝ) → Prop) (add : ∀ f g, R f → R g → R (f+g))
    (scale : ∀ c : ℝ, ∀ f, R f → R (c • f)) (one : R 1)
    (test : ∀ i, ∀ g, R g → R (⟨D.funs i,D.cont i⟩*g))
    {f : Ω → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ g : C(Ω,ℝ), R g ∧ ∀ x, |g x-f x| < ε := by
  let W := works R add scale
  have hw : W.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := D.separates _ _ hxy
    exact ⟨_,⟨⟨D.funs i,D.cont i⟩,test i,rfl⟩,hi⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    W hw f hf ε he
  refine ⟨g.val,?_,fun x => (Real.norm_eq_abs _).symm.trans_lt (hg x)⟩
  have hh : ∀ p : C(Ω,ℝ), R p → R (g.val*p) := g.property
  simpa only [mul_one] using hh 1 one

variable {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [T2Space Ω] in
theorem near {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (h : ∀ x, |g x-f x| < ε) :
    |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| ≤ ε := by
  rw [← integral_sub (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => g x - f x)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h x).le)).trans
    (by simp)

omit [T2Space Ω] in
theorem ext [HasOuterApproxClosed Ω]
    (he : ∀ i, (∫ x, D.funs i x ∂μ) = ∫ x, D.funs i x ∂ν) : μ = ν := by
  let R (f : C(Ω,ℝ)) := ∀ i, (∫ x, D.funs i x * f x ∂μ) = ∫ x, D.funs i x * f x ∂ν
  have hi (ρ : Measure Ω) [IsProbabilityMeasure ρ] (i : ι) (f : C(Ω,ℝ)) :
      Integrable (fun x => D.funs i x * f x) ρ :=
    ((D.cont i).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have add (f g) (hf : R f) (hg : R g) : R (f+g) := by
    intro i
    simp only [ContinuousMap.add_apply,mul_add,integral_add (hi _ _ _) (hi _ _ _),hf i,hg i]
  have scale (c : ℝ) (f) (hf : R f) : R (c • f) := by
    intro i
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (D.funs i _) c,
      integral_const_mul,hf i]
  have one : R 1 := fun i => by simpa using he i
  have test (j : ι) (f) (hf : R f) : R (⟨D.funs j,D.cont j⟩*f) := by
    intro i
    obtain ⟨k,hk⟩ := D.mult i j
    simpa only [hk,mul_assoc] using! hf k
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨g,hg,hh⟩ := D.approximate R add scale one test f.continuous
    (show 0 < ε/2 by positivity)
  obtain ⟨i,hi⟩ := D.one
  have eq : (∫ x, g x ∂μ) = ∫ x, g x ∂ν := by simpa only [hi,one_mul] using hg i
  have hm := abs_le.mp (near (μ := μ) f.continuous g.continuous hh)
  have hn := abs_le.mp (near (μ := ν) f.continuous g.continuous hh)
  exact abs_le.mpr ⟨by linarith only [hm,hn,eq],by linarith only [hm,hn,eq]⟩

end Tests
end ThreeSat.Weak
