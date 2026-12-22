module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
@[expose] public section


/-!
# Determinacy of the calibrated posterior law

The first coordinate is the
prior and the second is the posterior. All measures are Borel measures
on the compact square, with both boundary values allowed.
-/

open MeasureTheory
namespace Stationarity
noncomputable section

abbrev Square := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

def mixedMoment (μ : Measure Square) (n l : ℕ) : ℝ :=
  ∫ p, (p.2 : ℝ) ^ n * (p.1 : ℝ) ^ l ∂μ

/-- Only polynomial test functions of the prior are needed for calibration. -/
def Calibrated (μ : Measure Square) : Prop :=
  ∀ l : ℕ, mixedMoment μ 1 l = mixedMoment μ 0 (l + 1)

/-- The usual test-function formulation of calibration suffices. -/
theorem calibrated_of_integral (μ : Measure Square)
    (h : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      ∫ p, (p.2 : ℝ) * f p.1 ∂μ = ∫ p, (p.1 : ℝ) * f p.1 ∂μ) :
    Calibrated μ := by
  intro l
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x => (x : ℝ) ^ l, continuous_subtype_val.pow l⟩
  simpa only [mixedMoment, pow_one, pow_zero, one_mul, mul_one, pow_succ', f,
    ContinuousMap.coe_mk] using h f

private def monoSquare (n l : ℕ) : C(Square, ℝ) :=
  ⟨fun p => (p.2 : ℝ) ^ n * (p.1 : ℝ) ^ l,
    ((continuous_subtype_val.comp continuous_snd).pow n).mul
      ((continuous_subtype_val.comp continuous_fst).pow l)⟩

private def squareMonomials : Submonoid C(Square, ℝ) where
  carrier := {f | ∃ n l, f = monoSquare n l}
  one_mem' := by
    refine ⟨0, 0, ?_⟩
    ext x
    simp [monoSquare]
  mul_mem' := by
    rintro f g ⟨n,l,rfl⟩ ⟨m,j,rfl⟩
    refine ⟨n + m, l + j, ?_⟩
    ext x
    simp only [monoSquare, ContinuousMap.mul_apply, ContinuousMap.coe_mk, pow_add]
    exact mul_mul_mul_comm ..

private def polynomialSquare : Subalgebra ℝ C(Square, ℝ) :=
  Algebra.adjoin ℝ (squareMonomials : Set C(Square, ℝ))

private theorem monomial_mem (n l : ℕ) : monoSquare n l ∈ polynomialSquare :=
  Algebra.subset_adjoin (show monoSquare n l ∈ squareMonomials from ⟨n,l,rfl⟩)

private theorem polynomial_separates : polynomialSquare.SeparatesPoints := by
  intro p q hpq
  by_cases h : p.1 = q.1
  · have hh : (p.2 : ℝ) ≠ (q.2 : ℝ) :=
      fun he => hpq (Prod.ext h (Subtype.ext he))
    exact ⟨⇑(monoSquare 1 0), ⟨_, monomial_mem 1 0, rfl⟩, by simpa [monoSquare] using hh⟩
  · have hh : (p.1 : ℝ) ≠ (q.1 : ℝ) := fun he => h (Subtype.ext he)
    exact ⟨⇑(monoSquare 0 1), ⟨_, monomial_mem 0 1, rfl⟩, by simpa [monoSquare] using hh⟩

private theorem int_square (μ : Measure Square) [IsProbabilityMeasure μ]
    (f : C(Square, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_square_integral (μ : Measure Square) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(Square, ℝ) => ∫ p, f p ∂μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (int_square μ f) (int_square μ g)]
  have h : ∀ᵐ p ∂μ, ‖f p - g p‖ ≤ ‖f - g‖ :=
    Filter.Eventually.of_forall fun p => (f-g).norm_coe_le_norm p
  simpa using norm_integral_le_of_norm_le_const h

theorem eq_of_all_mixedMoment {μ ν : Measure Square}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ n l : ℕ, mixedMoment μ n l = mixedMoment ν n l) : μ = ν := by
  let S := {f : C(Square, ℝ) | (∫ p, f p ∂μ) = ∫ p, f p ∂ν}
  have closed : IsClosed S :=
    isClosed_eq (continuous_square_integral μ) (continuous_square_integral ν)
  have incl : ↑polynomialSquare ⊆ S := by
    intro f hf
    change f ∈ (Algebra.adjoin ℝ (squareMonomials : Set C(Square, ℝ))).toSubmodule at hf
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
    change (∫ p, f p ∂μ) = ∫ p, f p ∂ν
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨n,l,rfl⟩ := h
      exact hm n l
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply, integral_add (int_square μ f) (int_square μ g),
        integral_add (int_square ν f) (int_square ν g), hf, hg]
    | smul a f _ hf =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, hf]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply closure_minimal incl closed (show f.toContinuousMap ∈ closure ↑polynomialSquare from ?_)
  change f.toContinuousMap ∈ polynomialSquare.topologicalClosure
  rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    polynomialSquare polynomial_separates]
  exact Algebra.mem_top

theorem eq_of_mixedMoment {μ ν : Measure Square}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprior : μ.map Prod.fst = ν.map Prod.fst)
    (hμ : Calibrated μ) (hν : Calibrated ν)
    (hm : ∀ n l : ℕ, mixedMoment μ (n+2) l = mixedMoment ν (n+2) l) : μ = ν := by
  have h0 (l : ℕ) : mixedMoment μ 0 l = mixedMoment ν 0 l := by
    let f := fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)^l
    have hc : Continuous f := continuous_subtype_val.pow l
    have he := congrArg (fun m => ∫ p, f p ∂m) hprior
    simp only [integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable] at he
    simpa only [mixedMoment, pow_zero, one_mul, f] using he
  apply eq_of_all_mixedMoment
  intro n l
  match n with
  | 0 => exact h0 l
  | 1 => rw [hμ l, hν l, h0]
  | n+2 => exact hm n l

end
end Stationarity
