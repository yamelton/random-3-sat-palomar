module
public import Stationarity.Endpoints
import all Stationarity.Endpoints
public import Stationarity.LogMoment
import all Stationarity.LogMoment
@[expose] public section


/-! Prior moment inequalities for the logarithmic estimate. -/
open MeasureTheory Set
noncomputable section
namespace Stationarity

def priorPower (Q : Law) (n : ℕ) := mixedMoment (Q : Measure Square) 0 n

variable {Q : Law} {ρ : ProbabilityMeasure UnitI}

theorem priorPower_integral (Q : Law) (j : ℕ) :
    (∫ p : Square, (p.1:ℝ)^j ∂(Q : Measure Square)) = priorPower Q j := by
  simp [priorPower,mixedMoment]

theorem priorPower_int (Q : Law) (j : ℕ) :
    Integrable (fun p : Square => (p.1:ℝ)^j) (Q : Measure Square) :=
  ((continuous_subtype_val.comp continuous_fst).pow j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Covariance of two increasing powers under the first-moment bias.
This uses the whole prior law and needs no independence of the reports. -/
theorem prior_logconvex (Q : Law) (m l : ℕ) :
    priorPower Q (m+1)*priorPower Q (l+1) ≤ priorPower Q (m+1+l)*priorPower Q 1 := by
  let X (p : Square) := (p.1:ℝ)
  let b := priorPower Q
  have pos (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x^(m+1)*y^(l+1)+x^(l+1)*y^(m+1) ≤ x^(m+1+l)*y^1+x^1*y^(m+1+l) := by
    have H : 0 ≤ (x^m-y^m)*(x^l-y^l) := by
      rcases le_total x y with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
          (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
    simp only [pow_add,pow_one]
    linarith only [mul_nonneg (mul_nonneg hx hy) H]
  have h (x : ℝ) (hx : 0 ≤ x) :
      x^(m+1)*b (l+1)+x^(l+1)*b (m+1) ≤ x^(m+1+l)*b 1+x^1*b (m+1+l) := by
    have H := integral_mono
      (((priorPower_int Q (l+1)).const_mul (x^(m+1))).add
        ((priorPower_int Q (m+1)).const_mul (x^(l+1))))
      (((priorPower_int Q 1).const_mul (x^(m+1+l))).add
        ((priorPower_int Q (m+1+l)).const_mul (x^1)))
      (fun p => pos x (X p) hx p.1.property.1)
    simp only [Pi.add_apply, integral_add ((priorPower_int Q _).const_mul _)
      ((priorPower_int Q _).const_mul _), integral_const_mul, priorPower_integral] at H
    exact H
  have H := integral_mono
    (((priorPower_int Q (m+1)).mul_const (b (l+1))).add
      ((priorPower_int Q (l+1)).mul_const (b (m+1))))
    (((priorPower_int Q (m+1+l)).mul_const (b 1)).add
      ((priorPower_int Q 1).mul_const (b (m+1+l))))
    (fun p => h (X p) p.1.property.1)
  simp only [Pi.add_apply, integral_add ((priorPower_int Q _).mul_const _)
    ((priorPower_int Q _).mul_const _), integral_mul_const, priorPower_integral,b] at H
  linarith only [H]

theorem silent_prior (hQ : Q ∈ admissible ρ) (i : Index) :
    moment (silent ρ) i = priorPower Q (i.1+2+i.2) := by
  rw [silent_moment (silent_ae ρ)]
  exact prior_moment_eq (silent_admissible ρ) hQ _

theorem silent_difference (hQ : Q ∈ admissible ρ) (i : Index) :
    moment Q i - moment (silent ρ) i =
      momentExcess (Q : Measure Square) (i.1+2) i.2 := by
  rw [silent_prior hQ i]
  rfl

theorem ratio_bound (hQ : Q ∈ admissible ρ) (h1 : 0 < priorPower Q 1) (i : Index) :
    (priorPower Q (i.1+2) / priorPower Q 1)*moment Q i ≤ moment (silent ρ) i := by
  rw [silent_prior hQ i, div_mul_eq_mul_div, div_le_iff₀ h1]
  apply le_trans _ (prior_logconvex Q (i.1+1) i.2)
  exact mul_le_mul_of_nonneg_left (mixedMoment_le_prior _ hQ.2 _ _)
    (mixedMoment_mem_unit _ _ _).1

theorem silent_summable (hQ : Q ∈ admissible ρ)
    (ht : ∀ᵐ p ∂(Q : Measure Square), (p.1:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1:ℝ))⁻¹) (Q : Measure Square)) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ i, moment (silent ρ) i ≤ b i.1 := by
  refine ⟨fun n => priorPower Q (n+2), (summable_nat_add_iff 2).mpr
    (summable_prior_moment ht hi), ?_⟩
  intro i
  dsimp only
  rw [silent_prior hQ i, ← priorPower_integral, ← priorPower_integral]
  apply integral_mono (priorPower_int _ _) (priorPower_int _ _)
  intro p
  exact pow_le_pow_of_le_one p.1.property.1 p.1.property.2 (Nat.le_add_right ..)

end Stationarity

