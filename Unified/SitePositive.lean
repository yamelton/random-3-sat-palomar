module
public import Unified.QuotientPositive
import all Unified.QuotientPositive
@[expose] public section


/-! A site has positive mean cost exactly when both signs have
a positive chance to request. It suffices to specify one scalar
survival expectation for one row at each count. -/
noncomputable section
namespace Unified.Quotient
open Set MeasureTheory Filter Stationarity Signs Stationarity.PoissonMix
open scoped unitInterval

/-- For a row padded to rate λ the expected surviving product at
count n is (1 - ω₁/λ)^n. The two rows have independent signs. -/
structure SignLaw (b : Background) (w : Intensity) where
  row : ProbabilityMeasure I
  independent : b.μ = (row : Measure I).prod (row : Measure I)
  rate : ℝ
  pos : 0 < rate
  survival : (∫ x, 1 - (x:ℝ) ∂(row : Measure I)) =
    ∑' n, pmf rate n * (1 - moments w.val 0 / rate)^n

theorem SignLaw.positive {w : Intensity} {b : Background} (R : SignLaw b w) :
    0 < b.mean ↔ w.val ≠ 0 := by
  have hi : Integrable (fun x : I => (x:ℝ)) (R.row : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := R.survival
  rw [integral_sub (integrable_const _) hi, integral_const,show (R.row : Measure I).real univ = 1 by simp,one_smul,
    (pmf_moment ..).tsum_eq, show R.rate * (1-moments w.val 0/R.rate - 1) =
      -moments w.val 0 by have := R.pos; field_simp; ring] at h
  apply b.positive
  rw [R.independent, integral_prod_mul (fun x : I => (x:ℝ))
    (fun x : I => (x:ℝ)),sq]
  congr 1 <;> linarith

end Unified.Quotient
