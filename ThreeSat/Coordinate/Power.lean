module
public import ThreeSat.Polarized.Comparison
import all ThreeSat.Polarized.Comparison
@[expose] public section


/-! A rational majorant for the square-root gain, in terms of
the two-thirds power used by the information coordinate. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Coordinate

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized


def ζ : ℝ := 2/3
def benefit (v : ℝ) := 3*(v^ζ-v)

theorem scalar_left {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/4) :
    0 ≤ 1-200*z^3+600*z^4-401*z^6 := by
  have he : 0 ≤ (1-4*z)^2 * (1+8*z+48*z^2) := by positivity
  linarith only [he,pow_le_pow_left₀ hz hu 6]

theorem scalar_right {z : ℝ} (hz : 1/4 ≤ z) (hu : z ≤ 1) :
    0 ≤ 1-200*z^3+600*z^4-401*z^6 := by
  let t := z-(1/4)
  have ht : 0 ≤ t := sub_nonneg.mpr hz
  have he : 0 ≤ 401*t^5 + 3609/4*t^4 + 3621/8*t^3 + 2073/32*t^2 - 747/256*t + 165/1024 := by
    linarith only [sq_nonneg (8*t-3/16),pow_nonneg ht 5,pow_nonneg ht 4,pow_nonneg ht 3,
      sq_nonneg t,ht]
  convert mul_nonneg (sub_nonneg.mpr hu) he using 1
  unfold t; ring

theorem scalar {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    √v-v ≤ benefit v+(1-v)/200 := by
  let z := v^((1:ℝ)/6)
  have h₃ : z^3 = √v := by
    rw [sqrt_eq_rpow,show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]
    norm_num
  have h₄ : z^4 = v^ζ := by
    rw [ζ,show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]; norm_num
  have h₆ : z^6 = v := by
    rw [show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]; norm_num
  have he : 0 ≤ 1-200*z^3+600*z^4-401*z^6 := by
    rcases le_total z (1/4) with h|h
    · exact scalar_left (rpow_nonneg hv.1 _) h
    exact scalar_right h (rpow_le_one hv.1 hv.2 (by norm_num))
  rw [h₃,h₄,h₆] at he
  unfold benefit
  linarith only [he]

theorem benefit_mem {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    benefit v ∈ Icc (0:ℝ) 3 := by
  have he := Real.rpow_le_rpow_of_exponent_ge' hv.1 hv.2
    (by norm_num [ζ] : 0 ≤ ζ) (by norm_num [ζ] : ζ ≤ 1)
  have hu := Real.rpow_le_one hv.1 hv.2 (by norm_num [ζ] : 0 ≤ ζ)
  rw [Real.rpow_one] at he
  unfold benefit
  constructor <;> linarith only [hv.1,he,hu]

end ThreeSat.Coordinate

