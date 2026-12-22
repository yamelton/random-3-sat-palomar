module
public import ThreeSat.Profile.Cost
import all ThreeSat.Profile.Cost
public import ThreeSat.Polarized.Comparison
import all ThreeSat.Polarized.Comparison
@[expose] public section


/-! Seven finite tests suffice since the Schur image is decreasing
and the comparison vector is bounded below. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Profile

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Polarized


def top (j : ℕ) := (budget j:ℝ)/100+1/10^6

theorem scalar (j : ℕ) (hj : j ≤ 6) :
    β*(hi (j+1):ℝ)*top j ≤ if j = 6 then 3 else hvec j := by
  interval_cases j <;> norm_num [β,hi,panel,top,budget,hvec]

variable {P : Process} (hc : Reference.Accurate P.data.μ coarse (22/10^11))
include hc

theorem initial [P.data.Bounds] {j : ℕ} (hj : j ≤ 6) :
    β*moment P.data.ν (j+1)*(∫ p, Polarized.test j p ∂P.data.law) ≤ if j = 6 then 3 else hvec j := by
  have he := (sample_estimate hc j).trans (add_le_add_right (price_estimate hj) _)
  have ht := (test_mean P j).nonneg (fun p => (test_mem j p).1)
  have hh := (P.data.caps (j+1) (by omega) (by omega)).2
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hh β_pos.le) he ht
    (mul_nonneg β_pos.le ((moment_nonneg _ _).trans hh))) (scalar j hj)

theorem check [P.data.Bounds] : SchurCheck P := by
  intro j
  rcases lt_or_ge j 6 with h|h
  · simpa only [if_neg h.ne] using initial hc h.le
  have hh := (initial hc (le_refl 6))
  rw [if_pos rfl] at hh
  refine le_trans ?_ (hh.trans (hmin _))
  have he := (test_mean P j).mono (test_mean P 6) (fun p => test_anti p h)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (moment_anti P.data.ν (Nat.succ_le_succ h)) β_pos.le)
    he ((test_mean P j).nonneg (fun p => (test_mem j p).1))
    (mul_nonneg β_pos.le (moment_nonneg _ _))

end
end ThreeSat.Profile
