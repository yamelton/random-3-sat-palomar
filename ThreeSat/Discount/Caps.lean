module
public import ThreeSat.Phase.Anchor
import all ThreeSat.Phase.Anchor
public import SatPrice
import all SatPrice
@[expose] public section


/-! Upper estimates for the exponential on the chosen finite grid. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Discount

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind


def tab := caps (marks Reference.atoms)
def real (v : ℤ) := (v:ℝ) / (Discount.unit:ℝ)
theorem unit_pos : 0 < (Discount.unit:ℝ) := by norm_num [Discount.unit]

theorem ceil {a : Box} {x : ℝ} (h : Holds a x) (hx : |x| ≤ 2^13) :
    exp x ≤ real (ceilExp a) := by
  rw [real,le_div_iff₀ unit_pos]
  have hw := (floor_bounds (Discount.unit*a.evalExp.hi) Enclosure.pos).2
  rw [Int.cast_mul] at hw
  rw [ceilExp,Int.cast_add,Int.cast_one]
  apply le_of_mul_le_mul_right _ dpos
  linarith only [mul_le_mul_of_nonneg_left (h.exp hx).high unit_pos.le,hw]

theorem high_exp {v : Box} {x : ℝ} (h : Holds v x) (hx : x ≤ 0) :
    exp x ≤ real (above v) := by
  have hh : x*D ≤ max (-26*(D:ℝ)) (min 0 (v.hi:ℝ)) :=
    le_max_of_le_right (le_min (mul_nonpos_of_nonpos_of_nonneg hx dpos.le) h.high)
  let a := max (-26*D) (min 0 v.hi)
  have he : x ≤ (a:ℝ)/D := (le_div_iff₀ dpos).mpr (by
    simp only [a,Int.cast_max,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_min,Int.cast_zero]; exact hh)
  have hu : |(a:ℝ)/D| ≤ 2^13 := by
    have hl : -26*D ≤ a := le_max_left _ _
    have ht : a ≤ 0 := max_le (by have := Enclosure.pos; omega) (min_le_left _ _)
    rw [abs_div,abs_of_pos dpos,div_le_iff₀ dpos,abs_le]
    have hb : -26*(D:ℝ) ≤ a := by exact_mod_cast hl
    have hc : (a:ℝ) ≤ 0 := by exact_mod_cast ht
    constructor <;> linarith only [hb,hc,dpos]
  rw [above,real,le_div_iff₀ unit_pos,Int.cast_min]
  exact le_min (mul_le_of_le_one_left unit_pos.le (Real.exp_le_one_iff.mpr hx))
    ((le_div_iff₀ unit_pos).mp ((Real.exp_le_exp.mpr he).trans (ceil (tight a) hu)))

variable {E : Experiment} {r : ℝ≥0} (h : Phase.Input E.prior r)
include h

theorem upper {j k : ℕ} (hj : j < 8) (hk : k ≤ 160)
    (hx : Phase.value E.prior r (Phase.arg 20 j k) ≤ 0) :
    exp (Phase.value E.prior r (Phase.arg 20 j k)) ≤ real (read tab j k) := by
  have he := Phase.levels_ok h (show 0<20 by decide) hj (show k<161 by omega) (by omega)
  simp only [tab,read,caps,Phase.get _ (show j < 41 by omega),if_pos hj,
    Phase.get _ (show k < 161 by omega)]
  exact high_exp he hx

theorem ceiling {j : ℕ} (hj : j ≤ 40) :
    exp (Analytic.ceiling E r (j/2)) ≤ real (read tab j 0) := by
  have hx : Phase.value E.prior r (Phase.arg 20 j 0) ≤ 0 := by
    rw [Phase.zero_val]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
      (prior_le _ (by positivity)))
  rw [← Phase.zero_val E r 20 j]
  by_cases hu : j < 8
  · exact upper h hu (by decide) hx
  have he := Phase.levels_ok h (show 0<20 by decide) (show j<41 by omega)
    (show 0<1 by decide) (by decide)
  simp only [tab,read,caps,Phase.get _ (show j < 41 by omega),if_neg hu,
    Phase.get _ (show 0 < 1 by decide)]
  exact high_exp he hx

end ThreeSat.Discount

