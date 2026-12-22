module
public import SatPrior
import all SatPrior
public import ThreeSat.Tint.Height
import all ThreeSat.Tint.Height
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Prior

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind ThreeSat.Tint


theorem low_ok {x : ℤ} {y : ℝ} (hy : 0 ≤ y) (h : (x:ℝ) ≤ y^2) :
    (lowRoot x:ℝ) ≤ y := by
  unfold lowRoot
  dsimp only
  split
  next he =>
    have hv := (Int.cast_le (R:=ℝ)).mpr he
    rw [Int.cast_mul,← sq] at hv
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hy (hv.trans h)
  simpa

theorem high_ok {x : ℤ} {y : ℝ} (h : y^2 ≤ (x:ℝ)) :
    y ≤ (highRoot x:ℝ) := by
  unfold highRoot
  dsimp only
  split
  next he =>
    have hv := (Int.cast_le (R:=ℝ)).mpr he.2
    rw [Int.cast_mul,← sq] at hv
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by exact_mod_cast he.1) (h.trans hv)
  rw [Int.cast_add,Int.cast_one]
  linarith only [h,sq_nonneg (y-1/2)]

theorem root_ok {v : Box} {x : ℝ} (hx : 0 ≤ x) (h : Holds v (x^2)) :
    Holds (root v) x := by
  apply tie
  · apply low_ok (mul_nonneg hx dpos.le)
    rw [mul_pow,Int.cast_mul,sq (D:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.low dpos.le
  apply high_ok
  rw [mul_pow,Int.cast_mul,sq (D:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.high dpos.le

theorem sqrt_ok {v : Box} {x : ℝ} (hx : 0 ≤ x) (h : Holds v x) :
    Holds (root v) (√x) :=
  root_ok (Real.sqrt_nonneg _) ((Real.sq_sqrt hx).symm ▸ h)

theorem clamp_ok {x y : ℝ} {a : Box} {k : ℕ} (hk : 0 < k) (h : Holds a x)
    (hy : 0 ≤ y) (hu : y ≤ 2/k) (he : |y^2-x^2| ≤ 3/10^11) :
    Holds (clamp k a) (y^2) := by
  have hw : Holds ((a*a).grow (3*D/10^11+1)) (y^2) := by
    refine (h.mul h).grow ?_
    rw [← sq]
    refine le_trans (mul_le_mul_of_nonneg_right he dpos.le) ?_
    have ht := (floor_bounds (3*D) (show (0:ℤ)<10^11 by norm_num)).2
    push_cast at ht ⊢
    linarith only [ht]
  have hv := (rat 2 (show 0<(k:ℤ) by positivity)).pow 2
  push_cast at hv
  refine tie ?_ ?_
  · rw [Int.cast_max,Int.cast_zero]; exact max_le (mul_nonneg (sq_nonneg _) dpos.le) hw.low
  rw [Int.cast_min]
  exact le_min hw.high ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hu 2) dpos.le).trans hv.high)

end ThreeSat.Prior

