module
public import ThreeSat.Slope.Price
import all ThreeSat.Slope.Price
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint


variable {g u : ℝ} {x : Fixed} {y : Roof} {p : ℤ}

theorem ceil_mul (a b : ℤ) :
    lift a Z * lift b Z ≤ lift (a*b*unit/(Z*Z)+1) unit := by
  refine le_trans ?_ (lift_floor _ (show (0:ℝ) < ↑(Z*Z) by norm_num [Z]) unitPos).2
  simp only [lift,Int.cast_mul]
  rw [mul_div_mul_right _ _ unitPos.ne',div_mul_div_comm]

theorem bound (a : Base u x) (b : Top g y) (h : GoodStep x y p) :
    slope g (u+lift p P) ≤ lift (price canonical x y p) unit := by
  obtain ⟨hi,hj⟩ := index_le a b h
  have he := price_bound b.above ((add_le_add a.above le_rfl).trans hj) b.dom.2
    (div_nonneg (Nat.cast_nonneg _) Lpos.le)
  unfold price
  dsimp only
  rw [lift_min unitPos]
  refine he.trans (min_le_min ?_ ?_)
  · simp [lift,unitPos.ne']
  exact (mul_le_mul b.up (curve_table hi) (ratio_nonneg _) ((exp_pos _).le.trans b.up)).trans
    (ceil_mul _ _)

theorem legal (a : Base u x) (b : Top g y) (h : GoodStep x y p) :
    lift (price canonical x y p) unit ∈ Icc (0:ℝ) 1 := by
  refine ⟨(slope_pos _ _).trans (bound a b h),?_⟩
  have he : price canonical x y p ≤ unit := min_le_left _ _
  exact (lift_le unitPos he).trans_eq (by simp [lift,unitPos.ne'])

end ThreeSat.Slope

