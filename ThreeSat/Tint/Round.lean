module
public import ThreeSat.Tint.Table
import all ThreeSat.Tint.Table
public import SatPole
import all SatPole
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Tint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind


def lift (a b : ℤ) := (a:ℝ) / b

theorem Rpos : 0 < (R:ℝ) := by norm_num [R]
theorem lift_le {a b d : ℤ} (h : 0 < (d:ℝ)) (he : a ≤ b) : lift a d ≤ lift b d :=
  div_le_div_of_nonneg_right (by exact_mod_cast he) h.le

theorem lift_min {d : ℤ} (h : 0 < (d:ℝ)) (a b : ℤ) :
    lift (min a b) d = min (lift a d) (lift b d) := by
  rcases le_total a b with he|he
  · rw [min_eq_left he,min_eq_left (lift_le h he)]
  rw [min_eq_right he,min_eq_right (lift_le h he)]

theorem lift_max {d : ℤ} (h : 0 < (d:ℝ)) (a b : ℤ) :
    lift (max a b) d = max (lift a d) (lift b d) := by
  rcases le_total a b with he|he
  · rw [max_eq_right he,max_eq_right (lift_le h he)]
  rw [max_eq_left he,max_eq_left (lift_le h he)]

theorem lift_add (a b d : ℤ) : lift (a+b) d = lift a d+lift b d := by
  rw [lift,Int.cast_add,add_div]; rfl

theorem lift_floor (a : ℤ) {b d : ℤ} (hb : 0 < (b:ℝ)) (hd : 0 < (d:ℝ)) :
    lift (a/b) d ≤ lift a (b*d) ∧ lift a (b*d) ≤ lift (a/b+1) d := by
  have he := floor_bounds a (show 0<b by exact_mod_cast hb)
  simp only [lift,Int.cast_mul,Int.cast_add,Int.cast_one,← div_div,
    div_le_div_iff_of_pos_right hd,le_div_iff₀ hb,div_le_iff₀ hb]
  exact he

theorem lift_round (a : ℤ) {b d : ℤ} (hb : 0 < (b:ℝ)) (hd : 0 < (d:ℝ)) :
    |lift (a/b) d - lift a (b*d)| ≤ 1/(d:ℝ) := by
  have he := lift_floor a hb hd
  rw [lift_add,show lift 1 d=1/(d:ℝ) by simp [lift]] at he
  rw [abs_of_nonpos (sub_nonpos.mpr he.1)]; linarith only [he.2]

theorem low {v : Box} {x : ℝ} (h : Holds v x) {d : ℤ} (hd : 0 < (d:ℝ)) :
    lift (v.lo*d/D) d ≤ x := by
  refine (lift_floor _ dpos hd).1.trans ?_
  rw [lift,Int.cast_mul,Int.cast_mul,mul_div_mul_right _ _ hd.ne',div_le_iff₀ dpos]
  exact h.low

theorem high {v : Box} {x : ℝ} (h : Holds v x) {d : ℤ} (hd : 0 < (d:ℝ)) :
    x ≤ lift (v.hi*d/D+1) d := by
  refine le_trans ?_ (lift_floor _ dpos hd).2
  rw [lift,Int.cast_mul,Int.cast_mul,mul_div_mul_right _ _ hd.ne',le_div_iff₀ dpos]
  exact h.high

end ThreeSat.Tint

