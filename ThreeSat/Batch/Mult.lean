module
public import ThreeSat.Batch.Slice
import all ThreeSat.Batch.Slice
@[expose] public section


/-! Error of applying the multiplier table to a grouped column. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure

open ThreeSat.Spectrum (Densities)


def W (i j : ℕ) := Discount.real (Discount.price Discount.tab moves i j)
def Safe := ∀ i < G, ∀ j < G, |W i j| ≤ 2
def applyW (f : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range G, W i j * f j

theorem bounded (hw : Safe) (f : ℕ → ℝ) {i : ℕ} (hi : i < G) :
    |applyW f i| ≤ 2*sumAbs f := by
  rw [applyW,sumAbs,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw i hi j (mem_range.mp hj)) (abs_nonneg _))

def packed := weights Discount.tab

theorem weighted (v : Linear.Big) {i : ℕ} (hi : i < G) :
    applyW (vec v) i =
      (↑(Linear.dot (Phase.lookup packed i) (Linear.pack G v)):ℝ) /
        ((Discount.unit:ℝ)*S) := by
  rw [applyW,Linear.dot_eq,packed,weights,Phase.get _ hi,Int.cast_sum,sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [Linear.row_val _ (mem_range.mp hj),W,Discount.real,vec,value,Int.cast_mul,div_mul_div_comm]
  rfl

theorem round_dot (v : Linear.Big) {i : ℕ} (hi : i < G) :
    |applyW (vec v) i-vec (mult packed v) i| ≤ 1/(S:ℝ) := by
  rw [weighted v hi,vec,mult,Linear.val_tab _ hi,value,← div_div,← sub_div,abs_div,abs_of_pos s_pos]
  generalize Linear.dot _ _ = a
  apply div_le_div_of_nonneg_right _ s_pos.le
  have hh := floor_bounds a (show 0<Discount.unit by decide)
  have he := (le_div_iff₀ Discount.unit_pos).mpr hh.1
  have ht := (div_le_iff₀ Discount.unit_pos).mpr hh.2
  rw [abs_le]
  constructor <;> linarith only [he,ht]

theorem Tracks.mult {v : Linear.Big} {f : ℕ → ℝ} (h : Tracks v f)
    (hw : Safe) {i : ℕ} (hi : i < G) :
    |applyW f i-vec (Batch.mult packed v) i| ≤ 5/10^10 := by
  have he := (bounded hw (fun j => f j-vec v j) hi).trans
    (mul_le_mul_of_nonneg_left h.close (by norm_num))
  simp only [applyW,mul_sub,sum_sub_distrib] at he
  refine (abs_sub_le _ (applyW (vec v) i) _).trans ((add_le_add he
    (round_dot v hi)).trans ?_)
  norm_num [tolRow,S]

end ThreeSat.Batch

