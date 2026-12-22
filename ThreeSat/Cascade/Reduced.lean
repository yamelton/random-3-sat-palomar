module
public import ThreeSat.Cascade.Pull
import all ThreeSat.Cascade.Pull
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


def approximation (A : Chart) (t : Forms) (r n : ℕ) :=
  reduced (Roll.transpose A r n) (entries A t r n)

variable {n x y r : ℕ} {A : Chart}

theorem first_x (hx : x < n*first) : x/first < n :=
  (Nat.div_lt_iff_lt_mul first_pos).mpr hx
theorem first_y (x : ℕ) : x%first < first := Nat.mod_lt _ first_pos

theorem approximation_eq (A : Chart) (t : Forms) (r : ℕ)
    (hx : x < n*first) (hy : y < n*first) :
    lift (approximation A t r n x y) (S^2) =
      ∑ k ∈ range r, innerEst (beam A k) (get t k) x y := by
  simp only [approximation,reduced,Roll.transpose,arr_lookup _ (first_x hx),
    entries,arr_lookup _ (first_y x),arr_lookup _ hy,exactDot_eq,lift,Int.cast_add,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,add_div,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [innerEst,Roll.col_val A _ _ (mem_range.mp hk),val_tab _ (mem_range.mp hk),
    Radar.part,Radar.coord,if_true,Bool.false_eq_true,if_false,lift]
  ring

theorem col_sum (h : ready n A = true) (hr : r ≤ A.size) {i : ℕ} (hi : i < n) (b : Bool) :
    ∑ k ∈ range r, |part (coord (beam A k) b) i| ≤ 12000*16 := by
  refine le_trans (le_of_eq ?_) (Roll.col_limit h hr hi b)
  exact sum_congr rfl fun k hk => by rw [Roll.col_part A _ _ (mem_range.mp hk)]

def tolerance : ℝ := (12000*16+12000*16)/(S:ℝ)

theorem approximation_error (t : Forms) (h : ready n A = true) (hr : r ≤ A.size)
    (hx : x < n*first) (hy : y < n*first) :
    |reducedEntry A t r x y-lift (approximation A t r n x y) (S^2)| ≤ tolerance := by
  rw [approximation_eq A t r hx hy,reducedEntry,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    fun k _ => entry_error (beam A k) (get t k) x y).trans ?_)
  rw [← sum_div,sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add (col_sum h hr (first_x hx) false)
    (col_sum h hr (first_x hx) true)) S_pos.le

end ThreeSat.Cascade

