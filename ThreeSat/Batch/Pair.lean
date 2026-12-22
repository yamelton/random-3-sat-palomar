module
public import ThreeSat.Batch.Mult
import all ThreeSat.Batch.Mult
@[expose] public section


/-! An error bound on each ordered pair of grouped vectors. -/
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


def bil (f g : ℕ → ℝ) := ∑ i ∈ range G, f i * g i
def pair (f g : ℕ → ℝ) := bil f (applyW g)
def amount (v w : Linear.Big) :=
  Linear.exactDot radix (parts v) (parts (mult packed w))
def scaled (x : ℤ) := (x:ℝ)/((S:ℝ)*S)

theorem bil_bound {f g : ℕ → ℝ} {a : ℝ} (h : ∀ i < G, |g i| ≤ a) :
    |bil f g| ≤ sumAbs f * a := by
  rw [bil,sumAbs,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (abs_nonneg _))

theorem amount_eq (v w : Linear.Big) :
    scaled (amount v w) = bil (vec v) (vec (mult packed w)) := by
  simp only [scaled,amount,parts,Linear.exactDot_eq,bil,vec,value,Int.cast_sum,
    Int.cast_mul,div_mul_div_comm,sum_div]

theorem pair_error {v w : Linear.Big} {f g : ℕ → ℝ} (h : Tracks v f)
    (k : Tracks w g) (hw : Safe) :
    |pair f g - scaled (amount v w)| ≤ 3/10^9 := by
  have he := bil_bound (f:=fun i => f i-vec v i) (g:=applyW g)
    (fun i hi => bounded hw g hi)
  have ht := bil_bound (f:=vec v) (g:=fun i => applyW g i - vec (mult packed w) i)
    (fun i hi => k.mult hw hi)
  have hn : 0 ≤ sumAbs g := sum_nonneg fun _ _ => abs_nonneg _
  have hs : tolRow * (2*(3:ℝ)) + 2*(5/10^10) ≤ 3/10^9 := by norm_num [tolRow]
  rw [pair,amount_eq]
  simp only [bil,sub_mul,sum_sub_distrib] at he
  simp only [bil,mul_sub,sum_sub_distrib] at ht
  refine (abs_sub_le _ (bil (vec v) (applyW g)) _).trans ((add_le_add he ht).trans ?_)
  apply le_trans _ hs
  exact add_le_add (mul_le_mul h.close (mul_le_mul_of_nonneg_left k.total (by norm_num))
    (mul_nonneg (by norm_num) hn) (by norm_num [tolRow]))
    (mul_le_mul_of_nonneg_right h.size (by norm_num))

theorem W_nn (i j : ℕ) : 0 ≤ W i j := div_nonneg
  (by unfold Discount.price Discount.reduce; exact_mod_cast le_max_left _ _) Discount.unit_pos.le

theorem safe {P : Process} {E : Experiment} (h : E.Calibrated) (he : Phase.Input E.warning.prior P.rate)
    (hp : E.prior = P.data.ν) (hs : Curvature.shortfall E.warning ≤ 4/10000)
    (hr : 2*(P.rate:ℝ) ≤ 13) : Safe := by
  intro i hi j hj
  rw [abs_of_nonneg (W_nn i j)]
  apply (Discount.price_ok h he hp hs hr hi hj (coord_mode _) (coord_mode _)).trans
  unfold Bands.price
  refine (Bands.minor_anti _ (le_refl 0) (Split.weight_mem (h.power 1) ((diag_cal E).power 1)
    _ _).1).trans ?_
  norm_num [Bands.minor,Split.Design.cap,Curvature.design]

end ThreeSat.Batch
