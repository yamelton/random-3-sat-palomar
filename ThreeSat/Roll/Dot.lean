module
public import SatRoll
import all SatRoll
public import ThreeSat.Tint.Round
import all ThreeSat.Tint.Round
public import ThreeSat.Radar.Displacement
import all ThreeSat.Radar.Displacement
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Roll

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint

open ThreeSat.Euclid (Cap)


def product (n : ℕ) (a b : Big) := ∑ i ∈ range n, part a i * part b i

def view (n : ℕ) (a b : Big) : Pair n := (split n radix a,split n radix b)

def close (n : ℕ) (v : Big) (x : ℕ → ℝ) :=
  ∀ i < n, |part v i - x i| ≤ 1/(S:ℝ)

variable {n : ℕ}

theorem exactDot_lift (n : ℕ) (a b : Big) :
    lift (exactDot radix (split n radix a) (split n radix b)) (S*S) = product n a b := by
  simp only [exactDot_eq,lift,product,Radar.part,Int.cast_mul,Int.cast_sum,
    Finset.sum_div,div_mul_div_comm]

theorem inner_error (n : ℕ) (a b : Big) :
    |lift (inner (split n radix a) (split n radix b)) S - product n a b| ≤ 1/(S:ℝ) := by
  rw [← exactDot_lift]; exact lift_round _ S_pos S_pos

theorem outer_error (n : ℕ) (a b c d : Big) :
    |lift (outer (view n a b) (view n c d)) S - (product n a c - product n b d)| ≤
      1/(S:ℝ) := by
  rw [← exactDot_lift, ← exactDot_lift, lift,lift,lift,← sub_div,← Int.cast_sub]
  exact lift_round _ S_pos S_pos

theorem dot_bound {x : ℕ → ℝ} {a : Big} (h : close n a x) (c : Big) :
    |product n a c - (∑ i ∈ range n, x i * part c i)| ≤
    (∑ i ∈ range n, |part c i|) / (S:ℝ) := by
  rw [product,← sum_sub_distrib,sum_div]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [← sub_mul,abs_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using h i (mem_range.mp hi))
    (abs_nonneg _)

theorem contract {x y : ℕ → ℝ} {a b : Big} (hx : close n a x) (hy : close n b y)
    (c d : Big) :
    |lift (outer (view n a b) (view n c d)) S -
      (∑ j ∈ range n, (x j * part c j - y j * part d j))| ≤
      (1+(∑ j ∈ range n, |part c j|)+(∑ j ∈ range n, |part d j|))/(S:ℝ) := by
  rw [sum_sub_distrib,add_div,add_div,abs_le]
  have h₁ := abs_le.mp (outer_error n a b c d)
  have h₂ := abs_le.mp (dot_bound hx c)
  have h₃ := abs_le.mp (dot_bound hy d)
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem swap (n : ℕ) (a b c d : Big) :
    outer (view n a b) (view n c d) = outer (view n c d) (view n a b) := by
  simp only [outer,view,exactDot_eq]
  simp_rw [mul_comm (val a _),mul_comm (val b _)]

end ThreeSat.Roll
