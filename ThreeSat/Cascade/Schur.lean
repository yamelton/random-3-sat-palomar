module
public import ThreeSat.Cascade.Gram
import all ThreeSat.Cascade.Gram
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


def err : ℝ := 1/10^8
def boost : ℝ := 10001/10000
def guard : ℝ := 1/10^5

def product (m : ℕ) (T : Mat) (i j : ℕ) :=
  ∑ k ∈ range m, T i k*T j k

def reducedForm (m : ℕ) (b : Band) (V T : Mat) (i j : ℕ) :=
  V i j + boost/(1-b.factor)*product m T i j + eye guard i j

theorem product_quad (n m : ℕ) (T : Mat) (x : Linear.Vec) :
    quad n (product m T) x = len m (applyT n T x) := by
  unfold product
  rw [quad_sum n _ (fun k i j => T i k*T j k)]
  exact sum_congr rfl fun k _ => quad_rank n (fun i => T i k) x

theorem reduced_quad (m : ℕ) (b : Band) (V T : Mat) (x : Linear.Vec) :
    quad small (reducedForm m b V T) x =
      quad small V x + boost/(1-b.factor)*len m (applyT small T x) +
        guard*len small x := by
  unfold reducedForm
  rw [quad_add,quad_add,quad_mul,product_quad,quad_eye]

theorem near_quad {n : ℕ} {V W : Mat} {r : ℝ}
    (h : ∀ i < n, ∀ j < n, |V i j-W i j| ≤ r) (x : Linear.Vec) :
    quad n V x - quad n W x ≤ n*r*len n x := by
  have he := quad_big n r (fun i j => V i j-W i j) h x
  rw [quad_sub] at he
  exact (le_abs_self _).trans he

theorem raise (a b : ℝ) : a^2 ≤ boost*b^2+10001*(a-b)^2 := by
  unfold boost
  linarith only [sq_nonneg (100*a-10001/100*b)]

theorem near_length {n m : ℕ} {T J : Mat} {e : ℝ}
    (h : ∀ i < n, ∀ j < m, |T i j-J i j| ≤ e) (x : Linear.Vec) :
    len m (applyT n T x) ≤ boost*len m (applyT n J x) +
      m*(10001*(n*e^2*len n x)) := by
  have he (j : ℕ) (hj : j ∈ range m) :
      (applyT n T x j - applyT n J x j)^2 ≤ n*e^2*len n x := by
    simp only [applyT,← sum_sub_distrib,← sub_mul]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun _ _ => sq_nonneg _))
    apply (sum_le_sum (g:=fun _ => e^2) ?_).trans_eq (by simp)
    intro i hi
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h _ (mem_range.mp hi) _ (mem_range.mp hj)) _
  have hh (j : ℕ) (hj : j ∈ range m) := (raise (applyT n T x j) (applyT n J x j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he j hj) (by norm_num)))
  have hu := sum_le_sum hh
  rw [sum_add_distrib, ← mul_sum, sum_const,card_range,nsmul_eq_mul] at hu
  exact hu

end ThreeSat.Cascade
