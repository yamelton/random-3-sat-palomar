module
public import ThreeSat.Euclid.Matrix
import all ThreeSat.Euclid.Matrix
@[expose] public section


/-! Euclidean bounds for integrals of real arrays. -/
open Set Filter Finset Real MeasureTheory
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Euclid

open ThreeSat.Linear

variable {n m : ℕ} {x : Mat} {a b : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {f : Ω → Mat} {g : Ω → ℝ}

theorem averaged (hf : ∀ i < n, ∀ j < m, Mean μ (fun t => f t i j) (x i j))
    (hg : Mean μ g a) (hc : ∀ t, Cap n m (f t) (g t)) : Cap n m x a := by
  have ha := hg.nonneg (fun t => (hc t).pos)
  have he : Mean μ (fun t => dot n m x (f t)) (energy n m x) := by
    simp only [dot,energy,total,sq]
    exact Mean.finite_sum _ fun i hi => Mean.finite_sum _ fun j hj =>
      (hf i (mem_range.mp hi) j (mem_range.mp hj)).scale _
  have hh := he.mono (hg.scale (radius n m x))
    (fun t => (abs_le.mp ((rad n m x).pair (hc t))).2)
  by_cases hp : radius n m x ≤ a
  · exact (rad n m x).mono hp
  have hu := mul_lt_mul_of_pos_left (not_le.mp hp) (ha.trans_lt (not_le.mp hp))
  linarith only [hu,hh,rsq n m x]

theorem tensor {u v : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∑ i ∈ range n, ‖u i‖^2 ≤ a^2) (hv : ∑ j ∈ range m, ‖v j‖^2 ≤ b^2) :
    Cap n m (fun i j => (u i*v j).re) (a*b) := by
  refine ⟨mul_nonneg ha hb,?_⟩
  have he := mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [← mul_pow,← sep] at he
  refine le_trans (mono ?_) he
  intro i hi j hj
  rw [← mul_pow,← norm_mul,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

theorem Cap.hadamard {y : Mat} (h : Cap n m x a) (hb : 0 ≤ b)
    (hy : ∀ i < n, ∀ j < m, |y i j| ≤ b) :
    Cap n m (fun i j => y i j*x i j) (b*a) := by
  refine (h.scale hb).dominate (fun i hi j hj => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hy i hi j hj) (abs_nonneg _)

theorem weighted (n m : ℕ) (u v : Mat) (w : Mat) (hw : ∀ i < n, ∀ j < m, 0 ≤ w i j) :
    (total n m fun i j => w i j * u i j * v i j)^2 ≤
      (total n m fun i j => w i j * u i j^2) * (total n m fun i j => w i j * v i j^2) := by
  have hh (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < m) := Real.sq_sqrt (hw i hi j hj)
  convert Cauchy n m (fun i j => √(w i j)*u i j) (fun i j => √(w i j)*v i j) using 1
  · congr 1
    refine Euclid.congr (fun i hi j hj => ?_)
    linear_combination -(u i j*v i j)*(hh i hi j hj)
  · congr 1 <;> refine Euclid.congr (fun i hi j hj => ?_) <;> rw [mul_pow,hh i hi j hj]

end ThreeSat.Euclid

