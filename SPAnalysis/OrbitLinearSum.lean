module
public import SPAnalysis.OrbitMatricesSound
import all SPAnalysis.OrbitMatricesSound
@[expose] public section


noncomputable section
open Finset
namespace SPA.Global.Reference

/-- Sum the first-order perturbations before taking absolute values, so that
the same perturbation of a survey moment is shared by all frequency nodes. -/
theorem linear_sum_budget {m n : ℕ} (W z c L P E : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (δ : ℕ → ℝ) (q u : ℝ) (hq : 0≤q)
    (row : ∀ i< m, |z i-(c i+L i*q*(∑ j ∈ range n,A j i*δ j)+u*P i)|≤E i) :
    |(∑ i ∈ range m,W i*z i)-(∑ i ∈ range m,W i*c i)|≤
      (∑ i ∈ range m,|W i| *E i)+q*(∑ j ∈ range n,|(∑ i ∈ range m,W i*A j i*L i)| *|δ j|)+
      |u| *|(∑ i ∈ range m,W i*P i)| := by
  let err (i : ℕ) := z i-(c i+L i*q*(∑ j ∈ range n,A j i*δ j)+u*P i)
  let J (j : ℕ) := ∑ i ∈ range m,W i*A j i*L i
  have parts (i : ℕ) : W i*(z i-c i)=W i*err i+q*(∑ j ∈ range n,W i*A j i*L i*δ j)+u*(W i*P i) := by
    have s : (∑ j ∈ range n,W i*A j i*L i*δ j)=W i*L i*(∑ j ∈ range n,A j i*δ j) := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    rw [s]; dsimp only [err]; ring
  have idj : (∑ i ∈ range m,∑ j ∈ range n,W i*A j i*L i*δ j)=∑ j ∈ range n,J j*δ j := by
    rw [sum_comm]; simp only [J,sum_mul]
  have eqn : (∑ i ∈ range m,W i*z i)-(∑ i ∈ range m,W i*c i)=
      (∑ i ∈ range m,W i*err i)+q*(∑ j ∈ range n,J j*δ j)+u*(∑ i ∈ range m,W i*P i) := by
    rw [←sum_sub_distrib]; simp_rw [←mul_sub,parts]; simp only [sum_add_distrib,←mul_sum,idj]
  rw [eqn]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (le_of_eq (abs_mul _ _))
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro i hi
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (row i (mem_range.mp hi)) (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg hq]
    apply mul_le_mul_of_nonneg_left _ hq
    exact (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul,J])

end SPA.Global.Reference
