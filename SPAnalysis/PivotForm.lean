module
public import SPAnalysis.OperatorBridge
import all SPAnalysis.OperatorBridge
@[expose] public section


noncomputable section
open scoped BigOperators

namespace SPA.Global

/-- Quadratic form of one real matrix enclosed by the finite Gram test. -/
def blockForm {n : ℕ} (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, v i * ∑ j, A i j*v j

def nextBlock {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ) (i j : Fin n) :=
  A i.succ j.succ-A i.succ 0*(A 0 0)⁻¹*A j.succ 0

private theorem schur_square {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j=A j i) (pivot : 0 < A 0 0) (v : Fin (n+1) → ℝ) :
    blockForm A v = blockForm (nextBlock A) (fun i => v i.succ) +
      A 0 0*(v 0+(∑ j : Fin n, A j.succ 0*v j.succ)/(A 0 0))^2 := by
  let b (i : Fin n) := A i.succ 0
  let u (i : Fin n) := v i.succ
  let S := ∑ i : Fin n, b i*u i
  let C := ∑ i : Fin n, u i*∑ j : Fin n, A i.succ j.succ*u j
  have hwhole : blockForm A v = A 0 0*(v 0)^2+2*(v 0)*S+C := by
    rw [blockForm,Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (f := fun j => A _ j*v j)]
    rw [Finset.sum_congr rfl (fun (i : Fin n) _ => congrArg (fun z => z*v i.succ) (sym 0 i.succ))]
    simp_rw [mul_add,Finset.sum_add_distrib]
    have cross : (∑ i : Fin n, v i.succ*(A i.succ 0*v 0))=S*(v 0) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; dsimp [b,u]; ring
    rw [cross]; change _=A 0 0*(v 0)^2+2*v 0*S+C
    dsimp [C,S,b,u]; ring
  have tail (i : Fin n) : (∑ j : Fin n, nextBlock A i j * u j)=
      (∑ j : Fin n, A i.succ j.succ*u j)-b i*(A 0 0)⁻¹*S := by
    simp only [nextBlock,sub_mul,Finset.sum_sub_distrib]
    congr 1; dsimp [S,b]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have htail : blockForm (nextBlock A) u=C-S^2/(A 0 0) := by
    simp only [blockForm,tail,mul_sub,Finset.sum_sub_distrib]
    congr 1
    have h : S^2/(A 0 0)=S*((A 0 0)⁻¹*S) := by ring
    rw [h]; conv_rhs => lhs; unfold S
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hwhole,show (fun i : Fin n => v i.succ)=u by rfl,htail]
  change A 0 0*v 0^2+2*v 0*S+C = C-S^2/A 0 0+A 0 0*(v 0+S/A 0 0)^2
  field_simp [pivot.ne']; ring

/-- The positive-pivot inference used repeatedly by symmetric elimination.
It applies to every symmetric real matrix enclosed by the interval input. -/
theorem positive_of_positive_schur {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j=A j i) (pivot : 0 < A 0 0)
    (h : ∀ u : Fin n → ℝ, u≠0 → 0 < blockForm (nextBlock A) u)
    (v : Fin (n+1) → ℝ) (hv : v≠0) : 0 < blockForm A v := by
  rw [schur_square A sym pivot]
  by_cases z : (fun i : Fin n => v i.succ) = 0
  · have vz (i : Fin n) : v i.succ=0 := congrFun z i
    have first : v 0≠0 := by
      intro eqn; exact hv (funext (Fin.cases eqn vz))
    simp only [z,vz,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_div,add_zero,blockForm,zero_mul,zero_add]
    exact mul_pos pivot (sq_pos_of_ne_zero first)
  · exact add_pos_of_pos_of_nonneg (h _ z) (mul_nonneg pivot.le (sq_nonneg _))

end SPA.Global
