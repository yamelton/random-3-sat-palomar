module
public import SPAnalysis.MeshTail
import all SPAnalysis.MeshTail
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SurveyPropagation.Fourier

def finiteMesh (f : ℝ → ℝ) (D : ℝ) (J : ℕ) :=
  (f 0+2*∑ j ∈ Finset.range J, f (((j:ℝ)+1)/D))/D

theorem even_mesh_remainder (f : ℝ → ℝ) {D : ℝ} (d : 0<D) (J : ℕ)
    (even : ∀ t, f (-t)=f t) (s : Summable fun j : ℤ => f ((j:ℝ)/D)) :
    (∑' j : ℤ, f ((j:ℝ)/D))/D-finiteMesh f D J =
      ∑' j : ℕ, 2/D*f ((J:ℝ)/D+((j:ℝ)+1)/D) := by
  let F (j : ℤ) := f ((j:ℝ)/D)
  let U (j : ℕ) := f (((j:ℝ)+1)/D)
  have eqn (j : ℕ) : F (j+1)=U j := by simp [F,U]
  have neg (j : ℕ) : F (-(j+1))=U j := by
    simp only [F,U,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,neg_div,even]
  have ps : Summable fun j : ℕ => F (j+1) :=
    s.comp_injective (show Function.Injective (fun j : ℕ => (j:ℤ)+1) by
      intro a b e; exact_mod_cast (add_right_cancel (show (a:ℤ)+1=(b:ℤ)+1 from e)))
  have ns : Summable fun j : ℕ => F (-(j+1)) := by simpa only [neg,eqn] using ps
  have sU : Summable U := by simpa only [eqn] using ps
  have z := tsum_of_add_one_of_neg_add_one ps ns
  simp only [eqn,neg,show F 0=f 0 by simp [F]] at z
  have cut := sU.sum_add_tsum_nat_add J
  have shift (j : ℕ) : f ((J:ℝ)/D+((j:ℝ)+1)/D)=U (j+J) := by
    unfold U; push_cast; congr 1; ring
  change (∑' j : ℤ, F j)/D-((f 0+2*∑ j ∈ Finset.range J,U j)/D)=_
  simp_rw [shift,tsum_mul_left]
  rw [z,←cut]; ring

end SurveyPropagation.Fourier
