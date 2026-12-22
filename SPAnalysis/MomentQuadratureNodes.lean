module
public import SPAnalysis.RetainedTrialScore
import all SPAnalysis.RetainedTrialScore
public import SPAnalysis.PrintedGridErrors
import all SPAnalysis.PrintedGridErrors
public import SPAnalysis.SharpMean
import all SPAnalysis.SharpMean
public import EndpointAudit.MomentQuadrature
import all EndpointAudit.MomentQuadrature
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.MomentQuadrature
open SiteQuadrature

theorem coefficient_table (n j R : ℕ) : (coeffTable n j R).size=R+1 ∧
    ∀ i≤R,(coeffTable n j R)[i]!.Contains (coefficient (node n ((j:ℝ)/16)) i) := by
  induction R with
  | zero =>
    refine ⟨rfl,?_⟩; intro i h; obtain rfl : i=0 := by omega
    have a : one.Contains 1 := by simpa only [one,Int.cast_one] using I.contains_whole 1
    have b : zero.Contains 0 := by simpa only [zero,Int.cast_zero] using I.contains_whole 0
    exact ⟨a,b⟩
  | succ R ih =>
    let a := coeffTable n j R
    let v := tick a[R]! n j (R+1)
    change (a.push v).size=R+1+1 ∧ _
    have sz : a.size=R+1 := ih.1
    refine ⟨by simp [sz],?_⟩
    intro i hi; change (a.push v)[i]!.Contains _
    rw [getElem!_pos _ i (by simp [sz]; omega)]
    by_cases lt : i<a.size
    · rw [Array.getElem_push_lt lt,←getElem!_pos a i lt]; exact ih.2 i (by omega)
    · obtain rfl : i=a.size := by omega
      rw [Array.getElem_push_eq,sz]
      exact coefficient_tick n j R (ih.2 R le_rfl)

theorem harmonic_contains (i : ℕ) :
    (harmonic i).Contains (∑ l ∈ Finset.range i,((l:ℝ)+1)⁻¹) := by
  induction i with
  | zero => simpa [harmonic,zero] using I.contains_whole 0
  | succ i ih =>
    rw [Finset.sum_range_succ]
    apply I.contains_add ih
    convert I.contains_rat 1 ((i:ℤ)+1) (by positivity) using 1; push_cast; ring

private theorem at_index {α : Type} [Inhabited α] {R : ℕ} (f : Fin R → α) {i : ℕ} (hi : i<R) :
    (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by
  simp [getElem!_pos,hi]

def momentValue (ρ : ℝ≥0) (w : SurveyPropagation.Law) (i n j : ℕ) :=
  ((i:ℝ)+1)*continuousMomentMode i n ((j:ℝ)/16)*damping ρ w n ((j:ℝ)/16)/(if j=0 then 64 else 32)

theorem node_moments {psi : I} (ρ : ℝ≥0) (w : SurveyPropagation.Law) (n j R i : ℕ)
    (ij : i<R) (hj : j≤1024) (hp : psi.Contains (damping ρ w n ((j:ℝ)/16))) :
    (nodeMoments n j R psi)[i]!.Contains (momentValue ρ w i n j) := by
  let den := if j=0 then 64 else 32
  have dp : 0<den := by dsimp [den]; split <;> decide
  have dc : (den:ℝ)=(if j=0 then 64 else 32) := by dsimp [den]; split <;> norm_num
  by_cases orig : n=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := orig
    simp only [nodeMoments,Bool.and_eq_true,decide_eq_true_eq,eq_self,true_and,if_true]
    rw [at_index _ ij]
    have kernel : density 2 0=1/Real.pi := by
      have hn : node 2 0=1 := by apply Complex.ext <;> norm_num [node]
      simp [density,hn,Complex.Gamma_one,Nat.factorial,div_eq_mul_inv]
    have hp0 : damping ρ w 0 0=1 := by simp [damping_at_zero]
    have val := I.contains_neg (I.contains_overNat
      (I.contains_divPos (I.contains_scale (harmonic_contains i) 2) I.contains_pi constants_valid.2.2)
      (by decide : 0<64))
    convert val using 1
    simp only [momentValue,Nat.cast_zero,zero_div,continuousMomentMode,
      (zero_polynomial_at_origin i).1,kernel,hp0]
    push_cast; field_simp
  · have live : 0<n ∨ 0<j := by omega
    have wh := weight_contains n j hj live
    have c := (coefficient_table n j R).2 (i+1) (by omega)
    have dens : continuousMomentMode i n ((j:ℝ)/16)=signedCoefficient i (n,(j:ℝ)/16) := by
      by_cases z : n=0
      · apply mode_value; exact div_ne_zero (by exact_mod_cast (show j≠0 by omega)) (by norm_num)
      · simp [continuousMomentMode,z]
    simp only [nodeMoments,Bool.and_eq_true,decide_eq_true_eq,if_neg orig]
    rw [at_index _ ij]
    have val := I.contains_scale (I.contains_mul (I.contains_overNat (I.contains_mul wh hp) dp) c.1) (i+1)
    convert val using 1
    simp only [momentValue,dens,signedCoefficient,Nat.cast_add_one,dc]; ring

theorem moment_sum_eq_mesh (ρ : ℝ≥0) (w : SurveyPropagation.Law) (i N : ℕ) :
    (∑ n ∈ Finset.range (N+1),∑ j ∈ Finset.range 1025,momentValue ρ w i n j)=
      finiteMesh (dampedMomentCell ρ w i N) 16 1024 := by
  let cell := dampedMomentCell ρ w i N
  have col (j : ℕ) : (∑ n ∈ Finset.range (N+1),momentValue ρ w i n j)=
      4*cell ((j:ℝ)/16)/(if j=0 then 64 else 32) := by
    simp only [momentValue,←Finset.sum_div,cell,dampedMomentCell]
    rw [Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro n _; ring
  rw [Finset.sum_comm]; simp_rw [col]
  rw [show (1025:ℕ)=1024+1 by decide,Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero,if_false,eq_self,if_true,Nat.cast_zero,zero_div,Nat.cast_add_one,finiteMesh]
  dsimp only [cell]; rw [←Finset.sum_div,←Finset.mul_sum]; ring

end SPA.MomentQuadrature
