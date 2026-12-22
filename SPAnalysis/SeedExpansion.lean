module
public import SPAnalysis.CoordinateGram
import all SPAnalysis.CoordinateGram
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace

namespace SurveyPropagation.Fourier

theorem coord_norm_sq (r : ℕ) : ‖coordVector r‖^2=2/((r:ℝ)+1) := by
  rw [←real_inner_self_eq_norm_sq,coordinate_inner,if_pos rfl]

theorem coord_norm_bound (r : ℕ) : ‖coordVector r‖ ≤ 2 := by
  have h := coord_norm_sq r
  have bound : 2/((r:ℝ)+1) ≤ 2 := div_le_self (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  nlinarith only [h,bound,norm_nonneg (coordVector r)]

/-- The feature of a genuine insertion is the convergent sum of its moment features. -/
theorem seed_expansion (p : Message) :
    HasSum (fun j : ℕ => (p:ℝ)^(j+1) • coordVector j) (seed p) := by
  let a (j : ℕ) := (p:ℝ)^(j+1) • coordVector j
  have geo := (summable_nat_add_iff 1).mpr (hasSum_geometric_of_lt_one p.2.1 p.2.2).summable
  have summ : Summable a := by
    apply Summable.of_norm_bounded (geo.mul_right 2)
    intro j
    dsimp only [a]
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg p.2.1 _)]
    exact mul_le_mul_of_nonneg_left (coord_norm_bound j) (pow_nonneg p.2.1 _)
  let v := ∑' j, a j
  have hs : HasSum a v := summ.hasSum
  have coord (r : ℕ) : ⟪coordVector r,v⟫=⟪coordVector r,seed p⟫ := by
    have inner := (innerSL ℝ (coordVector r)).hasSum hs
    rw [coord_seed_inner]
    apply inner.unique
    apply (hasSum_ite_eq r (2*(p:ℝ)^(r+1)/((r:ℝ)+1))).congr_fun
    intro j
    by_cases eqn : j=r
    · subst j
      simp only [real_inner_smul_right,ite_true,if_pos rfl,a,innerSL_apply_apply,coordinate_inner]; ring
    · simp only [a,innerSL_apply_apply,real_inner_smul_right,coordinate_inner,if_neg eqn,if_neg (Ne.symm eqn),mul_zero]
  have paired (f : ModeSpace) : HasSum (fun j => (p:ℝ)^(j+1)*inner ℝ f (coordVector j)) (inner ℝ f v) := by
    simpa only [a,innerSL_apply_apply,real_inner_smul_right] using! (innerSL ℝ f).hasSum hs
  have diff : ⟪v,v⟫=⟪seed p,v⟫ := by
    apply (paired v).unique
    apply (paired (seed p)).congr_fun
    intro j
    rw [real_inner_comm (coordVector j) v,coord,real_inner_comm (coordVector j) (seed p)]
  have gram : ⟪seed p,v⟫=⟪seed p,seed p⟫ := by
    rw [seed_inner]; apply (paired (seed p)).unique
    apply (origin_expansion p p).congr_fun
    intro j; rw [real_inner_comm (coordVector j) (seed p),coord_seed_inner]; ring
  have ns : ‖v-seed p‖^2=0 := by
    rw [norm_sub_sq_real,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,diff,real_inner_comm (seed p) v,gram]
    ring
  have eqn : v=seed p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ns))
  exact eqn ▸ hs

end SurveyPropagation.Fourier
