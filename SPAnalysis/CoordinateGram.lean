module
public import SPAnalysis.ProbeHilbert
import all SPAnalysis.ProbeHilbert
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace

namespace SurveyPropagation.Fourier

theorem coord_seed_inner (r : ℕ) (y : Message) :
    ⟪coordVector r,seed y⟫=2*(y:ℝ)^(r+1)/((r:ℝ)+1) := by
  let F (p : Message) := originValue p y
  let B (j : ℕ) := 2*(y:ℝ)^(j+1)/((j:ℝ)+1)
  have cap (j : ℕ) : |B j| ≤ 2 := by
    have y0 := y.2.1
    dsimp [B]
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(y:ℝ)^(j+1)/((j:ℝ)+1))]
    exact (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ y.2.1 y.2.2.le))
  have hs (p : Message) : HasSum (fun j => B j*(p:ℝ)^(j+1)) (F p) := by
    apply (origin_expansion p y).congr_fun
    intro j; dsimp [B]; ring
  have eqn (n : ℕ) : ⟪probeVector r n,seed y⟫=probeValue r (radius n) F := by
    simp only [probeVector,featureVector,sum_inner,real_inner_smul_left,seed_inner,probeValue,F]
  exact tendsto_nhds_unique ((probe_vector_limit r).inner tendsto_const_nhds)
    ((sample_limit r cap hs).congr fun n => (eqn n).symm)

theorem coordinate_inner (r h : ℕ) :
    ⟪coordVector r,coordVector h⟫=if r=h then 2/((r:ℝ)+1) else 0 := by
  let F (p : Message) := 2*(p:ℝ)^(r+1)/((r:ℝ)+1)
  let B (j : ℕ) := if r=j then 2/((r:ℝ)+1) else 0
  have cap (j : ℕ) : |B j| ≤ 2 := by
    dsimp [B]; split
    · rw [abs_of_nonneg (by positivity : 0 ≤ 2/((r:ℝ)+1))]
      exact div_le_self (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · norm_num
  have hs (p : Message) : HasSum (fun j => B j*(p:ℝ)^(j+1)) (F p) := by
    apply (hasSum_ite_eq r (F p)).congr_fun
    intro j; by_cases h : j=r
    · subst j; simp [B,F]; ring
    · simp [h,Ne.symm h,B]
  have eqn (n : ℕ) : ⟪coordVector r,probeVector h n⟫=probeValue h (radius n) F := by
    simp only [probeVector,featureVector,inner_sum,real_inner_smul_right,coord_seed_inner,probeValue,F]
  exact tendsto_nhds_unique (tendsto_const_nhds.inner (probe_vector_limit h))
    ((sample_limit h cap hs).congr fun n => (eqn n).symm)

def coordSum {d : ℕ} (v : Fin d → ℝ) : ModeSpace := ∑ i, v i • coordVector i

theorem coordSum_sq {d : ℕ} (v : Fin d → ℝ) :
    ‖coordSum v‖^2 = ∑ i, 2*(v i)^2/((i:ℝ)+1) := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [coordSum,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,coordinate_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum]
  have z : ∑ j : Fin d, v j*(if (j:ℕ)=(i:ℕ) then 2/((j:ℝ)+1) else 0)=v i*(2/((i:ℝ)+1)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [show (j:ℕ)≠(i:ℕ) from fun e => h (Fin.ext e)]
    · simp
  rw [z]; ring

end SurveyPropagation.Fourier
