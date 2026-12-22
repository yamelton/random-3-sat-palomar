module
public import SPAnalysis.DampedGram
import all SPAnalysis.DampedGram
public import SPAnalysis.SeedExpansion
import all SPAnalysis.SeedExpansion
public import SPAnalysis.InsertionKernel
import all SPAnalysis.InsertionKernel
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators RealInnerProductSpace

namespace SurveyPropagation.Fourier

def gramEntry (ρ : ℝ≥0) (w : Law) (i j : ℕ) : ℝ :=
  ⟪attenuationMap ρ w (coordVector i),attenuationMap ρ w (coordVector j)⟫

theorem gram_response (ρ : ℝ≥0) (w : Law) (p : Message) (r : ℕ) :
    ⟪attenuationMap ρ w (coordVector r),attenuationMap ρ w (seed p)⟫=2*rowValue ρ w (r+1) p/((r:ℝ)+1) := by
  let T := attenuationMap ρ w
  let B (j : ℕ) := 2*rowValue ρ w (j+1) p/((j:ℝ)+1)
  have cap (j : ℕ) : |B j| ≤ 4 := by
    simp only [B,abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ)+1),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
    linarith only [row_bound ρ w (j+1) p]
  have eqn (n : ℕ) : ⟪T (probeVector r n),T (seed p)⟫=probeValue r (radius n) (kernelValue ρ w p) := by
    rw [real_inner_comm (T (seed p)) (T (probeVector r n))]
    simp only [T,probeVector,featureVector,map_sum,map_smul,inner_sum,real_inner_smul_right,damped_seed,probeValue]
  exact tendsto_nhds_unique ((T.continuous.continuousAt.tendsto.comp (probe_vector_limit r)).inner tendsto_const_nhds)
    ((sample_limit r cap (kernel_series ρ w p)).congr fun n => (eqn n).symm)

/-- Coefficient of warning moment h+1 in the response of output moment r+1. -/
def momentCoefficient (ρ : ℝ≥0) (w : Law) (r h : ℕ) : ℝ := (((r:ℝ)+1)/2)*gramEntry ρ w r h

theorem moment_coefficient_bound (ρ : ℝ≥0) (w : Law) (r h : ℕ) :
    |momentCoefficient ρ w r h| ≤ 2*((r:ℝ)+1) := by
  dsimp [momentCoefficient,gramEntry]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((r:ℝ)+1)/2)]
  have hb (j : ℕ) : ‖attenuationMap ρ w (coordVector j)‖ ≤ 2 :=
    (attenuation_contracts ..).trans (coord_norm_bound _)
  have ab := mul_le_mul (hb r) (hb h) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have hi := (norm_inner_le_norm (𝕜 := ℝ) (attenuationMap ρ w (coordVector r)) (attenuationMap ρ w (coordVector h))).trans ab
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((r:ℝ)+1)/2)).trans_eq (by ring)

theorem row_expansion (ρ : ℝ≥0) (w : Law) (p : Message) (r : ℕ) :
    HasSum (fun h : ℕ => momentCoefficient ρ w r h*(p:ℝ)^(h+1)) (rowValue ρ w (r+1) p) := by
  let T := attenuationMap ρ w
  have hs := ((innerSL ℝ (T (coordVector r))).hasSum (T.hasSum (seed_expansion p))).mul_left (((r:ℝ)+1)/2)
  have eqn : (((r:ℝ)+1)/2)*inner ℝ (T (coordVector r)) (T (seed p))=rowValue ρ w (r+1) p := by
    rw [gram_response]; field_simp
  rw [innerSL_apply_apply,eqn] at hs
  apply hs.congr_fun
  intro h
  simp only [innerSL_apply_apply,map_smul,smul_eq_mul,momentCoefficient,gramEntry,T]
  ring

theorem gram_order_on_coordinates (ρ : ℝ≥0) (w : Law) {d : ℕ} (v : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, (v i*v j)*gramEntry ρ w i j ∧
      (∑ i, ∑ j, (v i*v j)*gramEntry ρ w i j) ≤ ∑ i, 2*(v i)^2/((i:ℝ)+1) := by
  let T := attenuationMap ρ w
  have val : (∑ i, ∑ j, (v i*v j)*gramEntry ρ w i j)=‖T (coordSum v)‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [coordSum,map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    unfold gramEntry T; ring
  rw [val,←coordSum_sq]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (attenuation_contracts ..) _⟩

end SurveyPropagation.Fourier
