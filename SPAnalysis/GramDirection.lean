module
public import SPAnalysis.GramChange
import all SPAnalysis.GramChange
public import SPAnalysis.GramBound
import all SPAnalysis.GramBound
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal RealInnerProductSpace

namespace SurveyPropagation.Fourier

def shock (ρ : ℝ≥0) (u v : Law) (j : ℕ) : ℝ := (ρ:ℝ)*(moment v (j+1)-moment u (j+1))

def shockVector (ρ : ℝ≥0) (w u v : Law) : ModeSpace :=
  ∑' j, shock ρ u v j • attenuationMap ρ w (coordVector j)

theorem shock_sum (ρ : ℝ≥0) (w u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) :
    HasSum (fun j => shock ρ u v j • attenuationMap ρ w (coordVector j)) (shockVector ρ w u v) := by
  have su := (summable_nat_add_iff 1).mpr (hasSum_moments u hu).summable
  have sv := (summable_nat_add_iff 1).mpr (hasSum_moments v hv).summable
  apply Summable.hasSum
  apply Summable.of_norm_bounded (((sv.sub su).mul_left (ρ:ℝ)).abs.mul_right 2)
  intro j; rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((attenuation_contracts ..).trans (coord_norm_bound j)) (abs_nonneg _)

theorem shock_row (ρ : ℝ≥0) (w u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) (r : ℕ) :
    (ρ:ℝ)*Response.insertionChange ρ w u v (Response.rootTest (r+1))=
      (((r:ℝ)+1)/2)*inner ℝ (attenuationMap ρ w (coordVector r)) (shockVector ρ w u v) := by
  have a := (gram_change ρ w u v hu hv r).mul_left (ρ:ℝ)
  have b := ((innerSL ℝ (attenuationMap ρ w (coordVector r))).hasSum (shock_sum ρ w u v hu hv)).mul_left (((r:ℝ)+1)/2)
  apply a.unique
  apply b.congr_fun
  intro j
  simp only [innerSL_apply_apply,map_smul,smul_eq_mul,momentCoefficient,gramEntry,shock]
  ring

/-- A common finite-section bound controls the full vector of output moment
variations. Input domination is coordinatewise and includes the Poisson rate. -/
theorem direction_energy (ρ : ℝ≥0) (w u v : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    (a input : ℕ → ℝ) (a0 : ∀ i, 0 < a i) {q D : ℝ} (q0 : 0 ≤ q)
    (frame : ∀ (s : Finset ℕ) (g : ModeSpace), (∑ j ∈ s, a j*(inner ℝ (attenuationMap ρ w (unitCoord j)) g)^2) ≤ q*‖g‖^2)
    (gap : ∀ j, |shock ρ u v j| ≤ a j*|input j|)
    (inputSum : ∀ N : ℕ, (∑ j ∈ Finset.range N, a j/((j:ℝ)+1)*(input j)^2) ≤ D)
    (s : Finset ℕ) :
    (∑ j ∈ s, a j/((j:ℝ)+1)*((ρ:ℝ)*Response.insertionChange ρ w u v (Response.rootTest (j+1)))^2) ≤ q^2*D := by
  let T := attenuationMap ρ w
  let h (i : ℕ) := (i:ℝ)+1
  let m (i : ℕ) := Real.sqrt (a i)*Real.sqrt (h i/2)
  let c (i : ℕ) := shock ρ u v i/m i
  let V (i : ℕ) := Real.sqrt (a i) • T (unitCoord i)
  let Y := shockVector ρ w u v
  have hpos (i : ℕ) : 0 < h i := by dsimp [h]; positivity
  have mp (i : ℕ) : 0 < m i := mul_pos (Real.sqrt_pos.mpr (a0 _)) (Real.sqrt_pos.mpr (div_pos (hpos _) (by norm_num)))
  have msq (i : ℕ) : (m i)^2=a i*(h i/2) := by
    dsimp only [m]
    rw [mul_pow,Real.sq_sqrt (a0 _).le,Real.sq_sqrt (div_nonneg (hpos _).le (by norm_num : (0:ℝ)≤2))]
  have term (i : ℕ) : c i • V i=shock ρ u v i • T (coordVector i) := by
    dsimp only [V,unitCoord,c]
    rw [map_smul,smul_smul,smul_smul]
    congr 1
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mp i).ne'
  have lim := (shock_sum ρ w u v hu hv).tendsto_sum_nat
  have cq (i : ℕ) : (c i)^2 ≤ 2*(a i/(h i)*(input i)^2) := by
    have gg := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (a0 i).le (abs_nonneg _))).mpr (gap i)
    rw [sq_abs,mul_pow,sq_abs] at gg
    dsimp only [c]; rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (mp i))).mpr
    rw [msq]
    refine gg.trans_eq ?_
    field_simp [(hpos i).ne']
  have multi (N : ℕ) : ‖∑ i ∈ Finset.range N, shock ρ u v i • T (coordVector i)‖^2 ≤ q*(2*D) := by
    have hf (g : ModeSpace) : ∑ i ∈ Finset.range N, (inner ℝ (V i) g)^2 ≤ q*‖g‖^2 := by
      simpa only [V,T,real_inner_smul_left,mul_pow,Real.sq_sqrt (a0 _).le] using frame (Finset.range N) g
    have syn := synthesis_of_analysis (Finset.range N) V q0 hf c
    simp_rw [term] at syn
    apply syn.trans
    apply mul_le_mul_of_nonneg_left _ q0
    have bd := Finset.sum_le_sum (s := Finset.range N) (fun i _ => cq i)
    rw [←Finset.mul_sum] at bd
    exact bd.trans (mul_le_mul_of_nonneg_left (inputSum N) (by norm_num))
  have ny : ‖Y‖^2 ≤ q*(2*D) := le_of_tendsto' (lim.norm.pow 2) multi
  have each (i : ℕ) : a i/((i:ℝ)+1)*((ρ:ℝ)*Response.insertionChange ρ w u v (Response.rootTest (i+1)))^2=
      (1/2)*(a i*(inner ℝ (T (unitCoord i)) Y)^2) := by
    rw [shock_row ρ w u v hu hv,unitCoord,map_smul,real_inner_smul_left]
    change a i/h i*((h i/2)*inner ℝ (T (coordVector i)) Y)^2=(1/2)*(a i*(Real.sqrt (h i/2)*inner ℝ (T (coordVector i)) Y)^2)
    simp only [mul_pow,Real.sq_sqrt (div_nonneg (hpos i).le (by norm_num : (0:ℝ)≤2))]
    field_simp [(hpos i).ne']
  simp_rw [each]
  rw [←Finset.mul_sum]
  have full := (frame s Y).trans (mul_le_mul_of_nonneg_left ny q0)
  exact (mul_le_mul_of_nonneg_left full (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end SurveyPropagation.Fourier
