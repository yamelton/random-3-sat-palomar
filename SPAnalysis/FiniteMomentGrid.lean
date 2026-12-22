module
public import SPAnalysis.FiniteMesh
import all SPAnalysis.FiniteMesh
public import SPAnalysis.MomentGridError
import all SPAnalysis.MomentGridError
@[expose] public section


noncomputable section
open MeasureTheory
open scoped BigOperators Topology NNReal
namespace SurveyPropagation.Fourier

theorem finite_moment_mesh_tail (ρ : ℝ≥0) (w : Law) (r N J : ℕ) {D : ℝ} (d : 0<D)
    (T1 : 1≤(J:ℝ)/D) (TN : (N:ℝ)≤(J:ℝ)/D) (cut : 2*(N:ℝ)^2≤((J:ℝ)/D)^2) :
    let T := (J:ℝ)/D
    |gridMoment ρ w r N D-(1/2+finiteMesh (dampedMomentCell ρ w r N) D J)| ≤
      ((r:ℝ)+1)*(9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-(Real.pi/2)*T)) := by
  let T := (J:ℝ)/D
  let f := dampedMomentCell ρ w r N
  let c := (r:ℝ)+1
  let t (j : ℕ) := T+((j:ℝ)+1)/D
  let B (j : ℕ) := (1/D)/2*∑ n ∈ Finset.range (N+1), |momentSpectrum ρ w r (n,t j)|
  have cp : 0≤c := by unfold c; positivity
  have even (a : ℝ) : f (-a)=f a := by simp only [f,dampedMomentCell,moment_mode_even,damping_even]
  have h := even_mesh_remainder f d J even (damped_samples_summable ρ w r N d)
  have tail := moment_mesh_high_tail ρ w r N (δ:=1/D) (T:=T) (by positivity) T1 TN cut
  have sc : Summable B := by simpa only [B,t,mul_one_div] using tail.1
  have sb : (∑' j, B j) ≤ 9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-(Real.pi/2)*T) := by
    simpa only [B,t,mul_one_div] using tail.2
  have eqn (a : ℝ) (nz : a≠0) : f a=c/4*∑ n ∈ Finset.range (N+1), momentSpectrum ρ w r (n,a) := by
    unfold f dampedMomentCell c
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
    rw [mode_value nz,momentSpectrum]; ring
  have bound (j : ℕ) : ‖2/D*f (t j)‖ ≤ c*B j := by
    have tp : 0<t j := by
      dsimp [t,T]; exact add_pos_of_nonneg_of_pos (zero_le_one.trans T1) (by positivity)
    rw [eqn _ tp.ne',Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos (by norm_num) d),abs_mul,
      abs_of_nonneg (div_nonneg cp (by norm_num))]
    have b := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs
      (fun n => momentSpectrum ρ w r (n,t j)) (Finset.range (N+1))) (show 0≤2/D*(c/4) by positivity)
    exact (by convert! b using 1 <;> simp only [B,Pi.mul_apply] <;> ring)
  have maj := sc.mul_left c
  have normS := Summable.of_nonneg_of_le (fun j => norm_nonneg (2/D*f (t j))) bound maj
  dsimp only
  change |(1/2+(∑' j : ℤ, f ((j:ℝ)/D))/D)-(1/2+finiteMesh f D J)|≤_
  rw [add_sub_add_left_eq_sub,h]
  refine (norm_tsum_le_tsum_norm normS).trans ((normS.tsum_le_tsum bound maj).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left sb cp

/-- Error of the finite trapezoidal sum for the actual updated moment.
The node at zero has half weight. The last positive node has full weight. -/
theorem finite_moment_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (r N J : ℕ) {D : ℝ}
    (d : 0<D) (hw : finiteInverse (productLaw (k-1) (by omega) x))
    (T1 : 1≤(J:ℝ)/D) (TN : (N:ℝ)≤(J:ℝ)/D) (cut : 2*(N:ℝ)^2≤((J:ℝ)/D)^2) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    let T := (J:ℝ)/D
    |moment (update k hk α x) (r+1)-(1/2+finiteMesh (dampedMomentCell ρ w r N) D J)| ≤
      4*(Real.sqrt (1/2))^N*damping ρ w N 0+
      4*(((r:ℝ)+1)/2+7)*Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message))/
        (Real.exp (Real.pi*D)-1)+((r:ℝ)+1)*(9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-(Real.pi/2)*T)) := by
  dsimp only
  exact (abs_sub_le _ (gridMoment _ _ r N D) _).trans (add_le_add (moment_grid_error k hk α x r N d hw)
    (finite_moment_mesh_tail _ _ r N J d T1 TN cut))

end SurveyPropagation.Fourier
