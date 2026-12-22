module
public import SPAnalysis.GramBound
import all SPAnalysis.GramBound
public import SPAnalysis.ModeDamping
import all SPAnalysis.ModeDamping
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace NNReal

namespace SurveyPropagation.Fourier

def modeEnergy (f : ModeSpace) (n : ℕ) : ℝ := ∫ t : ℝ, (f (n,t))^2

private theorem square_int (f : ModeSpace) : Integrable (fun ω => (f ω)^2) frequencyMeasure :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem square_int_mode (f : ModeSpace) (n : ℕ) : Integrable (fun t : ℝ => (f (n,t))^2) :=
  Measure.ae_count_iff.mp (square_int f).prod_right_ae n

theorem on_mode {p : Frequencies → Prop} (h : ∀ᵐ ω ∂frequencyMeasure, p ω) (n : ℕ) : ∀ᵐ t : ℝ, p (n,t) :=
  Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod h) n

theorem modes_recover_norm (f : ModeSpace) : HasSum (modeEnergy f) (‖f‖^2) := by
  let g (ω : Frequencies) := (f ω)^2
  have gi : Integrable g ((Measure.count : Measure ℕ).prod volume) := square_int f
  have s := integrable_count_iff.mp gi.integral_prod_left
  have eqn (i : ℕ) : ‖∫ t, g (i,t)‖ = modeEnergy f i := Real.norm_of_nonneg (integral_nonneg fun t => sq_nonneg _)
  simp only [eqn] at s
  apply s.hasSum_iff.mpr
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  have r : (∫ ω, inner ℝ (f ω) (f ω) ∂frequencyMeasure)=(∫ ω, g ω ∂frequencyMeasure) := by
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by simp [RCLike.inner_apply,g,sq]
  rw [r,frequencyMeasure,integral_prod g gi,integral_countable' gi.integral_prod_left]
  simp [measureReal_def,modeEnergy,g]

theorem low_mode_bound (ρ : ℝ≥0) (w : Law) {z : ℝ}
    (hz : Real.exp (-(ρ:ℝ)*moment w 1) ≤ z) (f : ModeSpace) :
    ‖attenuationMap ρ w f‖^2 ≤ z^2*‖f‖^2+modeEnergy f 0+z*modeEnergy f 1 := by
  let T := attenuationMap ρ w
  let b (n : ℕ) := z^2+(if n=0 then 1 else 0)+(if n=1 then z else 0)
  have z0 := (Real.exp_pos _).le.trans hz
  have bound (n : ℕ) (t : ℝ) : damping ρ w n t ≤ b n := by
    rcases n with _|n
    · simpa [b] using (damping_le_one ρ w 0 t).trans (le_add_of_nonneg_left (sq_nonneg z))
    rcases n with _|n
    · simpa [b] using ((mode_one_upper ρ w t).trans hz).trans (le_add_of_nonneg_left (sq_nonneg z))
    · simpa [b] using (mode_tail_upper ρ w (show 2 ≤ n+2 by omega) t).trans (pow_le_pow_left₀ (Real.exp_nonneg _) hz 2)
  have each (n : ℕ) : modeEnergy (T f) n ≤ b n*modeEnergy f n := by
    dsimp only [modeEnergy]
    rw [←integral_const_mul]
    apply integral_mono_ae (square_int_mode (T f) n) ((square_int_mode f n).const_mul (b n))
    filter_upwards [on_mode (attenuation_rep ρ w f) n] with t ht
    change (T f (n,t))^2 ≤ _
    rw [ht,mul_pow,attenuation,Real.sq_sqrt (show 0 ≤ damping ρ w n t from Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (bound n t) (sq_nonneg _)
  let E := modeEnergy f
  have sum : HasSum (fun n => b n*E n) (z^2*‖f‖^2+E 0+z*E 1) := by
    apply ((((modes_recover_norm f).mul_left (z^2)).add (hasSum_ite_eq 0 (E 0))).add (hasSum_ite_eq 1 (z*E 1))).congr_fun
    intro n
    by_cases a : n=0
    · subst n; simp [b,E]; ring
    by_cases a' : n=1
    · subst n; simp [b,E]; ring
    · simp [b,E,a,a']
  exact hasSum_le each (modes_recover_norm (T f)) sum

end SurveyPropagation.Fourier
