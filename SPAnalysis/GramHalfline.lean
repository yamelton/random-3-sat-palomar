module
public import SPAnalysis.ModeEnergy
import all SPAnalysis.ModeEnergy
public import SPAnalysis.FourierUpdates
import all SPAnalysis.FourierUpdates
public import SPAnalysis.Resolvent
import all SPAnalysis.Resolvent
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Complex
open scoped NNReal ComplexConjugate
namespace SurveyPropagation.Fourier

def harmonicMass {d : ℕ} (v : Fin d → ℝ) (n : ℕ) (t : ℝ) :=
  density n t*(∑ i,v i*(coefficient (node n t) (i.val+1)).re)^2

theorem linear_features_rep {d : ℕ} (v : Fin d → ℝ) (g : Fin d → ModeSpace)
    (f : Fin d → Frequencies → ℝ) (rep : ∀ i,(fun ω => g i ω)=ᵐ[frequencyMeasure] f i)
    (s : Finset (Fin d)) :
    (fun ω => (∑ i ∈ s,v i • g i : ModeSpace) ω)=ᵐ[frequencyMeasure] (fun ω => ∑ i ∈ s,v i*f i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! (Lp.coeFn_zero ℝ 2 frequencyMeasure)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i • g i) (∑ j ∈ s,v j • g j),Lp.coeFn_smul (v i) (g i),rep i,ih] with ω ha hm hp hh
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha hm
    rw [ha,hm,hp,hh]

theorem coord_mass_rep {d : ℕ} (v : Fin d → ℝ) :
    (fun ω => (coordSum v ω)^2)=ᵐ[frequencyMeasure] (fun ω => harmonicMass v ω.1 ω.2) := by
  filter_upwards [linear_features_rep v (fun i => coordVector i.val) _ (fun i => coordVector_rep i.val) Finset.univ] with ω h
  change (coordSum v ω)=_ at h
  rw [h,harmonicMass]; conv_rhs => lhs; rw [←Real.sq_sqrt (density_nonneg ω.1 ω.2)]
  rw [←mul_pow,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

theorem coef_real_even (h n : ℕ) (t : ℝ) :
    (coefficient (node n (-t)) h).re=(coefficient (node n t) h).re := by
  have eqn (j : ℕ) : coefficient (node n (-t)) j=conj (coefficient (node n t) j) := by
    have en : node n (-t)=conj (node n t) := by apply Complex.ext <;> simp [node]
    induction j with
    | zero => simp [coefficient]
    | succ j ih => rw [en] at ih; simp only [coefficient,en,ih,map_div₀,map_mul,map_sub,map_natCast,map_add,map_one]
  simp [eqn]

theorem harmonic_mass_nonneg {d : ℕ} (v : Fin d → ℝ) (n : ℕ) (t : ℝ) : 0≤harmonicMass v n t :=
  mul_nonneg (density_nonneg ..) (sq_nonneg _)
theorem harmonic_mass_even {d : ℕ} (v : Fin d → ℝ) (n : ℕ) (t : ℝ) : harmonicMass v n (-t)=harmonicMass v n t := by
  simp only [harmonicMass,density_even,coef_real_even]
theorem harmonic_mass_int {d : ℕ} (v : Fin d → ℝ) (n : ℕ) : Integrable (harmonicMass v n) :=
  (square_int_mode (coordSum v) n).congr (on_mode (coord_mass_rep v) n)

def fullGram {d : ℕ} (v : Fin d → ℝ) (n : ℕ) := ∫ t in Ioi (0:ℝ),harmonicMass v n t
def diagonalGram {d : ℕ} (v : Fin d → ℝ) := ∑ i,(v i)^2/((i:ℝ)+1)

theorem gram_diagonal_identity {d : ℕ} (v : Fin d → ℝ) : HasSum (fullGram v) (diagonalGram v) := by
  have h := (modes_recover_norm (coordSum v)).mul_left (1/2:ℝ)
  rw [coordSum_sq,Finset.mul_sum] at h
  convert! h.congr_fun (g:=fullGram v) (fun n => ?_) using 1
  · apply Finset.sum_congr rfl; intro i _; ring
  · rw [modeEnergy,integral_congr_ae (on_mode (coord_mass_rep v) n),half_integral (harmonic_mass_int v n) (harmonic_mass_even v n)]
    unfold fullGram; ring

def resolventAt (ρ : ℝ≥0) (w : Law) (σ τ : ℝ) (n : ℕ) (t : ℝ) := resolventFactor σ τ (damping ρ w n t)
theorem resolve_bounds (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (n : ℕ) (t : ℝ) :
    0≤resolventAt ρ w σ τ n t ∧ resolventAt ρ w σ τ n t≤1 := by
  have y := damping_le_one ρ w n t
  have yp : 0≤damping ρ w n t := Real.exp_nonneg _
  have d : 0<σ-τ*damping ρ w n t := by linarith only [mul_le_of_le_one_right t0 y,st]
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr st.le) yp) d.le,?_⟩
  apply (div_le_iff₀ d).mpr; linarith only [mul_le_of_le_one_right (t0.trans st.le) y]

def resolvedGram {d : ℕ} (v : Fin d → ℝ) (ρ : ℝ≥0) (w : Law) (σ τ : ℝ) (n : ℕ) :=
  ∫ t in Ioi (0:ℝ),resolventAt ρ w σ τ n t*harmonicMass v n t
theorem resolved_mass_int {d : ℕ} (v : Fin d → ℝ) (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (n : ℕ) :
    Integrable (fun t => resolventAt ρ w σ τ n t*harmonicMass v n t) := by
  have F := damping_measurable ρ w n
  have m : Measurable (resolventAt ρ w σ τ n) :=
    (measurable_const.mul F).div (measurable_const.sub (measurable_const.mul F))
  apply (harmonic_mass_int v n).mono' (m.aestronglyMeasurable.mul (harmonic_mass_int v n).aestronglyMeasurable)
  apply ae_of_all; intro t
  change ‖resolventAt ρ w σ τ n t*harmonicMass v n t‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (resolve_bounds ρ w t0 st n t).1 (harmonic_mass_nonneg ..))]
  exact mul_le_of_le_one_left (harmonic_mass_nonneg ..) (resolve_bounds ρ w t0 st n t).2

theorem resolved_halfline {d : ℕ} (v : Fin d → ℝ) (ρ : ℝ≥0) (w : Law) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) :
    HasSum (resolvedGram v ρ w σ τ) (‖resolved ρ w t0 st (coordSum v)‖^2/2) := by
  let z := resolved ρ w t0 st (coordSum v)
  have ae : (fun ω => (z ω)^2)=ᵐ[frequencyMeasure] (fun ω => resolventAt ρ w σ τ ω.1 ω.2*harmonicMass v ω.1 ω.2) := by
    filter_upwards [resolved_rep ρ w t0 st (coordSum v),coord_mass_rep v] with ω hv hm
    dsimp only [z]; rw [hv,mul_pow,hm]
    change (Real.sqrt (resolventAt ρ w σ τ ω.1 ω.2))^2*_=_
    rw [Real.sq_sqrt (resolve_bounds ρ w t0 st ω.1 ω.2).1]
  have h := (modes_recover_norm z).mul_left (1/2:ℝ)
  convert! h.congr_fun (g:=resolvedGram v ρ w σ τ) (fun n => ?_) using 1
  · dsimp [z]; ring
  · rw [modeEnergy,integral_congr_ae (on_mode ae n),half_integral (resolved_mass_int v ρ w t0 st n)
      (fun t => by simp only [resolventAt,damping_even,harmonic_mass_even])]
    unfold resolvedGram; ring

end SurveyPropagation.Fourier
