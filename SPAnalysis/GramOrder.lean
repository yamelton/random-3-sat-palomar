module
public import SPAnalysis.GramLaws
import all SPAnalysis.GramLaws
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

def kernelValue (ρ : ℝ≥0) (w : Law) (p y : Message) : ℝ :=
  ∫ z, delta p (delta y (fun ab => siteCost ab.1 ab.2)) z ∂(Response.pairLaw ρ w : Measure Pair)

def originValue (p y : Message) : ℝ := -2*Real.log (1-(p:ℝ)*(y:ℝ))

def kernelForm {N : ℕ} (K : Message → Message → ℝ) (P : Fin N → Message) (c : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, (c i*c j)*K (P i) (P j)

def energy {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  density n t*(∑ i, c i*feature n t (P i))^2

theorem damping_measurable (ρ : ℝ≥0) (w : Law) (n : ℕ) : Measurable (damping ρ w n) := by
  have ch : Measurable (fun v : ℝ × Pair => character n v.1 v.2) := by
    simp only [character,pair_mode_real,fieldAmplitude,fieldDifference]; fun_prop
  have h := ch.stronglyMeasurable.integral_prod_right' (ν := (Response.pairLaw ρ w : Measure Pair))
  have e : (fun t : ℝ => ∫ z, character n t z ∂(Response.pairLaw ρ w : Measure Pair))=damping ρ w n :=
    funext (pair_character ρ w n)
  exact e ▸ h.measurable

theorem damped_ground_integrable (ρ : ℝ≥0) (w : Law) (p y : Message) (n : ℕ) :
    Integrable (fun t => ground p y n t*damping ρ w n t) := by
  have g := ground_integrable p y n
  apply g.mono' (g.aestronglyMeasurable.mul (damping_measurable ρ w n).aestronglyMeasurable)
  exact ae_of_all _ fun t => by
    change ‖ground p y n t*damping ρ w n t‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ground_nonneg _ _ _ _),abs_of_nonneg (show 0 ≤ damping ρ w n t from Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (ground_nonneg _ _ _ _) (damping_le_one _ _ _ _)

private theorem energy_split {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ)
    (n : ℕ) (t d : ℝ) :
    energy P c n t*d = ∑ i, ∑ j, (c i*c j)*(ground (P i) (P j) n t*d) := by
  simp only [energy,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold ground; ring

private theorem energy_sum {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (d : ℕ → ℝ → ℝ)
    (K : Message → Message → ℝ)
    (hi : ∀ p y n, Integrable (fun t => ground p y n t*d n t))
    (hs : ∀ p y, HasSum (fun n => ∫ t : ℝ, ground p y n t*d n t) (K p y)) :
    HasSum (fun n => ∫ t : ℝ, energy P c n t*d n t) (kernelForm K P c) := by
  apply (hasSum_sum (s := Finset.univ) (fun i _ => hasSum_sum (s := Finset.univ)
    (fun j _ => (hs (P i) (P j)).mul_left (c i*c j)))).congr_fun
  intro n
  simp_rw [energy_split]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => (hi (P i) (P j) n).const_mul (c i*c j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => (hi (P i) (P j) n).const_mul _)]
  simp_rw [integral_const_mul]

theorem energy_integrable {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (n : ℕ) :
    Integrable (energy P c n) := by
  have eqn (t : ℝ) : energy P c n t = ∑ i, ∑ j, (c i*c j)*ground (P i) (P j) n t := by
    simpa only [mul_one] using energy_split P c n t 1
  exact (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (ground_integrable (P i) (P j) n).const_mul (c i*c j)).congr (ae_of_all _ fun t => (eqn t).symm)

theorem energy_nonneg {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ energy P c n t := mul_nonneg (density_nonneg _ _) (sq_nonneg _)

theorem energy_origin {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) :
    HasSum (fun n => ∫ t : ℝ, energy P c n t) (kernelForm originValue P c) := by
  simpa only [mul_one] using energy_sum P c (fun _ _ => 1) originValue
    (fun p y n => by simpa using! ground_integrable p y n) (fun p y => by simpa only [mul_one] using! at_origin_series p y)

theorem energy_actual {N : ℕ} (ρ : ℝ≥0) (w : Law) (P : Fin N → Message) (c : Fin N → ℝ) :
    HasSum (fun n => ∫ t : ℝ, energy P c n t*damping ρ w n t) (kernelForm (kernelValue ρ w) P c) :=
  energy_sum P c _ _ (damped_ground_integrable ρ w) (gram_average ρ w)

/-- Loewner order for all finite combinations of actual warning insertions.
Positivity follows from a square at each Fourier mode and frequency. -/
theorem kernel_order {N : ℕ} (ρ : ℝ≥0) (w : Law) (P : Fin N → Message) (c : Fin N → ℝ) :
    0 ≤ kernelForm (kernelValue ρ w) P c ∧ kernelForm (kernelValue ρ w) P c ≤ kernelForm originValue P c := by
  have ha := energy_actual ρ w P c
  have ho := energy_origin P c
  rw [←ha.tsum_eq,←ho.tsum_eq]
  refine ⟨tsum_nonneg (fun n => integral_nonneg (fun t => mul_nonneg (energy_nonneg ..) (Real.exp_nonneg _))),?_⟩
  apply ha.summable.tsum_le_tsum _ ho.summable
  intro n
  have z (t : ℝ) : energy P c n t*damping ρ w n t ≤ energy P c n t :=
    mul_le_of_le_one_right (energy_nonneg ..) (damping_le_one ..)
  exact integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (energy_nonneg ..) (Real.exp_nonneg _))
    (energy_integrable P c n) (ae_of_all _ z)

end SurveyPropagation.Fourier
