module
public import OAI.Probability.DilutedSpin.PoissonCompat
import all OAI.Probability.DilutedSpin.PoissonCompat
public import ThreeSat.Mean
import all ThreeSat.Mean
@[expose] public section


/-!
Bounded tests of an independent Poisson number of marks. We allow the output
to be any measurable function of the ordered marks at that count.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace ThreeSat.Tree
variable {Ω Γ Δ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Δ]

def copies (μ : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance copies_prob (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (copies μ n) := by unfold copies; infer_instance

abbrev Output (Ω Γ : Type*) := (n : ℕ) → (Fin n → Ω) → Γ

def mix (r : ℝ≥0) (μ : Measure Ω) (f : Output Ω Γ) : Measure Γ :=
  (poissonMeasure r).bind (fun n => (copies μ n).map (f n))

theorem mix_apply (r : ℝ≥0) (μ : Measure Ω) (f : Output Ω Γ) (s : Set Γ) (hs : MeasurableSet s) :
    mix r μ f s = ∫⁻ n, ((copies μ n).map (f n)) s ∂poissonMeasure r := by
  rw [mix, Measure.bind_apply hs Measurable.of_discrete.aemeasurable]

theorem mix_prob (r : ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Output Ω Γ} (hf : ∀ n, Measurable (f n)) :
    IsProbabilityMeasure (mix r μ f) := by
  constructor
  rw [mix_apply _ _ _ _ MeasurableSet.univ]
  simp_rw [Measure.map_apply (hf _) MeasurableSet.univ]
  simp

theorem mix_sum (r : ℝ≥0) (μ : Measure Ω) (f : Output Ω Γ) :
    mix r μ f = Measure.sum (fun n => poissonMeasure r {n} • (copies μ n).map (f n)) := by
  ext s hs
  rw [mix_apply _ _ _ s hs, lintegral_countable', Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply, smul_eq_mul, mul_comm]

theorem mix_map (r : ℝ≥0) (μ : Measure Ω) {f : Output Ω Γ} (hf : ∀ n, Measurable (f n))
    {g : Γ → Δ} (hg : Measurable g) :
    (mix r μ f).map g = mix r μ (fun n => g ∘ f n) := by
  ext s hs
  rw [Measure.map_apply hg hs, mix_apply _ _ _ _ (hg hs), mix_apply _ _ _ _ hs]
  apply lintegral_congr
  intro n
  rw [← Measure.map_apply hg hs, Measure.map_map hg (hf n)]

theorem mix_input_map (r : ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → Γ} (hg : Measurable g)
    {f : Output Γ Δ} (hf : ∀ n, Measurable (f n)) :
    mix r (μ.map g) f = mix r μ (fun n x => f n (fun i => g (x i))) := by
  unfold mix
  congr 1
  funext n
  have he : copies (μ.map g) n =
      (copies μ n).map (fun x i => g (x i)) := by
    unfold copies
    exact (Measure.pi_map_pi (μ := fun _ : Fin n => μ)
      (f := fun _ => g) (fun _ => hg.aemeasurable)).symm
  rw [he, Measure.map_map (hf n) (by fun_prop)]
  rfl

theorem mix_series (r : ℝ≥0) (μ : Measure Ω) {f : Output Ω Γ} (hf : ∀ n, Measurable (f n))
    {g : Γ → ℝ} (hg : Measurable g) (hi : Integrable g (mix r μ f)) :
    HasSum (fun n => poissonPMFReal r n *
      ∫ x, g (f n x) ∂copies μ n) (∫ y, g y ∂mix r μ f) := by
  rw [mix_sum] at hi ⊢
  apply (hasSum_integral_measure hi).congr_fun
  intro n
  rw [integral_smul_measure, integral_map (hf n).aemeasurable hg.aestronglyMeasurable,
    smul_eq_mul, poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem bounded {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) {b : ℝ} (h : ∀ x, |g x| ≤ b) : Integrable g μ := by
  exact (integrable_const b).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

theorem bounded' {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) {b : ℝ} (h : ∀ x, g x ∈ Icc (0:ℝ) b) : Integrable g μ :=
  bounded hg (fun x => (abs_of_nonneg (h x).1).le.trans (h x).2)

theorem poisson_shift (r : ℝ≥0) (n : ℕ) :
    poissonPMFReal r (n+1)*(n+1:ℝ) = r*poissonPMFReal r n := by
  rw [poissonPMFReal, poissonPMFReal, Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem poisson_compare {r : ℝ≥0} {f g : ℕ → ℝ} {a b : ℝ}
    (ha : HasSum (fun n => poissonPMFReal r n*f n) a)
    (hb : HasSum (fun n => poissonPMFReal r n*g n) b)
    (hz : f 0 = 0) (hs : ∀ n, f (n+1) ≤ (n+1:ℝ)*g n) : a ≤ r*b := by
  have he : HasSum (fun n => poissonPMFReal r (n+1)*f (n+1)) a :=
    (hasSum_nat_add_iff (f := fun n => poissonPMFReal r n*f n) 1).mpr (by simpa [hz])
  refine hasSum_le ?_ he (hb.mul_left _)
  intro n
  apply le_trans (mul_le_mul_of_nonneg_left (hs n) poissonPMFReal_nonneg)
  rw [← mul_assoc,poisson_shift,mul_assoc]

end ThreeSat.Tree
