module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import ThreeSat.Hardy.Observation
import all ThreeSat.Hardy.Observation
@[expose] public section


/-! Accounting for accumulation of the one-mark error over a
Poisson sample of independent marks. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Hardy

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section


open ThreeSat.Reference ProbabilityTheory

variable {μ ν : Measure Msg} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {M e : ℝ}
abbrev Batch (n : ℕ) := Fin n → Msg
def step (f : ℝ → ℝ) (n : ℕ) (z : Msg × Batch n) :=
  f ((signOutput n z.2:ℝ)*(1-(z.1:ℝ)))
def atCount (μ : Measure Msg) (f : ℝ → ℝ) (n : ℕ) :=
  ∫ x, f (signOutput n x) ∂copies μ n

theorem step_int (μ ν : Measure Msg) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Test f M) (n : ℕ) : Integrable (step f n) (μ.prod (copies ν n)) :=
  bounded (hf.meas.comp (combine_meas.comp
    (((sign_meas n).comp measurable_snd).prodMk (strengthGap_meas.comp measurable_fst))))
    (fun z => hf.bound (Ioc_subset_Icc_self (combine (signOutput n z.2) (strengthGap z.1)).property))

theorem atCount_succ (μ : Measure Msg) [IsProbabilityMeasure μ] (hf : Test f M) (n : ℕ) :
    atCount μ f (n+1) = ∫ z, step f n z ∂μ.prod (copies μ n) := by
  refine Eq.trans ?_ (distinguished_mean μ 0 (step_int μ μ hf n)).eq
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [step,markAt,signOutput]
  rw [Fin.prod_univ_succAbove (fun i => 1-(x i:ℝ)) (0 : Fin (n+1)),mul_comm]

theorem prob_close {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {a b : Ω → ℝ} (ha : Integrable a ρ) (hb : Integrable b ρ)
    (h : ∀ x, |a x-b x| ≤ e) :
    |(∫ x, a x ∂ρ)-(∫ x, b x ∂ρ)| ≤ e := by
  rw [← integral_sub ha hb,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact h x))).trans (by simp)

theorem tensor (h : Near μ ν e) (hμ : Finite μ) (hν : Finite ν) (he : 0 ≤ e)
    (hf : Test f M) (n : ℕ) :
    |atCount μ f n-atCount ν f n| ≤ n*(e*M) := by
  induction n generalizing f with
  | zero => simp [atCount,signOutput]
  | succ n ih =>
    rw [atCount_succ μ hf,atCount_succ ν hf,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (∫ z, step f n z ∂μ.prod (copies ν n)) _).trans (add_le_add ?_ ?_)
    · have ha := step_int μ μ hf n
      have hb := step_int μ ν hf n
      rw [integral_prod _ ha,integral_prod _ hb]
      refine prob_close ha.integral_prod_left hb.integral_prod_left fun x => ?_
      simpa only [step,atCount,mul_comm (1-x.val)] using
        ih (hf.scale (show 1-x.val ∈ Icc (0:ℝ) 1 from
          ⟨sub_nonneg.mpr x.2.2.le,sub_le_self _ x.2.1⟩))
    · have ha := step_int μ ν hf n
      have hb := step_int ν ν hf n
      rw [integral_prod_symm _ ha,integral_prod_symm _ hb]
      exact prob_close ha.integral_prod_right hb.integral_prod_right fun x =>
        h.jump hμ hν he (hf.scale (Ioc_subset_Icc_self (signOutput n x).2))

theorem poisson (h : Near μ ν e) (hμ : Finite μ) (hν : Finite ν) (he : 0 ≤ e)
    (hf : Test f M) (r : ℝ≥0) :
    |(∫ x : Factor, f x.val ∂fieldsAt r μ)-(∫ x : Factor, f x.val ∂fieldsAt r ν)| ≤
      (r:ℝ)*(e*M) := by
  have hh (μ : Measure Msg) [IsProbabilityMeasure μ] :
      HasSum (fun n => poissonPMFReal r n*atCount μ f n)
        (∫ x : Factor, f x.val ∂fieldsAt r μ) :=
    mix_series r μ sign_meas hf.meas (bounded (μ:=fieldsAt r μ) hf.meas (fun x => hf.bound (Ioc_subset_Icc_self x.2)))
  have ht : HasSum (fun n => poissonPMFReal r n*(e*M)) (e*M) := by
    letI : IsProbabilityMeasure (mix r μ signOutput) := mix_prob r μ sign_meas
    simpa using mix_series r μ sign_meas (measurable_const (a:=e*M))
      (show Integrable (fun _ => e*M) (fieldsAt r μ) from integrable_const _)
  have hc := (hh μ).sub (hh ν)
  simp only [← mul_sub] at hc
  have ha := hc.neg
  simp only [← mul_neg] at ha
  have hz := tensor h hμ hν he hf 0
  simp only [Nat.cast_zero,zero_mul,abs_nonpos_iff] at hz
  rw [abs_le,neg_le]
  exact ⟨poisson_compare ha ht (by rw [hz,neg_zero]) (fun n => by
    have := (abs_le.mp (tensor h hμ hν he hf (n+1))).1
    push_cast at this; exact neg_le.mp this),
    poisson_compare hc ht hz (fun n => by
      simpa only [Nat.cast_succ] using (abs_le.mp (tensor h hμ hν he hf (n+1))).2)⟩

end
end ThreeSat.Hardy
