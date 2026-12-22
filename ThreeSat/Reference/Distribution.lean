module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import ThreeSat.Reference.Geometry
import all ThreeSat.Reference.Geometry
public import ThreeSat.Tree.Process
import all ThreeSat.Tree.Process
@[expose] public section


/-! Identification of the finite recurrence with independent marks
and a Poisson count, prior to any numerical checks. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability ProbabilityTheory
noncomputable section

def freq : ℝ≥0 := ⟨intensity,intensity_range.1⟩
def field (μ : Measure Msg) := mix freq μ signOutput

variable {μ : Measure Msg} [IsProbabilityMeasure μ]
instance field_prob : IsProbabilityMeasure (field μ) := mix_prob _ _ sign_meas

def Realizes (μ : Measure Msg) (L : Atoms) : Prop :=
  ∀ (f : ℝ → ℝ), (∫ y : Msg, f (1-(y:ℝ)) ∂μ) = act L f 1

variable {L : Atoms} {f : ℝ → ℝ} {M : ℝ}

omit [IsProbabilityMeasure μ] in
theorem realizes_scaled (hm : Realizes μ L) (x : ℝ) :
    (∫ y : Msg, f (x*(1-(y:ℝ))) ∂μ) = act L f x := by
  simpa only [← act_mul,mul_one] using hm (fun v => f (x*v))

theorem realized_powers (hm : Realizes μ L) (ok : checkMarks L)
    (hf : Test f M) (n : ℕ) :
    (∫ x, f (signOutput n x) ∂copies μ n) = (act L)^[n] f 1 := by
  induction n generalizing f with
  | zero => simp [signOutput]
  | succ n ih =>
    let g (z : Msg × (Fin n → Msg)) := f ((signOutput n z.2:ℝ)*(1-(z.1:ℝ)))
    have hg : Measurable g := hf.meas.comp (combine_meas.comp
      (((sign_meas n).comp measurable_snd).prodMk (strengthGap_meas.comp measurable_fst)))
    have hgi : Integrable g (μ.prod (copies μ n)) :=
      bounded hg (fun z => hf.bound (Ioc_subset_Icc_self
        (combine (signOutput n z.2) (strengthGap z.1)).property))
    have hh := (distinguished_mean μ (0 : Fin (n+1)) hgi).eq
    rw [integral_prod_symm g hgi] at hh
    have he (x : Fin (n+1) → Msg) : f (signOutput (n+1) x) = g (markAt 0 x) := by
      unfold g markAt signOutput
      dsimp only
      rw [Fin.prod_univ_succAbove (fun i => 1-(x i:ℝ)) (0 : Fin (n+1)),mul_comm]
    simp_rw [he]
    rw [hh,Function.iterate_succ_apply,← ih (act_test ok hf)]
    exact integral_congr_ae (ae_of_all _ fun x => realizes_scaled (f:=f) hm (signOutput n x))

theorem power_sum {A : Plan} (hr : A.rate = intensity)
    (hm : Realizes μ L) (ok : checkMarks L) (hf : Test f M) :
    HasSum (A.power (act L) f)
      ((A.scale:ℝ)*exp intensity*(∫ x : Factor, f x.val ∂field μ)) := by
  have hi : Integrable (fun x : Factor => f x.val) (field μ) :=
    bounded hf.meas (fun x => hf.bound (Ioc_subset_Icc_self x.2))
  refine ((mix_series freq μ sign_meas hf.meas hi).mul_left ((A.scale:ℝ)*exp intensity)).congr_fun ?_
  intro n
  dsimp only
  rw [realized_powers hm ok hf,Plan.power,hr,poissonPMFReal]
  rw [show (freq:ℝ) = intensity from rfl]
  rw [exp_neg]
  field_simp

theorem field_bound {A : Plan} (hr : A.rate = intensity)
    (hm : Realizes μ L) (ok : checkMarks L) (ha : A.Models (act L))
    (hf : Test f M) (hp : 0 < M) {C : ℤ} {Q : Rule}
    (hq : 0 < mass Q) (hc : A.finalCheck 62 Q C) :
    |(∫ x : Factor, f x.val ∂field μ)-average A.grid.den Q f| ≤ (2*(C:ℝ)/mass Q)*M := by
  have hd := Plan.final_bound ha (by decide : 14 ≤ 62) zero_lt_one test_one
    (power_sum hr hm ok test_one) hc
  simp [eval_one] at hd
  refine normalized hq ?_ (Plan.final_bound ha (by decide : 14 ≤ 62) hp hf
    (power_sum hr hm ok hf) hc) hd
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf.bound (Ioc_subset_Icc_self x.2))
    |>.trans (by simp)

end
end ThreeSat.Reference
