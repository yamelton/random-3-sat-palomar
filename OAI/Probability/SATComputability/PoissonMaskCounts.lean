module
/- Adapted from OpenAI's openai/math (Apache-2.0). Changes for Lean 4.24 and
   the selection of lemmas used here are documented in OAI/PORT.md. -/
public import OAI.Probability.SATComputability.MaskLaw
import all OAI.Probability.SATComputability.MaskLaw
public import OAI.Probability.SATComputability.FinitePushforward
import all OAI.Probability.SATComputability.FinitePushforward
public import OAI.Probability.SATComputability.ClauseRestoration
import all OAI.Probability.SATComputability.ClauseRestoration
@[expose] public section


namespace OAI

namespace FixedClauseThreshold.Computability

open DilutedSpinGlass _root_.MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

noncomputable def markedMaskLaw {A X : Type*} [Fintype A] [Nonempty A] [Fintype X]
    (r : ℝ≥0) (mask : A → Finset X) : FiniteLaw (Finset X) :=
  poissonMixture r (fun d => finiteMap (FiniteLaw.uniform : FiniteLaw (Fin d → A))
    (fun as => Finset.univ.filter (fun x => ∀ j, x ∈ mask (as j))))

theorem markedMaskLaw_counts {A X : Type} [Fintype A] [Nonempty A] [Fintype X]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (r : ℝ≥0) (mask : A → Finset X) (f : Finset X → ℝ) :
    (markedMaskLaw r mask).expect f =
      ∫ counts : A → ℕ, f (countsMask mask counts)
        ∂Measure.pi (fun _ : A => poissonMeasure (r / Fintype.card A)) := by
  let μ := Measure.pi (fun _ : A => poissonMeasure (r / Fintype.card A))
  have hg := measurable_of_countable (countsMask mask)
  have he : markedMaskLaw r mask = finitePushforward μ (countsMask mask) hg := by
    apply finiteLaw_eq_of_contains
    intro S
    rw [finitePushforward_expect, markedMaskLaw, poissonMixture_expect]
    simp only [finiteMap_expect]
    exact mask_containment r mask S
  rw [he, finitePushforward_expect]

theorem candidateBlock_counts {n : ℕ} [NeZero n] (r : ℝ≥0) (k : ℕ)
    (f : Finset (DeletionCandidate n) → ℝ) :
    (candidateBlock r k (Finset.univ : Finset (DeletionCandidate n))).expect f =
      ∫ counts : (Fin k → SignedLiteral n) → ℕ,
        f (countsMask clauseMask counts)
        ∂Measure.pi (fun _ : Fin k → SignedLiteral n =>
          poissonMeasure (r / Fintype.card (Fin k → SignedLiteral n))) := by
  classical
  let : MeasurableSpace (DeletionCandidate n) := ⊤
  let : MeasurableSingletonClass (DeletionCandidate n) := ⟨fun _ => trivial⟩
  rw [← markedMaskLaw_counts r (clauseMask (n := n) (k := k)) f,
    markedMaskLaw, poissonMixture_expect, candidateBlock_expect]
  apply integral_congr_ae
  filter_upwards [] with d
  rw [candidateStep_iterate]
  simp only [finiteMap, FiniteLaw.expect, Finset.sum_mul, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro cs _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 2
  ext x
  simp only [candidateResidual, clauseMask, Finset.mem_filter, Finset.mem_univ, true_and]

end FixedClauseThreshold.Computability

end OAI
