module
/- Adapted from OpenAI's openai/math (Apache-2.0). Changes for Lean 4.24 and
   the selection of lemmas used here are documented in OAI/PORT.md. -/
public import OAI.Probability.DilutedSpin.FiniteLaw
import all OAI.Probability.DilutedSpin.FiniteLaw
@[expose] public section


namespace OAI

namespace FixedClauseThreshold.Computability

open DilutedSpinGlass MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem uniformFiniteLaw_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    (FiniteLaw.uniform : FiniteLaw (∀ i, A i)) =
      FiniteLaw.pi (fun i => (FiniteLaw.uniform : FiniteLaw (A i))) := by
  apply FiniteLaw.weights_ext
  intro x
  simp [FiniteLaw.uniform, FiniteLaw.pi, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_inv_distrib]

end FixedClauseThreshold.Computability
end OAI
