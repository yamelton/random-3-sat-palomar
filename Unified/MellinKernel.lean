module
public import Unified.MellinSynthesis
import all Unified.MellinSynthesis
@[expose] public section


/-! Reduction of the positive spectral representation for all count pairs to
Mellin inversion at one deterministic background. Even square integrability
of the signed coefficient then follows from the count-zero identity. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause
variable {Q R : Law} {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ}

namespace Spectrum
variable (S : Spectrum)

/-- Local inversion, *after* taking the signed second difference.
There is no requirement that the unsymmetrized transform be integrable. -/
def Inverts (d : ℕ) (Q R : Law) : Prop :=
  ∀ z, Safe z → two d Q R z = ∫ x,
    diff (kick d Q) (kick d R) (diff (kick d Q) (kick d R) (S.w x)) z ∂S.μ

def weight (d : ℕ) (Q R : Law) (x : S.Ω) := (S.value d R x - S.value d Q x)^2

theorem inversion (hp : PriorSurvival Q) (hr : PriorSurvival R) (H : S.Inverts d Q R)
    (z : Pair) (hz : Safe z) : two d Q R z = S.synth (S.weight d Q R) z := by
  rw [H z hz]
  exact integral_congr_ae (Eventually.of_forall fun x => (S.band x).double d hp hr z)

theorem weight_integrable (hd : 1 ≤ d) (F : PriorFixed ρ d r) (hQ : Q ∈ admissible ρ)
    (hR : R ∈ admissible ρ) (H : S.Inverts d Q R) : Integrable (S.weight d Q R) S.μ := by
  by_cases e : Q = R
  · subst R
    have e0 : S.weight d Q Q = 0 := by funext x; simp [weight]
    rw [e0]
    exact integrable_zero _ _ _
  have hp := priorSurvival_of_admissible hQ F.below F.integrable
  have hr := priorSurvival_of_admissible hR F.below F.integrable
  have h := origin_strict hd F hQ hR e
  rw [two_formula d hp hr] at h
  change 0 < two d Q R 0 at h
  rw [S.inversion hp hr H 0 safe_zero] at h
  simp only [synth,w,wave_zero,one_mul] at h
  exact Integrable.of_integral_ne_zero h.ne'

def kernel (hd : 1 ≤ d) (F : PriorFixed ρ d r) (hQ : Q ∈ admissible ρ)
    (hR : R ∈ admissible ρ) (H : S.Inverts d Q R) : Kernel (actual d Q R) := by
  have hp := priorSurvival_of_admissible hQ F.below F.integrable
  have hr := priorSurvival_of_admissible hR F.below F.integrable
  have hi := S.weight_integrable hd F hQ hR H
  refine ⟨S.Ω,S.μ,S.value d Q,S.value d R,S.vm d Q,S.vm d R,
    Eventually.of_forall fun x => (S.band x).bound d hp hQ.2,
    Eventually.of_forall fun x => (S.band x).bound d hr hR.2,hi,fun i j => ?_⟩
  rw [two_formula d hp hr]
  exact S.average d hp hQ.2 hr hR.2 hi _ (S.inversion hp hr H) i j

def LocalInversion (ρ : ProbabilityMeasure UnitI) (d : ℕ) :=
  ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ, S.Inverts d Q R

def tree (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (H : S.LocalInversion ρ d) : TreeData ρ d r :=
  actualTree hd hr F fun Q hQ R hR => S.kernel hd F hQ hR (H Q hQ R hR)

theorem improvement (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (H : S.LocalInversion ρ d) (hQ : Q ∈ admissible ρ) (hne : treeUpdate d r Q ≠ Q) :
    poissonScore d r Q < poissonScore d r (treeUpdate d r Q) :=
  (S.tree hd hr F H).improvement hQ hne

theorem maximum (hd : 1 ≤ d) (hr : 0 < r) (F : PriorFixed ρ d r)
    (H : S.LocalInversion ρ d) :
    ∃ Q ∈ admissible ρ, treeUpdate d r Q = Q ∧
      ∀ R ∈ admissible ρ, poissonScore d r R ≤ poissonScore d r Q :=
  (S.tree hd hr F H).maximum
end Spectrum
end Stationarity.PoissonMix
