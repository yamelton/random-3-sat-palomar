module
public import Stationarity.Laws
import all Stationarity.Laws
@[expose] public section


/-!
The posterior variational problem over all calibrated Borel laws with
fixed structural prior. The hypotheses here are the bridge to a concrete
Poisson experiment. The analytically substantive hypotheses are easy to
locate: the segment formulas, preservation of calibration, and the prior's
inverse moment. No continuity of the update or score is assumed.
-/

open Filter MeasureTheory Set Topology
noncomputable section
namespace Stationarity

structure Experiment (ρ : ProbabilityMeasure UnitI) (d : ℕ) (r : ℝ)
    (score : Law → ℝ) (T : Law → Law) : Prop where
  hd : 1 ≤ d
  hr : 0 < r
  below : ∀ᵐ x : UnitI ∂(ρ : Measure UnitI), (x:ℝ) < 1
  integrable : Integrable (fun x : UnitI => (1-(x:ℝ))⁻¹) (ρ : Measure UnitI)
  preserves : ∀ Q ∈ admissible ρ, T Q ∈ admissible ρ
  segments : ∀ Q ∈ admissible ρ, ∀ R ∈ admissible ρ,
    Nonempty (Segment d r Q R (T Q) (score R - score Q))

namespace Experiment
variable {ρ : ProbabilityMeasure UnitI} {d : ℕ} {r : ℝ} {score : Law → ℝ} {T : Law → Law}
    (E : Experiment ρ d r score T)
include E

theorem variation_summable {Q R : Law} (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    Summable (variation d r Q R) := by
  have hs := envelope_summable hQ E.below E.integrable
  exact Summable.of_norm_bounded (hs.mul_left (r*(d+1:ℝ)+r*d))
    (variation_bound E.hd E.hr hQ hR)

theorem score_bound {Q R : Law} (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    ‖score R - score Q‖ ≤ ∑' i, variation d r Q R i := by
  obtain ⟨P⟩ := E.segments Q hQ R hR
  obtain ⟨P'⟩ := E.segments R hR Q hQ
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  constructor
  · have h := score_difference P' E.hr (E.variation_summable hR hQ)
    rwa [neg_sub, variation_symm] at h
  · simpa only [neg_sub] using score_difference P E.hr (E.variation_summable hQ hR)

theorem continuous_score : ContinuousOn score (admissible ρ) := by
  intro Q hQ
  have h := variation_cont E.hd E.hr hQ
    (envelope_summable hQ E.below E.integrable) Q hQ
  rw [ContinuousWithinAt] at h ⊢
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun R hR => E.score_bound hQ hR) ?_
  have he : (∑' i, variation d r Q Q i) = 0 := by simp [variation]
  rwa [he] at h

/-- Lemma 6.1. A full update gives strict improvement whenever the
calibrated prior-posterior probability measure changes. -/
theorem full_update {Q : Law} (hQ : Q ∈ admissible ρ) (hne : T Q ≠ Q) :
    score Q < score (T Q) := by
  have hT := E.preserves Q hQ
  obtain ⟨P⟩ := E.segments Q hQ (T Q) hT
  exact sub_pos.mp (P.comp.strictly_improves E.hd E.hr momentWeight_pos
    (fun i => (moment_unit Q i).1) (fun i => (moment_unit (T Q) i).1)
    P.spectral.nonneg (fun eq => hne (moment_ext hT hQ eq)))

theorem maximizing_fixed {Q : Law} (hQ : Q ∈ admissible ρ)
    (hmax : ∀ R ∈ admissible ρ, score R ≤ score Q) : T Q = Q :=
  by_contra fun hne => not_le_of_gt (E.full_update hQ hne) (hmax _ (E.preserves Q hQ))

theorem maximum_attained :
    ∃ Q ∈ admissible ρ, T Q = Q ∧ ∀ R ∈ admissible ρ, score R ≤ score Q := by
  obtain ⟨Q,hQ,hmax⟩ := exists_admissible_max ρ score E.continuous_score
  exact ⟨Q,hQ,E.maximizing_fixed hQ hmax,hmax⟩

/-- If all stationary competitors have nonpositive score and only the
specified equality cases, the statement extends to the entire class. -/
theorem stationary_suffices (endpoint : Law → Prop)
    (hs : ∀ Q ∈ admissible ρ, T Q = Q → score Q ≤ 0 ∧ (score Q = 0 → endpoint Q)) :
    ∀ Q ∈ admissible ρ, score Q ≤ 0 ∧ (score Q = 0 → endpoint Q) := by
  obtain ⟨R,hR,ht,hm⟩ := E.maximum_attained
  have hb (Q) (hQ : Q ∈ admissible ρ) := (hm Q hQ).trans (hs R hR ht).1
  intro Q hQ
  refine ⟨hb Q hQ, fun hz => ?_⟩
  have hu := E.maximizing_fixed hQ (fun X hX => (hb X hX).trans_eq hz.symm)
  exact (hs Q hQ hu).2 hz

end Experiment
end Stationarity

