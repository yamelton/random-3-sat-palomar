module
public import SurveyLink.Polarized
import all SurveyLink.Polarized
public import ThreeSat.Info.Variances
import all ThreeSat.Info.Variances
@[expose] public section


/-! The two nonnegative terms in the information gap. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Gap

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Link

variable {E : Experiment}

def distance (E : Experiment) := min E.explained E.hidden

theorem distance_nonneg (h : E.Calibrated) : 0 ≤ distance E :=
  le_min (E.explained_nonneg h) (E.hidden_nonneg h)

theorem moments (hp : E.prior = process.data.ν) :
    428/1000 ≤ E.b 1 ∧ E.b 1 ≤ 429395728/10^9 ∧ 266963950/10^9 ≤ E.b 2 := by
  unfold Experiment.b
  rw [hp]
  exact ⟨mean_bounds.1.le, (first_two survey_mem).1.2, (first_two survey_mem).2.1⟩

theorem small (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    8/10^6 * distance E ^ 2 ≤ 54/10^9 := by
  obtain ⟨_,hu,hl⟩ := moments hp
  have ha : distance E ≤ E.explained := min_le_left _ _
  have hb : distance E ≤ E.hidden := min_le_right _ _
  have hd : distance E ≤ 82/1000 := by linarith only [ha,hb,E.total,hu,hl]
  have he := pow_le_pow_left₀ (distance_nonneg h) hd 2
  linarith only [he]

end ThreeSat.Gap
