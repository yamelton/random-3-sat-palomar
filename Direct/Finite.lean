module
public import Direct.RationalComplete
import all Direct.RationalComplete
@[expose] public section


/-! An exact arithmetic description of the upper Dedekind cut of the
threshold. Soundness uses only finite interpolation. Completeness uses
one law attaining zero at the threshold. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

open ThreeSat.Upper (moments row response signMoment gapMoment signedChoose Trial)
open OAI.FixedClauseThreshold (limitingCenter)
open Random3SAT.Direct

open RationalTest

variable {R : ℝ} {ν : Survey} {c : ℚ}

theorem rational_upper (hR : Threshold R) {w : Certificate} (h : check c w = true) :
    R < (c:ℝ) := by
  rw [((threshold_iff R).mp hR).unique ThreeSat.limit_isThreshold]
  exact sound h

theorem finite_of_variational (hR : Threshold R) (hv : Variational R) : FiniteTests R := by
  intro d
  constructor
  · intro hd
    have hc := hR.1.trans hd
    have hn := mt ((hv.1 d hc).2).mp hd.not_ge
    push_neg at hn
    obtain ⟨μ,hμ,hneg⟩ := hn
    exact RationalTest.complete (by exact_mod_cast hc) hμ.2 hneg
  rintro ⟨w, hw⟩
  exact rational_upper hR hw

theorem finite_of_zero (hR : Threshold R) (ha : Admissible ν)
    (hz : trialScore R ν = 0) : FiniteTests R :=
  finite_of_variational hR (variational_of_zero hR ha hz)

end Random3SAT
