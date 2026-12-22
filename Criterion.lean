module
public import ThreeSat.Signed
import all ThreeSat.Signed
public import Direct.Lower
import all Direct.Lower
public import Direct.Finite
import all Direct.Finite
@[expose] public section


/-! A purely analytical sufficient condition. No numerical evaluation,
survey selection theorem or hypothesis about other densities is needed.
See Criterion/General.lean and Criterion/Statement.lean for the statements in mathlib terms. -/

namespace Random3SAT

theorem general_criterion : GeneralCriterion := by
  rintro r ν ⟨hr,hf,hi,hu,hz,hs,hc⟩
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have ha : Admissible ν := ⟨lt_trans (by norm_num) hs.1.1,hz.2.1⟩
  have h : r = OAI.FixedClauseThreshold.limitingCenter 3 := le_antisymm
    (Direct.general_lower hr hf hi hu hz hs hc)
    (Direct.upper_of_trial hr₀ ha (Direct.trial_zero hz).le)
  rw [threshold_iff,h]
  exact ThreeSat.limit_isThreshold

theorem general_variational (r : ℝ) (ν : Survey) (h : GeneralHypotheses r ν) :
    Variational r := by
  have ht := general_criterion r ν h
  obtain ⟨-, -, -, -, hz, hs, -⟩ := h
  exact variational_of_zero ht (ν:=ν) ⟨lt_trans (by norm_num) hs.1.1,hz.2.1⟩ (Direct.trial_zero hz)

theorem general_tests (r : ℝ) (ν : Survey) (h : GeneralHypotheses r ν) : FiniteTests r :=
  finite_of_variational (general_criterion r ν h) (general_variational r ν h)

theorem criterion : Criterion := fun r ν h => general_criterion r ν h.general

end Random3SAT
