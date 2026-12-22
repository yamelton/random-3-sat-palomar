module
public import Direct.Attainment
import all Direct.Attainment
public import ThreeSat.Signed
import all ThreeSat.Signed
public import ThreeSat.Sequences
import all ThreeSat.Sequences
@[expose] public section


/-! Characterize the threshold by testing arbitrary laws.
A balanced input at the threshold supplies all counterexamples above it. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

open ThreeSat.Upper (moments row response signMoment gapMoment)
open OAI.FixedClauseThreshold (limitingCenter)

open Direct

variable {c R : ℝ} {ν : Survey}

theorem Admissible.cost_pos (hν : Admissible ν) : 0 < clauseCost ν :=
  Direct.cost_pos ν hν.2 hν.1

theorem upper_from_score (hc : 0 < c) (hν : Admissible ν) (h : trialScore c ν ≤ 0)
    (hR : Threshold R) : R ≤ c := by
  rw [((threshold_iff R).mp hR).unique ThreeSat.limit_isThreshold]
  exact upper_of_trial hc hν h

theorem quantitative_score (hR : Threshold R) (hc : c ∈ Icc (0:ℝ) R)
    (hi : Integrable clauseLog (Measure.pi (fun _ : Fin 3 => (ν : Measure Message)))) :
    2*c*(1-Real.sqrt (c/R))*clauseCost ν ≤ trialScore c ν := by
  rw [((threshold_iff R).mp hR).unique ThreeSat.limit_isThreshold] at hc ⊢
  exact trial_bound hc hi (site_of_clause hi c).1

theorem variational_of_zero (hR : Threshold R) (ha : Admissible ν)
    (hz : trialScore R ν = 0) : Variational R := by
  have hp := hR.1
  have wit (d : ℝ) (hd : R ≤ d) := attain hp hd ha hz
  have bad (d : ℝ) (hd : R < d) :
      ∃ μ : Survey, Admissible μ ∧ trialScore d μ < 0 := by
    obtain ⟨μ,hμ,e⟩ := wit d hd.le
    have hu : 1 < Real.sqrt (d/R) := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) ((one_lt_div hp).mpr hd)
      rwa [Real.sqrt_one] at h
    refine ⟨μ, hμ, e.trans_lt ?_⟩
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (by norm_num) (hp.trans hd)) (sub_neg.mpr hu)) hμ.cost_pos
  refine ⟨?_,⟨⟨hp,ν,ha,hz⟩,?_⟩,?_,wit⟩
  · intro d hd
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h
      by_contra! hle
      rcases hle.eq_or_lt with he|hlt
      · subst d
        exact (h ν ha).ne' (hz)
      obtain ⟨μ,hμ,hn⟩ := bad d hlt
      exact (h μ hμ).not_ge hn.le
    · intro hlt μ hμ
      exact lt_of_not_ge fun hn => hlt.not_ge (upper_from_score hd hμ hn hR)
    · intro h
      by_contra! hlt
      obtain ⟨μ,hμ,hn⟩ := bad d hlt
      exact hn.not_ge (h μ hμ)
    intro hle μ hμ
    have hu := quantitative_score hR ⟨hd.le,hle⟩ hμ.2
    exact le_trans (mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (fraction ⟨hd.le,hle⟩ hp).1.2)) hμ.cost_pos.le) hu
  · rintro d ⟨hd,μ,hμ,hz'⟩
    exact upper_from_score hd hμ hz'.le hR
  · intro d hd μ hμ
    exact quantitative_score hR hd hμ.2

end Random3SAT
