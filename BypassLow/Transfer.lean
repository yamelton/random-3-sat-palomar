module
public import Manuscript
import all Manuscript
@[expose] public section


/-! Common transfer of a quantitative bound to the literal gap, with both
equality cases, and of a moment comparison to the full paper statements. -/
open Filter MeasureTheory Set ThreeSat ThreeSat.Link ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace BypassKit

def Bound : Prop :=
  ∀ {E : Experiment}, E.prior = process.data.ν → E.Calibrated →
    E.difference process.rate rSP ≤ -(8/10^6)*Gap.distance E^2

variable {E : Experiment}

theorem value (bound : Bound) (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.value process.rate rSP ≤ -(8/10^6)*Gap.distance E^2 := by
  rw [Experiment.cancellation balanced hp]
  exact bound hp h

theorem equality (bound : Bound) (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.value process.rate rSP = 0 ↔
      (∀ᵐ p ∂E.law, X p = x p) ∨ (∀ᵐ p ∂E.law, X p = 0 ∨ X p = 1) := by
  rw [← E.blind_iff h,← E.hard_iff h]
  refine ⟨?_, Experiment.equality balanced hp h⟩
  intro he
  have hz : Gap.distance E ^ 2 = 0 := by
    have hu := value bound hp h
    linarith only [hu,he,sq_nonneg (Gap.distance E)]
  have hw : min E.explained E.hidden = 0 := sq_eq_zero_iff.mp hz
  rcases le_total E.explained E.hidden with hl|hl
  · exact Or.inl ((min_eq_left hl).symm.trans hw)
  exact Or.inr ((min_eq_right hl).symm.trans hw)

open Random3SAT

theorem gap_at (bound : Bound) (E : Experiment) (hp : E.prior = process.data.ν)
    (h : E.Calibrated) : GapAt rSP E.law := by
  have h₁ : explainedVariance E.law = E.explained := (E.explained_mean h).eq
  have h₂ : remainingVariance E.law = E.hidden := (E.hidden_mean h).eq
  rw [GapAt,site_failure_eq,clause_failure_eq,functional_eq,h₁,h₂]
  exact ⟨(E.site process.rate).gain_mean.integrable,E.clause.gain_mean.integrable,
    value bound hp h, equality bound hp h⟩

theorem information_gap (bound : Bound) : InformationGap := by
  intro r hr μ ν hm ht ρ hρ he hc
  have h := (Link.prediction_iff r).mp ((Random3SAT.prediction_iff r).mp hr)
  subst r
  rw [(iterates_iff Link.positive.le μ).mp hm] at ht
  have hn : ν = survey := tendsto_nhds_unique ht (Link.selection _ selected.1).1
  subst ν
  have hf : Integrable xGap ρ := by
    have hu : Integrable (fun t : Message => (1-t.val)⁻¹) (ρ.map Prod.fst) := by
      rw [he]
      exact cap.1
    exact hu.comp_measurable measurable_fst
  let E : Experiment := { law := ρ, prob := hρ, finite := hf }
  exact gap_at bound E he (E.martingale_calibrated hc)

end BypassKit

namespace BypassKit
open Random3SAT ThreeSat.Link

theorem paper (hc : ThreeSat.Info.MomentComparison process rSP) (hg : InformationGap) : Paper := by
  have hs : Hypotheses rSP survey := by
    refine ⟨selected.1,?_,cap.1,cap.2,(zero_iff positive.le _ cap.1).mpr score_zero,?_,?_⟩
    · rw [update_eq positive.le,fixed]
    · have hr : Direct.rate rSP = rate :=
        NNReal.eq (by rw [Direct.rate_eq positive.le,rate_eq])
      have hm : data.μ = Direct.signs survey (Direct.rate rSP) := by
        rw [hr, Direct.signs, Direct.warnings, pair_eq]
        rfl
      apply (Direct.stability_iff (A:=data) positive.le rfl hm).mpr
      rw [hr]
      exact stability
    · exact (Direct.information_iff (P:=process) rfl rate_eq).mpr
        (hc.information balanced)
  have ht := criterion rSP survey hs
  have cl := claim_of_threshold ((threshold_iff _).mp ht)
  have ch : Characterization := by
    intro r
    refine ⟨fun ⟨ν,h⟩ => criterion r ν h,fun h => ?_⟩
    have he := ((threshold_iff _).mp h).unique ((threshold_iff _).mp ht)
    exact he.symm ▸ ⟨survey,hs⟩
  refine ⟨cl,hg,ch,?_,Random3SAT.selection,global_of_claim cl Random3SAT.selection,?_⟩
  · intro r
    refine ⟨fun ⟨ν,h⟩ => general_criterion r ν h,fun h => ?_⟩
    obtain ⟨ν,hν⟩ := (ch r).mpr h
    exact ⟨ν,hν.general⟩
  intro r hr
  have hr' := (cl.2.1 r).mp hr
  obtain ⟨ν,hν⟩ := (ch r).mpr hr'
  have hv := general_variational r ν hν.general
  refine ⟨lt_of_le_of_lt (cl.2.2 r hr') (by norm_num),
    sampling_of_threshold hr', energy_of_threshold hr', hv, finite_of_variational hr' hv, ?_⟩
  have he := (ThreeSat.Link.prediction_iff r).mp ((Random3SAT.prediction_iff r).mp hr)
  subst r
  intro μ ξ hi hξ
  rw [(iterates_iff positive.le μ).mp hi] at hξ
  rw [tendsto_nhds_unique hξ (ThreeSat.Link.selection _ selected.1).1]
  exact hs

end BypassKit
