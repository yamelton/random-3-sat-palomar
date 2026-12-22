module
public import Direct.OptContinuity
import all Direct.OptContinuity
public import Manuscript.First
import all Manuscript.First
@[expose] public section


/-! At the first zero every admissible trial that attains the zero
is stationary. Unrestricted trial zeros continue at all larger densities.
This last assertion concerns trial laws alone. -/
open MeasureTheory Set Filter
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT
open Direct Optimal

variable {c d : ℝ} {ν : Survey}

/-- Any negative witness can be diluted to a nontrivial zero at the same density. -/
theorem trial_zero_of_nonpos (hc : 0 < c) (ha : Admissible ν)
    (hn : trialScore c ν ≤ 0) : TrialZero c := by
  let f (t : ℝ) := 2*c*t^3*clauseCost ν - siteCost (c*t^2) ν
  let a := min (1/2) (4/(9*c))
  have ha₀ : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have he : a*(9*c) ≤ 4 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hb : (3*(c*a^2)/2)^2 < 2*c*a^3 := by
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ c*a^3 by positivity)
    linarith only [hh,show 0 < c*a^3 by positivity]
  have h₀ : 0 < f a := by
    have h := (site_of_clause ha.2 (c*a^2)).2
    rw [rate_eq (by positivity)] at h
    exact sub_pos.mpr (h.trans_lt (mul_lt_mul_of_pos_right hb ha.cost_pos))
  have h₁ : f 1 ≤ 0 := by simpa only [f,one_pow,mul_one] using! hn
  have H : ContinuousOn f (Icc a 1) := by
    have hm : MapsTo (fun t => c*t^2) (Icc a 1) (Icc 0 c) := by
      intro t ht
      exact ⟨by dsimp only; positivity,
        mul_le_of_le_one_right hc.le (pow_le_one₀ (ha₀.le.trans ht.1) ht.2)⟩
    exact ContinuousOn.sub (f:=fun t => 2*c*t^3*clauseCost ν) (by fun_prop)
      ((site_continuous hc.le ha.2).comp (by fun_prop) hm)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' ha₁ H (show (0:ℝ) ∈ _ from ⟨h₁,h₀.le⟩)
  have ht₀ := ha₀.trans_le ht.1
  have ht₁ : t ∈ Icc (0:ℝ) 1 := ⟨ht₀.le,ht.2⟩
  let μ := dilute ν ht₁
  have hμ : Admissible μ := dilute_admissible ht₁ ht₀ ha
  have hcost : clauseCost μ = t^3*clauseCost ν :=
    (clause_series μ hμ.2).unique (dilute_clause_sum ν ht₁ ha.2)
  have hsite : siteCost c μ = siteCost (c*t^2) ν :=
    (site_sum μ hc.le (site_of_clause hμ.2 c).1).unique
      (dilute_site_sum ν ht₁ (by positivity : 0 ≤ c*t^2) (site_of_clause ha.2 _).1 rfl)
  refine ⟨hc,μ,hμ,?_⟩
  rw [trialScore,hcost,hsite,← mul_assoc]
  exact ht'

theorem TrialZero.upward (h : TrialZero c) (hd : c ≤ d) : TrialZero d := by
  obtain ⟨hc,ν,ha,hz⟩ := h
  obtain ⟨μ,hμ,e⟩ := attain hc hd ha hz
  have hp := hc.trans_le hd
  have hs : 1 ≤ Real.sqrt (d/c) := by
    simpa using Real.sqrt_le_sqrt ((one_le_div hc).mpr hd)
  apply trial_zero_of_nonpos hp hμ
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs)) hμ.cost_pos.le

theorem trial_set_of_first (h : IsLeast {d | TrialZero d} c) :
    {d | TrialZero d} = Ici c :=
  Set.ext (fun _ => ⟨fun hd => h.2 hd, fun hd => TrialZero.upward h.1 hd⟩)

theorem stationary_at_first (h : IsLeast {d | TrialZero d} c)
    (hν : Admissible ν) (hz : trialScore c ν = 0) :
    (sides c ν).map output = (ν : Measure Message) := by
  have hc : TrialZero c := h.1
  apply stationary_of_optimum hc.1 hν
  intro μ ha
  rw [hz]
  by_contra! hneg
  obtain ⟨d,hd,he⟩ := earlier_zero hc.1 ha hneg
  exact hd.2.not_ge (h.2 (show TrialZero d from ⟨hd.1,μ,ha,he⟩))

theorem trial_set_of_claim (h : Claim) (s : Selection) (ht : Threshold c) :
    {d | TrialZero d} = Ici c :=
  trial_set_of_first (((global_of_claim h s c).2.2).mp ht)

theorem optimality : Optimality :=
  ⟨fun _ hc _ hν => stationary_of_local_min hc hν,
   fun _ ht _ hν => stationary_at_threshold ht hν,
   fun _ h => ⟨trial_set_of_first h,fun _ ha => stationary_at_first h ha⟩⟩

end Random3SAT
