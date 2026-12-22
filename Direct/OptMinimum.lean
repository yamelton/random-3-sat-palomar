module
public import Direct.OptDescent
import all Direct.OptDescent
public import Direct.Variational
import all Direct.Variational
@[expose] public section


/-! A variational minimum in the weak topology satisfies the survey
equation. At the threshold every nonzero balanced trial is such a minimum. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


variable {ν ξ : Survey} {c : ℝ}

def path (ν ξ : Survey) (t : ℝ) : Survey :=
  if ht : t ∈ Icc (0:ℝ) 1 then mix ν ξ ht else ν

theorem path_limit (ν ξ : Survey) : Tendsto (path ν ξ) (𝓝[>] 0) (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let L (μ : Survey) := ∫ x, f x ∂(μ : Measure Message)
  have he : Continuous (fun t : ℝ => (1-t)*L ν + t*L ξ) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (1-t)*L ν + t*L ξ) (𝓝[>] 0) (𝓝 (L ν)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (he.tendsto 0))
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t h
  have h' := Ioo_subset_Icc_self h
  simp only [path, mix, L]
  erw [dif_pos h']
  change _ = ∫ x, f x ∂(ENNReal.ofReal (1-t) • (ν : Measure Message) +
    ENNReal.ofReal t • (ξ : Measure Message))
  rw [integral_add_measure ((f.integrable (ν : Measure Message)).smul_measure ENNReal.ofReal_ne_top)
    ((f.integrable (ξ : Measure Message)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h'.2), ENNReal.toReal_ofReal h'.1,
    smul_eq_mul, smul_eq_mul]

theorem close_descent (hc : 0 < c) (hν : Admissible ν)
    (h : ν ≠ update c ν) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Admissible (path ν (update c ν) t) ∧
      trialScore c (path ν (update c ν) t) < trialScore c ν := by
  have hpos := discrepancy_pos hν (update_finite hc.le hν.2) h
  filter_upwards [descent hc hν hpos] with t ht
  obtain ⟨ht,h₁,h₂⟩ := ht
  simp only [path,dif_pos ht]
  exact ⟨h₁,by simpa using h₂⟩

end Random3SAT.Optimal

namespace Random3SAT
open Optimal

variable {ν : Survey} {c : ℝ}

theorem stationary_of_local_min (hc : 0 < c) (hν : Admissible ν)
    (hm : IsLocalMinOn (trialScore c) {μ : Survey | Admissible μ} ν) :
    (sides c ν).map output = (ν : Measure Message) := by
  suffices ν = update c ν from congrArg (fun μ : Survey => (μ : Measure Message)) this.symm
  by_contra hn
  have ha : ∀ᶠ μ in 𝓝 ν, Admissible μ → trialScore c ν ≤ trialScore c μ :=
    eventually_nhdsWithin_iff.mp hm
  obtain ⟨t,⟨had,he⟩,hl⟩ := ((close_descent hc hν hn).and
    ((path_limit ν (update c ν)).eventually ha)).exists
  exact he.not_ge (hl had)

theorem stationary_of_optimum (hc : 0 < c) (hν : Admissible ν)
    (hm : ∀ μ : Survey, Admissible μ → trialScore c ν ≤ trialScore c μ) :
    (sides c ν).map output = (ν : Measure Message) :=
  stationary_of_local_min hc hν
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hm))

theorem stationary_at_threshold (hc : Threshold c) (hν : Admissible ν)
    (h : trialScore c ν = 0) : (sides c ν).map output = (ν : Measure Message) := by
  apply stationary_of_optimum hc.1 hν
  intro μ hμ
  have hh := quantitative_score (ν:=μ) hc (right_mem_Icc.mpr hc.1.le) hμ.2
  rw [h]
  simpa only [div_self hc.1.ne',Real.sqrt_one,sub_self,mul_zero,zero_mul] using hh

end Random3SAT
