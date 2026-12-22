module
public import Direct.General
import all Direct.General
@[expose] public section


/-! Build the planting process directly from the given survey. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

variable {r : ℝ} {ν : Survey}

theorem general_lower (hr : r ∈ Icc (420/100 : ℝ) (428/100))
    (hf : (sides r ν).map output = (ν : Measure Message))
    (hi : Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (ν : Measure Message))
    (hu : (∫ x, (1-(x:ℝ))⁻¹ ∂(ν : Measure Message)) ≤ 14/3)
    (hz : Zero r ν) (hs : GeneralStability r ν) (hc : Information r ν) :
    r ≤ OAI.FixedClauseThreshold.limitingCenter 3 := by
  have hr₀ : 0 ≤ r := le_trans (by norm_num) hr.1
  have h₁ : 63/10 ≤ (rate r:ℝ) := by rw [rate_eq hr₀]; linarith only [hr.1]
  have h₂ : (rate r:ℝ) ≤ 7 := by rw [rate_eq hr₀]; linarith only [hr.2]
  have hm : 428/1000 < moment ν 1 := by rw [mean_eq]; exact hs.1.1
  let A : ThreeSat.Stability.Data := {
    μ := signs ν (rate r)
    ν := (ν : Measure Message)
    fixed := hf
    finite := hi
    inv := hu }
  let P : ThreeSat.Tree.Process := {
    data := A
    rate := rate r
    upper := h₂
    stable := flexible (ν:=ν) (A:=A) hr₀ rfl rfl hs
    field_mean := signs_le h₁ hm
    signs := by
      change mix (rate r) (((ν : Measure Message).prod (ν : Measure Message)).map strength)
        signOutput = _
      rw [pair_measure]
      rfl }
  have he : (P.rate:ℝ) = 3*r/2 := rate_eq hr₀
  have hb : ThreeSat.Info.Balanced P r := balance_of_zero rfl rfl hz
  exact ThreeSat.Criterion.lower h₁ he hb ((information_iff (P:=P) (ν:=ν) rfl he).mp hc)

theorem lower (hr : r ∈ Icc (420/100 : ℝ) (428/100))
    (hf : (sides r ν).map output = (ν : Measure Message))
    (hi : Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (ν : Measure Message))
    (hu : (∫ x, (1-(x:ℝ))⁻¹ ∂(ν : Measure Message)) ≤ 14/3)
    (hz : Zero r ν) (hs : Stability r ν) (hc : Information r ν) :
    r ≤ OAI.FixedClauseThreshold.limitingCenter 3 :=
  general_lower hr hf hi hu hz hs.general hc

end Random3SAT.Direct
