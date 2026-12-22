module
public import Manuscript.Statement
import all Manuscript.Statement
public import Direct.Variational
import all Direct.Variational
@[expose] public section


/-! No earlier balance at a nonzero limiting law, stationary law,
or arbitrary trial law. All three minima are attained by the same law. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Random3SAT

theorem IterationZero.trial {r : ℝ} (h : IterationZero r) : TrialZero r := by
  obtain ⟨hr,μ,ν,_,_,hp,hz⟩ := h
  exact ⟨hr,ν,⟨hp,hz.2.1⟩,Direct.trial_zero hz⟩

theorem StationaryZero.trial {r : ℝ} (h : StationaryZero r) : TrialZero r := by
  obtain ⟨hr,ν,_,hp,hz⟩ := h
  exact ⟨hr,ν,⟨hp,hz.2.1⟩,Direct.trial_zero hz⟩

theorem Prediction.zeros (s : Selection) {r : ℝ} (h : Prediction r) :
    IterationZero r ∧ StationaryZero r := by
  obtain ⟨hr,μ,ν,hi,ht,hz⟩ := h
  obtain ⟨ξ,⟨⟨τ,hτ,hl⟩,hf,_,hp⟩,_⟩ := s r hr
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have he : μ = τ := by
    funext j
    induction j with
    | zero => exact Subtype.ext (hi.1.trans hτ.1.symm)
    | succ j ih => exact Subtype.ext ((hi.2 j).trans (by rw [ih]; exact (hτ.2 j).symm))
  subst τ
  have e := tendsto_nhds_unique ht hl
  subst ξ
  exact ⟨⟨hr₀,μ,ν,hi,ht,hp,hz⟩,⟨hr₀,ν,hf,hp,hz⟩⟩

theorem least_of_class (h : Claim) (P : ℝ → Prop)
    (att : ∀ r, Prediction r → P r) (sub : ∀ r, P r → TrialZero r) (r : ℝ) :
    Threshold r ↔ IsLeast {d | P d} r := by
  have forward (c : ℝ) (hc : Threshold c) : IsLeast {d | P d} c := by
    refine ⟨att c ((h.2.1 c).mpr hc), ?_⟩
    intro d hd
    obtain ⟨hd₀,ν,ha,hz⟩ := sub d hd
    exact upper_from_score hd₀ ha hz.le hc
  refine ⟨forward r, fun hl => ?_⟩
  obtain ⟨c,hc,_⟩ := h.1
  have ht := (h.2.1 c).mp hc
  rw [hl.unique (forward c ht)]
  exact ht

theorem global_of_claim (h : Claim) (s : Selection) : GlobalZeros := by
  intro r
  exact ⟨least_of_class h _ (fun _ hp => (hp.zeros s).1) (fun _ hz => hz.trial) r,
    least_of_class h _ (fun _ hp => (hp.zeros s).2) (fun _ hz => hz.trial) r,
    least_of_class h _ (fun _ hp => (hp.zeros s).1.trial) (fun _ hz => hz) r⟩

end Random3SAT
