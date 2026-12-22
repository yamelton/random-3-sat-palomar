module
public import ThreeSat.Blind.Norm
import all ThreeSat.Blind.Norm
public import ThreeSat.Extremum.Maximum
import all ThreeSat.Extremum.Maximum
@[expose] public section


/-! No nonconstant calibrated stationary experiment lies
arbitrarily close to the uninformative one. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


variable {E Ω : Experiment} {P : Process} {r : ℝ}

theorem warning_positive (he : 0 < E.explained) :
    0 < E.warning.explained := by
  rw [Experiment.explained,Experiment.warning_c,Experiment.warning,Experiment.power_b]
  have hb : 0 ≤ E.b 2 := (E.b_mean _).nonneg fun _ => sq_nonneg _
  rw [Experiment.explained] at he
  norm_num
  nlinarith only [he,hb]

theorem exclude (P : Process) [P.data.Bounds] (hu : 2*(P.rate:ℝ) ≤ β) :
    ∃ δ > 0, ∀ (E : Experiment) (he : E.prior = P.data.ν) (h : E.Calibrated),
      (Extremum.next h he).c = E.c → E.explained ≤ δ → E.Blind := by
  by_cases hx : ∃ A : Experiment, A.prior = P.data.ν
  · obtain ⟨A,hA⟩ := hx
    obtain ⟨δ,hδ,ha⟩ := average_bound hA
    refine ⟨δ,hδ,?_⟩
    intro E he h hf hs
    obtain ⟨Ω,ho⟩ := trace_exists (diag_cal E.warning) (h.power 1) (diag_prior _) P.rate
    obtain ⟨K,hK,hk,hm⟩ := norm_exists (h.power 1)
    have hw : K ≤ β*(78/1000)*K := by
      apply hm
      intro t p ht hp
      obtain ⟨f,d,hd,hd',hg⟩ := ha he h ho hs ht hp
      apply (step_bound h he hf ho hK hk ht hp hd' hg).trans
      have hh := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.rate.2)).trans
          (mul_le_mul_of_nonneg_right hu (by norm_num)))
        (mul_nonneg hK (weight_pos ht p).le)
      convert hh using 1 <;> ring!
    have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
    have hc := hk hz hz
    rw [inc_zero] at hc
    have hk0 : K = 0 := by unfold β at hw; linarith only [hw,hK]
    rw [hk0,zero_mul] at hc
    exact le_antisymm (le_of_not_gt fun h' => (warning_positive h').not_ge hc)
      (E.explained_nonneg h)
  exact ⟨1,zero_lt_one,fun E he => False.elim (hx ⟨E,he⟩)⟩

/-- Only stationary experiments separated from both extremal laws
can have a positive excess. -/
theorem witnesses [P.data.Bounds] (hr : (P.rate:ℝ) = 3*r/2) (hpos : 0 < (P.rate:ℝ))
    (hu : 2*(P.rate:ℝ) ≤ β) (hb : Balanced P r) :
    ∃ δ > 0, ¬ MomentComparison P r →
      ∃ (E : Experiment) (hp : E.prior = P.data.ν) (h : E.Calibrated),
        Maximum P r E ∧ (Extremum.next h hp).c = E.c ∧ 1/10^8 < E.hidden ∧
        δ < E.explained ∧ 0 < E.difference P.rate r := by
  obtain ⟨δ,hδ,h⟩ := exclude P hu
  refine ⟨δ,hδ,?_⟩
  intro hn
  unfold MomentComparison at hn
  push_neg at hn
  obtain ⟨D,hd,d,hv⟩ := hn
  rw [← Experiment.difference_eq] at hv
  obtain ⟨E,he,e,hm⟩ := attain d hd hr
  have hh := stationary e he hr hpos hm
  have hw := hv.trans_le (hm D hd d)
  refine ⟨E,he,e,hm,hh,?_,?_,hw⟩
  · exact lt_of_not_ge fun hl => hw.not_ge ((polar e he hu hr hl).trans
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (cost_nn E)) (by norm_num)))
  · apply lt_of_not_ge
    intro hl
    have hz := (h E he e hh hl).equality e P.rate r
    rw [← Experiment.cancellation hb he] at hw
    exact hw.ne hz.symm

end ThreeSat.Blind
