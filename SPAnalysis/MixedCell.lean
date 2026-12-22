module
public import SPAnalysis.SpectralCell
import all SPAnalysis.SpectralCell
public import SPAnalysis.ScoreGain
import all SPAnalysis.ScoreGain
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace SurveyPropagation.Fourier

private theorem mark_int_all (w : Law) (n : ℕ) (t : ℝ) : Integrable (mark (node n t)) (w:Measure Message) := by
  refine (integrable_const (μ:=(w:Measure Message)) (1:ℝ)).mono' (show Measurable (mark (node n t)) by unfold mark; fun_prop).aestronglyMeasurable ?_
  exact ae_of_all _ fun p => norm_mode_le_one (z:=node n t) (show 0≤(n:ℝ)/2 by positivity)
    (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)

theorem damping_mix_upper (ρ : ℝ≥0) (u v : Law) (s : Icc (0:ℝ) 1) (n : ℕ) (t : ℝ) :
    damping ρ (mixedWarnings u v s) n t ≤ max (damping ρ u n t) (damping ρ v n t) := by
  let a := (∫ p, mark (node n t) p ∂(u:Measure Message)).re
  let b := (∫ p, mark (node n t) p ∂(v:Measure Message)).re
  have comb := mixedWarnings_integral u v s (fun p => (mark (node n t) p).re) (mark_int_all u n t).re (mark_int_all v n t).re
  have project (w : Law) : (∫ p, (mark (node n t) p).re ∂(w:Measure Message))=
      (∫ p, mark (node n t) p ∂(w:Measure Message)).re := integral_re (mark_int_all w n t)
  dsimp only at comb
  rw [project,project,project] at comb
  have upper : (1-(s:ℝ))*a+(s:ℝ)*b≤max a b := by
    linarith only [mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr s.2.2),
       mul_le_mul_of_nonneg_left (le_max_right a b) s.2.1]
  have one : (∫ p,mark (node n t) p ∂(mixedWarnings u v s:Measure Message)).re ≤ max a b := comb.le.trans upper
  rcases le_max_iff.mp one with h|h
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (by positivity : 0≤2*(ρ:ℝ)))).trans (le_max_left ..)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (by positivity : 0≤2*(ρ:ℝ)))).trans (le_max_right ..)

theorem resolvent_mixed_upper (ρ : ℝ≥0) (u v : Law) (s : Icc (0:ℝ) 1) (n : ℕ) (t : ℝ) {σ τ B : ℝ}
    (t0 : 0≤τ) (st : τ<σ) (hu : resolventFactor σ τ (damping ρ u n t)≤B)
    (hv : resolventFactor σ τ (damping ρ v n t)≤B) :
    resolventFactor σ τ (damping ρ (mixedWarnings u v s) n t)≤B := by
  rcases le_max_iff.mp (damping_mix_upper ρ u v s n t) with h|h
  · exact (SPA.Global.resolvent_mono t0 st h (damping_le_one ..)).trans hu
  · exact (SPA.Global.resolvent_mono t0 st h (damping_le_one ..)).trans hv

end SurveyPropagation.Fourier

