module
public import SPAnalysis.TrialIntegrals
import all SPAnalysis.TrialIntegrals
public import SPAnalysis.CheckedCis
import all SPAnalysis.CheckedCis
public import SPAnalysis.PhaseTable
import all SPAnalysis.PhaseTable
public import EndpointAudit.MarkGuards
import all EndpointAudit.MarkGuards
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
namespace SPA
set_option maxRecDepth 8000

def atomMark (p : I × I) : Mark :=
  ⟨p.2,sqrtI (sub one p.1),phases (cisUnit (overNat (logCost p.1) 16)) 1024⟩

theorem mark_array (l : Law) : makeMarks l=l.toArray.map atomMark := rfl

def markValue (n j : ℕ) (v : ℝ) :=
  (Real.sqrt (1-v))^n * Real.cos (((j:ℝ)/16)*(-Real.log (1-v)))

theorem mark_at_atom {p : I × I} {v w : ℝ} (hv : p.1.Contains v) (hw : p.2.Contains w)
    (okSite : markGuard p.1=true) :
    (atomMark p).weight.Contains w ∧ (atomMark p).root.Contains (Real.sqrt (1-v)) ∧
    ∀ j≤1024,(atomMark p).cosines[j]!.Contains (Real.cos (((j:ℝ)/16)*(-Real.log (1-v)))) := by
  obtain ⟨⟨logOK,sqOK⟩,phaseOK⟩ := Bool.and_eq_true_iff.mp okSite |>.imp_left Bool.and_eq_true_iff.mp
  have oo : one.Contains 1 := by simpa [one] using I.contains_whole 1
  have root := I.contains_sqrtI (I.contains_sub oo hv) sqOK
  have cost := contains_trial_log hv logOK
  have phase := cis_of_bound (I.contains_overNat cost (by decide : 0<16)) (of_decide_eq_true phaseOK)
  refine ⟨hw,root,?_⟩
  intro j hj
  have c := (phases_contains (base:=cisUnit (overNat (logCost p.1) 16)) phase 1024).2 j hj
  convert! c using 2; push_cast; ring

private theorem mark_value_exact (p : Message) (n j : ℕ) :
    (mark (node n ((j:ℝ)/16)) p).re=markValue n j (p:ℝ) := by
  have root : (Real.sqrt (1-(p:ℝ)))^n=Real.exp (((n:ℝ)/2)*Real.log (1-(p:ℝ))) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (sub_pos.mpr p.2.2),←Real.exp_nat_mul]
    congr 1; ring
  simp [mark,node,Complex.exp_re,Complex.mul_re,Complex.mul_im,markValue,root]

theorem finite_mark_average (r : Trial) (hr : TrialLaw.Valid r) (m : ℕ) (hm : 0< m) (n j : ℕ) :
    (∫ p,mark (node n ((j:ℝ)/16)) p ∂(productLaw m hm (TrialLaw.law r hr):Measure Message)).re =
      atomAverage (exactProducts (exactAtoms r) m) (markValue n j) := by
  let w := productLaw m hm (TrialLaw.law r hr)
  have integ : Integrable (mark (node n ((j:ℝ)/16))) (w:Measure Message) := by
    apply (integrable_const (μ:=(w:Measure Message)) (1:ℝ)).mono' (show Measurable _ by unfold mark; fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun p => norm_mode_le_one (z:=node n ((j:ℝ)/16)) (show 0≤(n:ℝ)/2 by positivity)
      (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)
  change RCLike.re (∫ p,mark (node n ((j:ℝ)/16)) p ∂(w:Measure Message))=_
  rw [←integral_re integ]
  change (∫ p,(mark (node n ((j:ℝ)/16)) p).re ∂(w:Measure Message))=_
  simp_rw [mark_value_exact]
  exact product_trial_expectation r hr m hm _

end SPA
