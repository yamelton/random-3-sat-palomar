module
public import SPAnalysis.SpectralCell
import all SPAnalysis.SpectralCell
public import SPAnalysis.FeatureCellAverages
import all SPAnalysis.FeatureCellAverages
public import SPAnalysis.CoefficientMeasure
import all SPAnalysis.CoefficientMeasure
@[expose] public section


noncomputable section
open MeasureTheory Set Filter SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal Topology BigOperators
namespace SPA.Global

private theorem damp_cont (ρ : ℝ≥0) (w : SurveyPropagation.Law) (n : ℕ) :
    Continuous (damping ρ w n) := by
  have cont : Continuous (fun t : ℝ => ∫ p,mark (node n t) p ∂(w:Measure Message)) := by
    apply continuous_iff_continuousAt.mpr; intro a
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun t => (show Measurable (mark (node n t)) by unfold mark; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun p => norm_mode_le_one (z:=node n t)
        (show 0≤(n:ℝ)/2 by positivity) (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)
    · exact integrable_const 1
    · exact ae_of_all _ fun p => (Complex.continuous_exp.comp ((continuous_node n).mul
        (continuous_const (y:=(Real.log (1-(p:ℝ)):ℂ))))).continuousAt
  exact Real.continuous_exp.comp (continuous_const.mul ((Complex.continuous_re.comp cont).sub continuous_const))

private def reg (n : ℕ) (t : ℝ) := if n=0 then 2*density 2 t else density n t
private theorem reg_cont (n : ℕ) : Continuous (reg n) := by
  by_cases h : n=0
  · simpa only [reg,h,if_true] using! continuous_const.mul (density_continuous 2 (by decide))
  · change Continuous (fun t => if n=0 then 2*density 2 t else density n t)
    simpa only [if_neg h] using density_continuous n (Nat.pos_of_ne_zero h)
private theorem reg_val (n : ℕ) {t : ℝ} (tp : 0<t) : reg n t=gramWeight n t := by
  by_cases h : n=0
  · simp only [reg,gramWeight,h,if_true]; rw [mul_comm (t^2),recurrence0 t tp.ne']
  · simp only [reg,gramWeight,if_neg h]

/-- Cauchy--Schwarz on one checker cell, including the removable singularity
of the zero-mode density at the origin. -/
theorem weighted_quadratic_cell {d : ℕ} (ρ : ℝ≥0) (w : SurveyPropagation.Law) (n : ℕ)
    {l r s σ τ c : ℝ} (l0 : 0≤l) (width : r-l=1/(mesh:ℝ)) (t0 : 0≤τ) (st : τ<σ)
    (poly : Fin d → ℝ → ℝ) (continuous_poly : ∀ i, Continuous (poly i)) (v : Fin d → ℝ)
    (c0 : 0≤c) (point : ∀ t ∈ Ioc l r,c*(mesh:ℝ)≤(s-resolventFactor σ τ (damping ρ w n t))*gramWeight n t) :
    c*(∑ i,v i*((∫ t in l..r,poly i t)/(r-l)))^2 ≤
      ∫ t in l..r,(s-resolventFactor σ τ (damping ρ w n t))*gramWeight n t*(∑ i,v i*poly i t)^2 := by
  let weight (t : ℝ) := (s-resolventFactor σ τ (damping ρ w n t))*reg n t
  have cw : Continuous weight := by
    have dp := damp_cont ρ w n
    have den (t : ℝ) : σ-τ*damping ρ w n t≠0 := ne_of_gt (by linarith only [mul_le_of_le_one_right t0 (damping_le_one ρ w n t),st])
    exact (continuous_const.sub ((continuous_const.mul dp).div (continuous_const.sub (continuous_const.mul dp)) den)).mul (reg_cont n)
  have m0 : (0:ℝ)< mesh := by norm_num [mesh]
  have lr : l<r := by linarith only [width,one_div_pos.mpr m0]
  have lower : Ioc l r ⊆ {t | c*(mesh:ℝ)≤weight t} := by
    intro t ht; change c*(mesh:ℝ)≤(s-resolventFactor σ τ (damping ρ w n t))*reg n t
    rw [reg_val n (l0.trans_lt ht.1)]; exact point t ht
  have cb := closure_minimal lower (isClosed_le continuous_const cw)
  rw [closure_Ioc lr.ne] at cb
  have chk := gram_cell lr (mul_nonneg c0 m0.le) weight poly v cw continuous_poly (fun t ht => cb ht)
  have factor : c*(mesh:ℝ)*(r-l)=c := by rw [width]; field_simp [m0.ne']
  change c*(mesh:ℝ)*(r-l)*_≤_ at chk
  rw [factor] at chk
  refine chk.trans_eq (intervalIntegral.integral_congr_ae ?_)
  exact ae_of_all _ fun t ht => by
    rw [uIoc_of_le lr.le] at ht
    simp only [weight,reg_val n (l0.trans_lt ht.1)]

/-- The scalar coefficient retained on one frequency cell gives a lower
bound on its true weighted Gram quadratic form, for all test vectors. -/
theorem checked_quadratic_cell {d : ℕ} (ρ : ℝ≥0) (w : SurveyPropagation.Law) (n : ℕ)
    {l r s σ τ : ℝ} (l0 : 0≤l) (width : r-l=1/(mesh:ℝ)) (t0 : 0≤τ) (st : τ<σ)
    (poly : Fin d → ℝ → ℝ) (continuous_poly : ∀ i, Continuous (poly i)) (v : Fin d → ℝ)
    {sn f left right decay : I} (hs : sn.Contains s) (hf : ok f=true)
    (hl : left.Contains l) (hr : right.Contains r) (he : decay.Contains (Real.exp (-Real.pi*r)))
    (pw : pos (cellWeightBox n right left decay)=true)
    (atMode : ∀ t ∈ Ioc l r, resolventFactor σ τ (damping ρ w n t)≤ s)
    (atCell : ∀ t ∈ Ioc l r, resolventFactor σ τ (damping ρ w n t)≤f.upper) :
    let bound := overNat (mul (sub sn f) (ThreeBox.lowerPt (cellWeightBox n right left decay))) mesh
    max 0 bound.lower*(∑ i,v i*((∫ t in l..r,poly i t)/(r-l)))^2 ≤
      ∫ t in l..r,(s-resolventFactor σ τ (damping ρ w n t))*gramWeight n t*(∑ i,v i*poly i t)^2 := by
  let wt := cellWeightBox n right left decay
  let bound := overNat (mul (sub sn f) (ThreeBox.lowerPt wt)) mesh
  let c := max 0 bound.lower
  obtain ⟨good,poslo⟩ := Bool.and_eq_true_iff.mp pw
  change ok wt=true at good
  change decide (0<wt.lo)=true at poslo
  have point : (ThreeBox.lowerPt wt).Contains wt.lower := by simp [ThreeBox.lowerPt,good,I.Contains,I.lower,I.upper]
  have wp : 0<wt.lower := div_pos (by exact_mod_cast of_decide_eq_true poslo) I.unit_pos
  have m0 : (0:ℝ)< mesh := by norm_num [mesh]
  apply weighted_quadratic_cell ρ w n l0 width t0 st poly continuous_poly v (le_max_left 0 bound.lower)
  intro t ht
  have dw := checked_cell_weight n l0 ht.1.le (l0.trans_lt ht.1) ht.2 hl hr he good
  exact (le_div_iff₀ m0).mp (correction_lower_bound hs hf point wp dw (atCell t ht) (atMode t ht))

end SPA.Global

