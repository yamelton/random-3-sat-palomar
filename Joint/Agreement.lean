module
public import Joint.Statement
import all Joint.Statement
public import Joint.PublicAudit
import all Joint.PublicAudit
@[expose] public section


/-! Equivalence of the input and intensity formulations, including
the distributions of the Poisson products and every individual moment. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval Topology ENNReal
noncomputable section

namespace Random3SAT.Published
open Unified.Quotient Joint.PublicAudit
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem intensities :
    range intensity = {ω | ∃ w : Intensity, w.val ≠ 0 ∧ ω = w.val} := by
  rw [← domain]
  ext ω
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.rate,x.positive,x.law,x.finiteLog,rfl⟩
  rintro ⟨c,hc,ν,hν,rfl⟩
  exact ⟨⟨c,hc,ν,hν⟩,rfl⟩

theorem representation (x : Input) :
    ∃ w : Intensity, w.val ≠ 0 ∧ intensity x = w.val :=
  by
    have hx : intensity x ∈ range intensity := mem_range_self x
    rw [intensities] at hx
    exact hx

theorem mass (x : Input) : intensity x univ = ENNReal.ofReal x.rate := by
  change (ENNReal.ofReal x.rate • (x.law : Measure Mark).map includeMark) univ = _
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply includeMark_meas MeasurableSet.univ]
  simp

variable {x : Input} {w : Intensity}

theorem products (h : intensity x = w.val) : productLaw x = Joint.listLaw w := by
  have hc : Joint.countMean w = x.rate.toNNReal := by
    rw [Joint.countMean,← h,mass]
    rfl
  have hm : Joint.markLaw w = (x.law : Measure Mark).map includeMark := by
    rw [Joint.markLaw,← h,mass]
    change (ENNReal.ofReal x.rate)⁻¹ • (ENNReal.ofReal x.rate • _) = _
    rw [smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr x.positive).ne'
      ENNReal.ofReal_ne_top,one_smul]
    rfl
  rw [Joint.listLaw,hc,hm,ThreeSat.Tree.mix_input_map _ _ includeMark_meas Joint.absence_meas]
  rfl

theorem moments (h : intensity x = w.val) (j : ℕ) :
    moment x j = ∫ p, (p:ℝ)^j ∂w.val := by
  rw [← h]
  change _ = ∫ p, (p:ℝ)^j ∂(ENNReal.ofReal x.rate • (x.law : Measure Mark).map includeMark)
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal x.positive.le,
    integral_map includeMark_meas.aemeasurable (by fun_prop)]
  rfl

theorem terms (h : intensity x = w.val) :
    term x = fun i : ℕ => (∫ p, (p:ℝ)^(i+1) ∂w.val) ^ ((3:ℝ)/2) / (i+1:ℝ) := by
  funext i
  rw [term,moments h]

theorem site (h : intensity x = w.val) : S x = Joint.S w := by
  rw [S,products h]
  rfl

theorem quotient (hw : w.val ≠ 0) (h : intensity x = w.val) : R x = Joint.R3 w := by
  rw [R,B,terms h,site h,(Joint.poisson_formula hw).2]

theorem positive (x : Input) :
    IsProbabilityMeasure (productLaw x) ∧
    (∀ᵐ p ∂(productLaw x).prod (productLaw x), 0 < (p.1:ℝ) + p.2 - (p.1:ℝ)*p.2) ∧
    Integrable (fun p : I × I => Real.log ((p.1:ℝ) + p.2 - (p.1:ℝ)*p.2))
      ((productLaw x).prod (productLaw x)) ∧
    0 < S x ∧ Summable (term x) ∧ 0 < B x ∧ 0 < R x := by
  obtain ⟨w,hw,h⟩ := representation x
  have hs : 0 < S x := (site h).symm ▸ (Joint.poisson_formula hw).1
  have hb : 0 < B x := by rw [B,terms h]; exact (Joint.series hw).2
  rw [products h]
  haveI := Joint.marks_prob hw
  refine ⟨ThreeSat.Tree.mix_prob _ _ Joint.absence_meas,site_positive hw,Joint.site_integral hw,
    hs,?_,hb,?_⟩
  · rw [terms h]; exact (Joint.series hw).1
  · unfold R
    positivity

end Random3SAT.Published

