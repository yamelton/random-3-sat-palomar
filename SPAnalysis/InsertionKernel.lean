module
public import SPAnalysis.GramLaws
import all SPAnalysis.GramLaws
public import SPAnalysis.GramOrder
import all SPAnalysis.GramOrder
public import SPAnalysis.ResponseVariation
import all SPAnalysis.ResponseVariation
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal

namespace SurveyPropagation.Fourier

private theorem site_swap (a b : Factor) : siteCost a b=siteCost b a := by
  unfold siteCost normalizer; congr 2; ring

private theorem site_delta (p : Message) (z : Pair) :
    delta p (fun a => siteCost a.1 a.2) z =
      logCost (scaled p (root z.1 z.2))+logCost (scaled p (root z.2 z.1)) := by
  have a := site_increment z.1 z.2 p
  have b := site_increment z.2 z.1 p
  rw [site_swap (SurveyPropagation.insert z.2 p) _,site_swap z.2 z.1] at b
  unfold delta
  change siteCost (SurveyPropagation.insert z.1 p) z.2+siteCost z.1 (SurveyPropagation.insert z.2 p)-2*siteCost z.1 z.2=_
  linarith only [a,b]

def rootDelta (r : ℕ) (p : Message) (z : Pair) : ℝ := delta p (Response.rootTest r) z

private theorem log_row (y : Message) (z : Pair) :
    HasSum (fun j : ℕ => (y:ℝ)^(j+1)*Response.rootTest (j+1) z/((j:ℝ)+1))
      (logCost (scaled y (root z.1 z.2))) := by
  let q := scaled y (root z.1 z.2)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg q.2.1).trans_lt q.2.2)
  simpa [q,logCost,scaled,Response.rootTest,mul_pow] using h

theorem single_series (y : Message) (z : Pair) :
    HasSum (fun j : ℕ => ((y:ℝ)^(j+1)/((j:ℝ)+1))*(Response.rootTest (j+1) z+Response.rootTest (j+1) z.swap))
      (delta y (fun a => siteCost a.1 a.2) z) := by
  rw [site_delta]
  apply ((log_row y z).add (log_row y z.swap)).congr_fun
  intro j; ring

private theorem double_series (p y : Message) (z : Pair) :
    HasSum (fun j : ℕ => ((y:ℝ)^(j+1)/((j:ℝ)+1))*(rootDelta (j+1) p z+rootDelta (j+1) p z.swap))
      (delta p (delta y (fun a => siteCost a.1 a.2)) z) := by
  apply (delta_sum (fun z => single_series y z) p z).congr_fun
  intro j
  rcases z with ⟨a,b⟩
  simp only [rootDelta,delta,Response.addMark,if_true,if_false,Bool.false_eq_true,Prod.swap_prod_mk]
  ring

theorem rootDelta_bound (r : ℕ) (p : Message) (z : Pair) : |rootDelta r p z| ≤ 2 := by
  have mem (a : Pair) : Response.rootTest r a ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (root a.1 a.2).2.1 _,pow_le_one₀ (root a.1 a.2).2.1 (root a.1 a.2).2.2.le⟩
  have a := mem (Response.addMark true z p)
  have b := mem (Response.addMark false z p)
  have c := mem z
  unfold rootDelta delta
  exact abs_le.mpr ⟨by linarith only [a.1,b.1,c.2],by linarith only [a.2,b.2,c.1]⟩

theorem rootDelta_meas (r : ℕ) : Measurable (fun v : Pair × Message => rootDelta r v.2 v.1) := by
  have markm (b : Bool) : Measurable (fun z : Pair × Message => Response.addMark b z.1 z.2) := by
    cases b <;> simp only [Response.addMark,Bool.false_eq_true,if_false,if_true] <;> unfold SurveyPropagation.insert <;> fun_prop
  have hm : Measurable (Response.rootTest r) := (measurable_subtype_coe.comp measurable_root).pow_const _
  exact ((hm.comp (markm true)).add (hm.comp (markm false))).sub (measurable_const.mul (hm.comp measurable_fst))

theorem rootDelta_int (μ : Measure Pair) [IsFiniteMeasure μ] (r : ℕ) (p : Message) :
    Integrable (rootDelta r p) μ :=
  (integrable_const (μ := μ) (2:ℝ)).mono'
    ((rootDelta_meas r).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ (rootDelta_bound r p))

def rowValue (ρ : ℝ≥0) (w : Law) (r : ℕ) (p : Message) : ℝ :=
  ∫ z, rootDelta r p z ∂(Response.pairLaw ρ w : Measure Pair)

theorem row_bound (ρ : ℝ≥0) (w : Law) (r : ℕ) (p : Message) : |rowValue ρ w r p| ≤ 2 := by
  simpa only [rowValue,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := (Response.pairLaw ρ w : Measure Pair))
      (f := rootDelta r p) (C := 2) (ae_of_all _ (rootDelta_bound r p))

theorem kernel_series (ρ : ℝ≥0) (w : Law) (p y : Message) :
    HasSum (fun j : ℕ => (2*rowValue ρ w (j+1) p/((j:ℝ)+1))*(y:ℝ)^(j+1)) (kernelValue ρ w p y) := by
  let μ := (Response.pairLaw ρ w : Measure Pair)
  let R (j : ℕ) (z : Pair) := rootDelta (j+1) p z
  let F (j : ℕ) (z : Pair) := ((y:ℝ)^(j+1)/((j:ℝ)+1))*(R j z+R j z.swap)
  let ν := (signLaw ρ w : Measure Factor)
  have ri (j : ℕ) : Integrable (R j) μ := rootDelta_int μ _ p
  have si (j : ℕ) : Integrable (fun z : Pair => R j z.swap) μ :=
    (show Integrable (R j) (ν.prod ν) from ri j).swap
  have fi (j : ℕ) : Integrable (F j) μ := ((ri j).add (si j)).const_mul _
  have norm (j : ℕ) (z : Pair) : ‖F j z‖ ≤ 4*(y:ℝ)^(j+1) := by
    have h0 : 0 ≤ (y:ℝ)^(j+1) := pow_nonneg y.2.1 _
    have h := (abs_add_le _ _).trans (add_le_add (rootDelta_bound (j+1) p z) (rootDelta_bound (j+1) p z.swap))
    dsimp only [F]; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg h0 (by positivity))]
    exact (mul_le_mul (div_le_self h0 (le_add_of_nonneg_left (Nat.cast_nonneg _))) h (abs_nonneg _) h0).trans_eq (by ring)
  have series := (summable_nat_add_iff 1).mpr (hasSum_geometric_of_lt_one y.2.1 y.2.2).summable
  have sn : Summable (fun j => ∫ z, ‖F j z‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (series.mul_left 4)
    intro j
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono (fi j).norm (integrable_const (μ := μ) _) (norm j)
  have hs := hasSum_integral_of_summable_integral_norm fi sn
  have vals (z : Pair) : (∑' j, F j z)=delta p (delta y (fun z => siteCost z.1 z.2)) z := (double_series p y z).tsum_eq
  simp_rw [vals] at hs
  apply hs.congr_fun
  intro j
  change _ = ∫ z, ((y:ℝ)^(j+1)/((j:ℝ)+1))*(R j z+R j z.swap) ∂μ
  rw [integral_const_mul,integral_add (ri j) (si j)]
  have symm : (∫ z, R j z.swap ∂μ)=(∫ z, R j z ∂μ) := integral_prod_swap (μ := ν) (ν := ν) (R j)
  rw [symm]
  change (2*(∫ z, R j z ∂μ)/_)*_ = _
  ring

end SurveyPropagation.Fourier
