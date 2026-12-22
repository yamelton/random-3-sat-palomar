module
public import Unified.ConcreteSiteModes
import all Unified.ConcreteSiteModes
@[expose] public section


/-! The compensated Fourier identity for the site cost in Section 2.
On every mode integrate 1 minus the real part of the character. This
nonnegative choice also absorbs the log 2 constant from the zero mode. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal
open Stationarity.PoissonMix.Inversion
open scoped ComplexConjugate

def boundary : Measure Point := weighted 0 (freq 1) poleWeight
instance : SFinite boundary := by unfold boundary; infer_instance

def interior : Measure Point := Measure.sum fun k : ℕ =>
  ENNReal.ofReal (1 / ((k:ℝ)+1)) • tag (k+1) (freq k)

instance : IsFiniteMeasure interior := by
  constructor
  rw [interior, Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun k => freq k univ) ?_)
    (freq_total.trans_lt ENNReal.one_lt_top)
  intro k
  rw [Measure.smul_apply,tag,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,smul_eq_mul]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
    (div_le_one_of_le₀ (by simp) (by positivity)))

def spectralMeasure := boundary + interior
instance : SFinite spectralMeasure := by unfold spectralMeasure; infer_instance

variable {z : Square} (ha : 0 < (z.1:ℝ)) (hb : 0 < (z.2:ℝ))
include ha hb

theorem char_zero (s : ℝ) : character z (0,s) = phase (gap z.1 z.2) s := by
  have e : degree (0,s) = ↑(0:ℝ) + ↑s * Complex.I := by simp [degree]
  rw [character,e,atom_common ha hb]
  simp

theorem pole_deficit (s : ℝ) :
    poleWeight s * deficit z (0,s) = (twice (gap z.1 z.2) s).re := by
  rw [deficit, char_zero ha hb,twice,mul_pow,Complex.I_sq,mul_neg_one,div_neg,
    ← Complex.ofReal_pow,Complex.neg_re,Complex.div_ofReal_re]
  simp [Complex.sub_re,poleWeight]
  ring

theorem boundary_int :
    Integrable (deficit z) boundary ∧
    (∫ i, deficit z i ∂boundary) = shape (gap z.1 z.2) := by
  have hw : Measurable poleWeight := by unfold poleWeight; fun_prop
  have hn (s : ℝ) : 0 ≤ poleWeight s := by unfold poleWeight; positivity
  have ht : ∀ᵐ s ∂freq 1, ENNReal.ofReal (poleWeight s) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hm := (deficit_m z).aestronglyMeasurable
    (μ := boundary)
  obtain ⟨hi,he⟩ := twice_sum (gap z.1 z.2)
  have hr : (∫ s, (twice (gap z.1 z.2) s).re ∂freq 1) = shape (gap z.1 z.2) :=
    (integral_re hi).trans (congrArg Complex.re he)
  have e (s : ℝ) : (ENNReal.ofReal (poleWeight s)).toReal • deficit z (0,s) =
      (twice (gap z.1 z.2) s).re := by
    rw [ENNReal.toReal_ofReal (hn s),smul_eq_mul,pole_deficit ha hb]
  unfold boundary weighted tag at hm ⊢
  rw [integrable_map_measure hm (by fun_prop),integral_map (by fun_prop) hm,
    integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal ht,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal ht]
  simp only [Function.comp_apply,e]
  exact ⟨hi.re,hr⟩

theorem char_pos (k : ℕ) :
    (∫ s, character z (k+1,s) ∂freq k) =
      ↑(((z.1:ℝ)*z.2/(z.1+z.2:ℝ))^(k+1)) := by
  have t := freq_char k (gap z.1 z.2)
  rw [charFun_apply_real,phi_gap ha hb] at t
  have e (s : ℝ) : degree (k+1,s) = exponentA k s := by
    simp [degree,exponentA]
  simp_rw [character,e,post_phase ha hb,phase]
  rw [integral_const_mul,t,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← mul_pow,← mul_div_assoc,← sq,mid_sq ha hb]

theorem interior_piece (k : ℕ) :
    (∫ i, deficit z i ∂tag (k+1) (freq k)) =
      (1/2:ℝ)^(k+1) - ((z.1:ℝ)*z.2/(z.1+z.2:ℝ))^(k+1) := by
  have hm : Measurable (fun s => character z (k+1,s)) :=
    char_joint.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (fun s => character z (k+1,s)) (freq k) :=
    (integrable_const 1).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => char_bound ha hb _)
  have hr : (∫ s, (character z (k+1,s)).re ∂freq k) =
      ((z.1:ℝ)*z.2/(z.1+z.2:ℝ))^(k+1) :=
    (integral_re hi).trans (congrArg Complex.re (char_pos ha hb k))
  rw [tag,integral_map (by fun_prop) (deficit_m z).aestronglyMeasurable]
  unfold deficit
  have hi' : Integrable (fun s => (character z (k+1,s)).re) (freq k) := hi.re
  rw [integral_sub (integrable_const _) hi',hr,integral_const,smul_eq_mul,
    mul_one,freq_mass]

theorem interior_int :
    Integrable (deficit z) interior ∧ (∫ i, deficit z i ∂interior) =
      Real.log 2 + Real.log (1 - (z.1:ℝ)*z.2/(z.1+z.2:ℝ)) := by
  have hi : Integrable (deficit z) interior := by
    apply (integrable_const 2).mono' (deficit_m z).aestronglyMeasurable
    refine Eventually.of_forall fun i => ?_
    rw [Real.norm_of_nonneg (deficit_nn ha hb i),deficit]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans (char_bound ha hb i))).1]
  refine ⟨hi,?_⟩
  have hr := ratio_lt (a:=z.1) (b:=z.2) ⟨ha,z.1.2.2⟩ ⟨hb,z.2.2.2⟩
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one
    ((abs_of_nonneg (div_nonneg (mul_nonneg ha.le hb.le) (add_nonneg ha.le hb.le))).trans_lt hr)
  have ht := Real.hasSum_pow_div_log_of_abs_lt_one (show |(1/2:ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num,Real.log_inv,neg_neg] at ht
  unfold interior at *
  rw [integral_sum_measure hi,← sub_neg_eq_add,← (ht.sub hs).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,interior_piece ha hb]
  ring

def averageLoss (z : Square) := (loss z.swap + loss z) / 2

theorem scalar :
    Integrable (deficit z) spectralMeasure ∧
    (∫ i, deficit z i ∂spectralMeasure) = averageLoss z - Batch.cost z := by
  obtain ⟨hl,el⟩ := boundary_int ha hb
  obtain ⟨hh,eh⟩ := interior_int ha hb
  refine ⟨hl.add_measure hh,?_⟩
  have hp := sub_pos.mpr (ratio_lt (a:=z.1) (b:=z.2) ⟨ha,z.1.2.2⟩ ⟨hb,z.2.2.2⟩)
  have he : Z (flipPair z) = ((z.1:ℝ)+z.2)*(1-(z.1:ℝ)*z.2/(z.1+z.2:ℝ)) := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (add_pos ha hb).ne']
    simp only [Z,flipPair,flipUnit]
    ring
  rw [spectralMeasure,integral_add_measure hl hh,el,eh,shape_gap ha hb,
    Batch.cost,he,Real.log_mul (add_pos ha hb).ne' hp.ne']
  simp only [averageLoss,loss,Prod.snd_swap]
  ring

end Unified.ConcreteSite
