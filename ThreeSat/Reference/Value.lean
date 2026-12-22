module
public import ThreeSat.Reference.ScoreData
import all ThreeSat.Reference.ScoreData
public import ThreeSat.FixedLog.Average
import all ThreeSat.FixedLog.Average
public import ThreeSat.Reference.Certified
import all ThreeSat.Reference.Certified
@[expose] public section


/-! Certified values for the reference density. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability

theorem scalar_score {Q R : Rule} (ha : scorePass Q R) (hq : 0 < mass Q) (hr : 0 < mass R) :
    |FixedLog.approxV Q-2*center*FixedLog.approxC R| ≤ 22/10^23 := by
  simp only [scorePass,FixedLog.total_mass,decide_eq_true_eq] at ha
  have he : (10:ℝ)^23 *
      |10^20 * (mass R:ℝ) * FixedLog.site Q -
        2*426678429402444381061*(mass Q:ℝ)^2*FixedLog.clause R| ≤
      22 * 10^20 * (mass Q:ℝ)^2 * mass R * FixedLog.prec := by exact_mod_cast ha
  have hQ : (0:ℝ) < mass Q := by exact_mod_cast hq
  have hR : (0:ℝ) < mass R := by exact_mod_cast hr
  have hp := FixedLog.prec_real
  rw [show FixedLog.approxV Q-2*center*FixedLog.approxC R =
      (10^20 * (mass R:ℝ) * FixedLog.site Q -
        2*426678429402444381061*(mass Q:ℝ)^2*FixedLog.clause R) /
        (10^20 * (mass Q:ℝ)^2 * mass R * FixedLog.prec) by
          unfold FixedLog.approxV FixedLog.approxC center
          field_simp,abs_div,abs_of_pos (by positivity : 0 < 10^20 * (mass Q:ℝ)^2 * mass R * FixedLog.prec),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

variable {μ ν ω : Measure Msg} [IsProbabilityMeasure ν] [IsProbabilityMeasure ω]

theorem fine_accurate (hr : Realizes ν atoms) :
    Accurate (field ν) fine (3/10^27) := by
  intro g M hg hp
  have hh := field_bound (rate_eq nodes transfers) hr checked_marks plan_models hg hp
    fine_good.1 fine_pass
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  have he : (8:ℝ)*10^47 ≤ mass fine := by exact_mod_cast fine_mass
  rw [div_le_iff₀ (by linarith)]
  push_cast
  linarith

theorem coarse_accurate (hr : Realizes ν atoms) :
    Accurate (field ν) coarse (3/10^18) := by
  intro g M hg hp
  have hh := field_bound (rate_eq nodes transfers) hr checked_marks plan_models hg hp
    coarse_good.1 coarse_pass
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  have he : (8:ℝ)*10^47 ≤ mass coarse := by exact_mod_cast coarse_mass
  rw [div_le_iff₀ (by linarith)]
  push_cast
  linarith

theorem score_bound (h : Survey μ atoms)
    (hν : ∀ i, moment ν i = (moment μ i)^2) (hω : ∀ i, moment ω i = (moment μ i)^3)
    (hs : SmallLog (field ν)) :
    |site (field ν)-2*center*(∫ x : Msg, -log (1-(x:ℝ)) ∂ω)| ≤ 23/10^23 := by
  rw [h.triple hω (fun x => -log (1-x))]
  have hp : 0 < mass (three atoms) := by
    rw [three,two,mass_cross,mass_cross,h.total]
    exact mul_pos (mul_pos unit_pos unit_pos) unit_pos
  have hh : OnMsg (square*Reference.unit) (three atoms) := by
    rw [← unit_sq]
    exact on_cross (on_cross h.sites h.sites) h.sites
  have hv := site_error fine_good (fine_accurate (h.realizes hν)) (by norm_num) hs
  have hd := FixedLog.site_error fine_good
  have hc := FixedLog.clause_error hh hp
  have hb := scalar_score score_pass fine_good.1 hp
  unfold FixedLog.eps FixedLog.prec at hd hc
  unfold center at hb ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hd).1,
    (abs_le.mp hd).2,(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end ThreeSat.Reference
