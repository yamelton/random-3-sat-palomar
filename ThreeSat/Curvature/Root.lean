module
public import ThreeSat.Curvature.Height
import all ThreeSat.Curvature.Height
@[expose] public section


/-! A rational endpoint estimate. The small-prior tail is paid for
using the second inverse moment of a pair of surveys. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

def cutoff (a : Msg) := if 1-a.val ≤ 1/729 then (1-a.val)⁻¹ else 0
def avoid (p : Point) := (X p-x p)*cutoff p.1

theorem avoid_mean {E : Experiment} (h : E.Calibrated) :
    Mean E.law avoid 0 := by
  have hm : Measurable cutoff := by
    unfold cutoff
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop
  refine Coordinate.general h hm (E.finite.mono' (hm.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => ?_))
  change ‖cutoff p.1‖ ≤ xGap p
  unfold cutoff
  split
  · exact (Real.norm_of_nonneg (xg p).le).le
  simp only [norm_zero]; exact (xg _).le

theorem root_loss (p : Point) :
    charge (1/2) p ≤ 9/2*charge ζ p+xGap p^2/729^2-avoid p/2 := by
  have hn := charge_nn (q:=ζ) (by norm_num [ζ]) (by norm_num [ζ]) p
  have hx := (pre_ok p).1
  have ht := div_nonneg (post_ok p).1 hx.le
  rw [charge_norm,sub_self,Real.rpow_zero,one_mul]
  have hw : avoid p = (pre p-post p)*(if pre p ≤ 1/729 then (pre p)⁻¹ else 0) := by
    rw [show pre p-post p=X p-x p by unfold post pre; ring]; rfl
  rw [hw]
  split
  next h =>
    have hh : 729 ≤ xGap p := by
      change 729 ≤ (pre p)⁻¹
      rw [← one_div,le_div_iff₀ hx]; linarith only [h]
    have hh' : 1 ≤ xGap p^2/729^2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 729^2)]
      simpa only [one_mul] using pow_le_pow_left₀ (by norm_num) hh 2
    have hu : (pre p-post p)*(pre p)⁻¹=1-post p/pre p := by
      field_simp
    rw [hu]
    linarith only [hh',hn,Real.rpow_nonneg ht ((1:ℝ)/2)]
  next h =>
    have hp : 1/3 ≤ pre p^(ζ-1/2) := by
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/729) (le_of_not_ge h)
        (by norm_num [ζ] : 0 ≤ ζ-1/2)
      apply le_trans _ hh
      rw [show (1/729:ℝ)=(1/3:ℝ)^(6:ℕ) by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/3),ζ]
      norm_num
    have hv : 0 ≤ 1+ζ*(post p/pre p-1)-(post p/pre p)^ζ := by
      rw [charge_norm] at hn
      exact nonneg_of_mul_nonneg_right hn (Real.rpow_pos_of_pos hx _)
    rw [charge_norm]
    linarith only [root_ratio ht,mul_le_mul_of_nonneg_right hp hv,
      div_nonneg (sq_nonneg (xGap p)) (by norm_num : (0:ℝ) ≤ 729^2)]

theorem charge_small {E : Experiment} {P : Process} (h : E.Calibrated)
    (hp : E.prior = P.data.ν) (hs : shortfall E.warning ≤ 4/10000) :
    ∃ c ≤ 65/100000, Mean E.warning.law (charge (1/2)) c := by
  obtain ⟨b,hb,hm⟩ := square_inverse E
  have hx : E.warning.Calibrated := h.power 1
  have he := ((((short_mean hx).scale (9/2)).add (hm.div (729^2))).sub ((avoid_mean hx).div 2))
  have hi : Integrable (charge (1/2)) E.warning.law := by
    refine he.integrable.mono' (Measurable.aestronglyMeasurable
      (by unfold charge loss rootWeight; fun_prop)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (charge_nn (by norm_num) (by norm_num) p)]
    exact root_loss p
  refine ⟨_,((Mean.of_int hi).mono he root_loss).trans ?_,Mean.of_int hi⟩
  have hh := pow_le_pow_left₀ (zero_le_one.trans (Coordinate.inv_pos E)) (Coordinate.inverse hp) 2
  linarith only [hs,hb,hh]

end ThreeSat.Curvature

