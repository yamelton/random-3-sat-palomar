module
public import TrackMidpoint.Grid21
import all TrackMidpoint.Grid21
public import ThreeSat.Curvature.Bounds
import all ThreeSat.Curvature.Bounds
@[expose] public section


/-! Conditional tangency for the penultimate window. Subtracting a
calibrated linear correction leaves a residual controlled by the 61st
warning moment. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace Bypass21
open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Polarized ThreeSat.Coordinate ThreeSat.Analytic ThreeSat.Curvature

set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

private theorem envelope {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    1+1/2*(t-1)-t^((1:ℝ)/2) ≤
      d*(1+ζ*(t-1)-t^ζ)+bump d+tangent d*(t-1) := by
  let q := t^((1:ℝ)/6)
  have hn : 0 ≤ q := Real.rpow_nonneg ht _
  have h₃ : q^3 = t^((1:ℝ)/2) := by unfold q; rw [← Real.rpow_mul_natCast ht]; norm_num
  have h₄ : q^4 = t^ζ := by unfold q ζ; rw [← Real.rpow_mul_natCast ht]; norm_num
  have h₆ : q^6 = t := by unfold q; rw [← Real.rpow_mul_natCast ht]; norm_num
  rw [←h₃,←h₄,←h₆]
  unfold ζ bump tangent
  have hp : 0 ≤ q^3*(2*d*q-3)^2*(d*q+3)/27 :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hn _) (sq_nonneg _))
      (add_nonneg (mul_nonneg hd hn) (by norm_num))) (by norm_num)
  linarith only [hp]

private def correction (a : Msg) :=
  tangent (cap ((1-a.val)^(ζ-1/2)))*(1-a.val)⁻¹

private theorem correction_mean {E : Experiment} (h : E.Calibrated) :
    Mean E.law (fun p => (X p-x p)*correction p.1) 0 := by
  have hm : Measurable correction := by unfold correction tangent cap; fun_prop
  refine Coordinate.general h hm (E.finite.mono' (hm.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => ?_))
  change ‖tangent (cap (pre p^(ζ-1/2)))*xGap p‖ ≤ xGap p
  rw [norm_mul,Real.norm_of_nonneg (xg p).le,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (xg p).le (tangent_bound (Real.rpow_nonneg (pre_ok p).1.le _))

private theorem loss_bound (p : Point) :
    Curvature.charge (1/2) p ≤
      43/20*Curvature.charge ζ p+x p^61-(X p-x p)*correction p.1 := by
  let a := pre p^(ζ-1/2)
  let d := cap a
  let t := post p/pre p
  let s := 1+ζ*(t-1)-t^ζ
  have hx := (pre_ok p).1
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have ht : 0 ≤ t := div_nonneg (post_ok p).1 hx.le
  have he : a^6 = pre p := by
    unfold a
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num [ζ]
  have hs : 0 ≤ s := by
    have hc := charge_nn (q:=ζ) (by norm_num [ζ]) (by norm_num [ζ]) p
    rw [charge_norm] at hc
    exact nonneg_of_mul_nonneg_right hc ha
  have hu : d*s ≤ 43/20*a*s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs
  have hg : bump d ≤ x p^61 := by
    have h := grid_bound ha.le (show a^6 ≤ 1 by rw [he]; exact (pre_ok p).2)
    rw [he,show 1-pre p = x p by unfold pre; ring] at h
    exact h
  have hc : tangent d*(t-1) = -((X p-x p)*correction p.1) := by
    change tangent d*(post p/pre p-1) = -((X p-x p)*(tangent d*(pre p)⁻¹))
    rw [show X p-x p=pre p-post p by unfold pre post; ring]
    field_simp
    ring
  have hr : 1+1/2*(t-1)-t^((1:ℝ)/2) ≤ d*s+bump d+tangent d*(t-1) :=
    envelope ht (cap_nonneg ha.le)
  rw [hc] at hr
  rw [charge_norm,sub_self,Real.rpow_zero,one_mul,charge_norm]
  change 1+1/2*(t-1)-t^((1:ℝ)/2) ≤ 43/20*(a*s)+x p^61-(X p-x p)*correction p.1
  linarith only [hr,hu,hg]

theorem charge_bound {E : Experiment} (h : E.Calibrated) :
    ∃ c ≤ 43/20*(shortfall E.warning/3)+E.b 61 ^ 2,
      Mean E.warning.law (Curvature.charge (1/2)) c := by
  have hx : E.warning.Calibrated := h.power 1
  have he := (((short_mean hx).scale (43/20)).add (E.warning.b_mean 61)).sub (correction_mean hx)
  have hi : Integrable (Curvature.charge (1/2)) E.warning.law := by
    refine he.integrable.mono' (Measurable.aestronglyMeasurable
      (by unfold Curvature.charge loss rootWeight; fun_prop)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (charge_nn (by norm_num) (by norm_num) p)]
    exact loss_bound p
  refine ⟨_,((Mean.of_int hi).mono he loss_bound).trans ?_,Mean.of_int hi⟩
  rw [sub_zero,Experiment.warning,Experiment.power_b]
  <;> exact le_rfl

theorem charge_small {E : Experiment} {P : Process} (h : E.Calibrated)
    (_hp : E.prior = P.data.ν) (hp' : Curvature.Prior E)
    (hs : shortfall E.warning ≤ 98512/10^8) :
    ∃ c ≤ 75/100000, Mean E.warning.law (Curvature.charge (1/2)) c := by
  obtain ⟨c,hc,hm⟩ := charge_bound h
  have hn := (E.b_mean 61).nonneg fun p => pow_nonneg (xr p).1 _
  have hb := pow_le_pow_left₀ hn (hp' 61 (by decide)) 2
  rw [show Curvature.B 61 = 6576879 by decide] at hb
  unfold Curvature.up at hb
  norm_num at hb
  exact ⟨c,by linarith only [hc,hs,hb],hm⟩

#print axioms charge_bound
#print axioms charge_small
end Bypass21
