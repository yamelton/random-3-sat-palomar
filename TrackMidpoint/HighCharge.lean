module
public import ThreeSat.Curvature.Bounds
import all ThreeSat.Curvature.Bounds
@[expose] public section


/-! A sharper comparison in the final window. The loss of the
square-root test is controlled by the 2/3-power loss and one moment
of the calibrated residual. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace BypassHigh
open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Polarized ThreeSat.Coordinate ThreeSat.Analytic ThreeSat.Curvature

set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

private theorem residue_bound (p : Point) :
    1 - 2*pre p^(ζ-1/2) ≤ x p^64 := by
  let a := pre p^(ζ-1/2)
  have hn : 0 ≤ a := (Real.rpow_pos_of_pos (pre_ok p).1 _).le
  change 1-2*a ≤ _
  by_cases hh : a ≤ 1/2
  · have he : a^6 = pre p := by
      unfold a
      rw [← Real.rpow_mul_natCast (pre_ok p).1.le]
      norm_num [ζ]
    have ha := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn hh 5) hn
    have hc : 64*pre p ≤ 2*a := by
      rw [←he,pow_succ]
      linarith only [ha]
    have hb := one_add_mul_le_pow (a:=-pre p)
      (by linarith only [(pre_ok p).2]) 64
    rw [show 1+ -pre p = x p by unfold pre; ring] at hb
    norm_num at hb
    linarith only [hc,hb]
  exact le_trans (by linarith only [hh]) (pow_nonneg (xr p).1 64)

def residue (p : Point) := x p^64*((1+post p/pre p)/2)

private theorem loss_bound (p : Point) :
    charge (1/2) p ≤ 3*charge ζ p + residue p := by
  let a := pre p^(ζ-1/2)
  let t := post p/pre p
  let r := 1+(1/2)*(t-1)-t^((1:ℝ)/2)
  let s := 1+ζ*(t-1)-t^ζ
  let b := (1+t)/2
  have ha : 0 < a := Real.rpow_pos_of_pos (pre_ok p).1 _
  have ht : 0 ≤ t := div_nonneg (post_ok p).1 (pre_ok p).1.le
  have hr : r ≤ (3/2)*s := root_ratio ht
  have hb : 0 ≤ b := by unfold b; positivity
  have hx : 0 ≤ x p^64 := pow_nonneg (xr p).1 _
  have hs : 0 ≤ s := by
    have hc := charge_nn (q:=ζ) (by norm_num [ζ]) (by norm_num [ζ]) p
    rw [charge_norm] at hc
    exact nonneg_of_mul_nonneg_right hc ha
  rw [charge_norm,sub_self,Real.rpow_zero,one_mul,charge_norm]
  change r ≤ 3*(a*s)+x p^64*b
  by_cases hh : a ≤ 1/2
  · have hu : r ≤ b := by
      unfold r b
      linarith only [Real.rpow_nonneg ht ((1:ℝ)/2)]
    have hk : 1-2*a ≤ x p^64 := residue_bound p
    linarith only [mul_le_mul_of_nonneg_left hr ha.le,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-2*a by linarith only [hh]),
      mul_le_mul_of_nonneg_right hk hb]
  linarith only [hr,mul_nonneg (show 0 ≤ a-1/2 by linarith only [hh]) hs,mul_nonneg hx hb]

private theorem residue_mean {E : Experiment} (h : E.Calibrated) :
    Mean E.law residue (E.b 64) := by
  let f : Msg → ℝ := fun a => a.val^64*(1-a.val)⁻¹
  have hm : Measurable f := by unfold f; fun_prop
  have hi : Integrable (fun p : Point => f p.1) E.law := by
    refine E.finite.mono' (hm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖x p^64*xGap p‖ ≤ xGap p
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (xr p).1 _) (xg p).le)]
    exact mul_le_of_le_one_left (xg p).le (pow_le_one₀ (xr p).1 (xr p).2.le)
  refine ((E.b_mean 64).sub ((Coordinate.general h hm hi).div 2)).congr (fun p => ?_) (by simp)
  change x p^64 - (X p-x p)*(x p^64*(pre p)⁻¹)/2 =
    x p^64*((1+post p/pre p)/2)
  rw [show X p-x p = pre p-post p by unfold pre post; ring]
  have hx := (pre_ok p).1
  field_simp
  <;> ring

theorem charge_bound {E : Experiment} (h : E.Calibrated) :
    ∃ c ≤ shortfall E.warning + E.b 64 ^ 2, Mean E.warning.law (charge (1/2)) c := by
  have hx : E.warning.Calibrated := h.power 1
  have he := ((short_mean hx).scale 3).add (residue_mean hx)
  have hi : Integrable (Curvature.charge (1/2)) E.warning.law := by
    refine he.integrable.mono' (Measurable.aestronglyMeasurable
      (by unfold Curvature.charge loss rootWeight; fun_prop)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (charge_nn (by norm_num) (by norm_num) p)]
    exact loss_bound p
  refine ⟨_,((Mean.of_int hi).mono he loss_bound).trans ?_,Mean.of_int hi⟩
  rw [Experiment.warning,Experiment.power_b]
  norm_num
  <;> linarith

theorem charge_small {E : Experiment} {P : Process} (h : E.Calibrated)
    (_hp : E.prior = P.data.ν) (hp' : Curvature.Prior E)
    (hs : shortfall E.warning ≤ 58512/10^8) :
    ∃ c ≤ 65/100000, Mean E.warning.law (charge (1/2)) c := by
  obtain ⟨c,hc,hm⟩ := charge_bound h
  have hn := (E.b_mean 64).nonneg fun p => pow_nonneg (xr p).1 _
  have hb := pow_le_pow_left₀ hn (hp' 64 (by decide)) 2
  rw [show Curvature.B 64 = 6171048 by decide] at hb
  unfold Curvature.up at hb
  norm_num at hb
  exact ⟨c,by linarith only [hc,hs,hb],hm⟩

#print axioms charge_bound
#print axioms charge_small
end BypassHigh
