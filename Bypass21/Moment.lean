module
public import Bypass21.Bound
import all Bypass21.Bound
@[expose] public section


/-! Convert a certified rational majorant into a bound for one mixed
moment of the warning experiment. -/
namespace Bypass21.Grid
open Set ThreeSat ThreeSat.Info ThreeSat.Coordinate ThreeSat.Curvature
open ThreeSat.Mellin ThreeSat.Polarized ThreeSat.Thin
open BypassHigh.Polynomial (shape identity)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem root_form (p : Point) :
    ∃ a b : ℝ, a ∈ Ioc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 ∧
      pre p = a^6 ∧ post p = b^3 ∧
      3*a^5*charge ζ p = (a^2-b)^2*(a^2+2*b) := by
  let a := pre p^((1:ℝ)/6)
  let b := post p^((1:ℝ)/3)
  have hp := pre_ok p
  have hq := post_ok p
  have ha : 0 < a := Real.rpow_pos_of_pos hp.1 _
  have hx : pre p = a^6 := by
    unfold a
    rw [← Real.rpow_mul_natCast hp.1.le]; norm_num
  have hy : post p = b^3 := by
    unfold b
    rw [← Real.rpow_mul_natCast hq.1]; norm_num
  have hi : pre p ^ ζ = a^4 := by
    unfold a
    rw [← Real.rpow_mul_natCast hp.1.le]; norm_num [ζ]
  have hj : post p ^ ζ = b^2 := by
    unfold b
    rw [← Real.rpow_mul_natCast hq.1]; norm_num [ζ]
  have hr : pre p ^ (ζ-1/2) = a := by
    rw [show ζ-1/2=(1:ℝ)/6 by norm_num [ζ]]
  refine ⟨a,b,⟨ha,Real.rpow_le_one hp.1.le hp.2 (by norm_num)⟩,
    ⟨Real.rpow_nonneg hq.1 _,Real.rpow_le_one hq.1 hq.2 (by norm_num)⟩,hx,hy,?_⟩
  rw [charge_norm,Real.div_rpow hq.1 hp.1.le,hr,hi,hj,hx,hy,ζ]
  field_simp
  ring

variable {d k l q : ℕ}

theorem pointwise (h : certified d k l q = true) (p : Point) :
    mixed (k+2) l p - x p^(k+2+l) - ((k:ℝ)+2)*(mixed 1 (k+1+l) p - x p^(k+2+l)) ≤
      3*((q:ℝ)/scale)*charge ζ p := by
  obtain ⟨a,b,ha,hb,hx,hy,hc⟩ := root_form p
  have he := sound (show a ∈ Icc (0:ℝ) 1 from ⟨ha.1.le,ha.2⟩) hb h
  have hx' : 1-a^6 = x p := by rw [← hx,pre]; ring
  have hy' : 1-b^3 = X p := by rw [← hy,post]; ring
  rw [Claim,hx',hy'] at he
  have hd : (X p-x p)^2=(a^2-b)^2*shape (a^2) b ^ 2 := by
    rw [←hx',←hy']; unfold shape; ring
  have hid := identity (x p) (X p) k
  have hmix : mixed (k+2) l p - x p^(k+2+l) -
      ((k:ℝ)+2)*(mixed 1 (k+1+l) p - x p^(k+2+l)) =
        (X p-x p)^2 * BypassHigh.Polynomial.rem (x p) (X p) k * x p^l := by
    rw [←hid,Info.mixed,Info.mixed,pow_one,pow_add _ (k+1) l,pow_add _ (k+2) l,
      pow_succ (x p) (k+1)]
    ring
  rw [hmix,hd]
  apply le_of_mul_le_mul_left _ (pow_pos ha.1 5)
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (a^2-b)),
    congrArg (fun z => ((q:ℝ)/scale)*z) hc]

theorem square {E : Experiment} (h : E.Calibrated) (hs : shortfall E.warning ≤ 98512/10^8)
    (hw : certified d k l q = true) :
    E.c (k+2) l ^ 2 ≤ E.b (k+2+l)^2 + ((q:ℝ)/scale)*(98512/10^8) := by
  have hi := E.warning.b_mean (k+2+l)
  have he := (((E.warning.c_mean (k+2) l).sub hi).sub
    (((E.warning.c_mean 1 (k+1+l)).sub hi).scale (k+2))).mono
    ((short_mean (h.power 1)).scale (3*((q:ℝ)/scale))) (pointwise hw)
  have hc : E.warning.Calibrated := h.power 1
  rw [hc,show k+1+l+1=k+2+l by omega,sub_self,mul_zero,sub_zero,
    Experiment.warning_c,Experiment.warning,Experiment.power_b] at he
  change E.c (k+2) l ^ 2 - E.b (k+2+l)^2 ≤
    3*((q:ℝ)/scale)*(shortfall E.warning/3) at he
  linarith only [he,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q:ℝ)/scale)]

#print axioms square
end
end Bypass21.Grid
