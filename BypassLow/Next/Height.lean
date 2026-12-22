module
public import ThreeSat.Coordinate.Tighter
import all ThreeSat.Coordinate.Tighter
@[expose] public section


/-! A sharper affine majorant for the square-root gain, useful at 0.013.
The inverse-moment input already occurs in the original window argument. -/
open Set MeasureTheory Real ThreeSat ThreeSat.Stability ThreeSat.Info
open ThreeSat.Coordinate ThreeSat.Polarized ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin
open scoped NNReal
noncomputable section

namespace BypassNext

private theorem poly_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    0 ≤ 1-100*z^3+240*z^4-141*z^6 := by
  rcases le_total z (7/20) with h|h
  · have hs : 0 ≤ (1-3*z)^2 * (1+6*z+27*z^2) := by positivity
    have hc : 0 ≤ 8-3*z-141*z^3 := by
      linarith only [h,pow_le_pow_left₀ hz h 3]
    linarith only [hs,mul_nonneg (pow_nonneg hz 3) hc]
  let t := z-7/20
  have ht : 0 ≤ t := sub_nonneg.mpr h
  have hh : 0 ≤ 141*t^5 + 1551/4*t^4 + 2169/8*t^3 + 48911/800*t^2 +
      2509/32000*t + 269807/3200000 := by positivity
  convert mul_nonneg (sub_nonneg.mpr hu) hh using 1
  unfold t
  ring

theorem affine {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    √v-v ≤ 4/5 * benefit v + (1-v)/100 := by
  let z := v^((1:ℝ)/6)
  have h₃ : z^3 = √v := by
    rw [sqrt_eq_rpow,show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]
    norm_num
  have h₄ : z^4 = v^ζ := by
    rw [ζ,show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]; norm_num
  have h₆ : z^6 = v := by
    rw [show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]; norm_num
  have he := poly_nonneg (z:=z) (rpow_nonneg hv.1 _)
    (rpow_le_one hv.1 hv.2 (by norm_num))
  rw [h₃,h₄,h₆] at he
  unfold benefit
  linarith only [he]

theorem height_le {E : Experiment} (h : E.Calibrated) :
    height E ≤ 4/5 * H E + mass E / 100 := by
  have hh : Mean E.law (fun p => (X p-x p)*rootWeight p) 0 :=
    Coordinate.general h (f:=fun a => √((1-a.val)⁻¹)) (by fun_prop) (root_int E)
  have he := ((meanH E).scale (4/5)).add (((mass_mean E).add hh).div 100)
  rw [add_zero] at he
  refine (soft_mean E).mono he (fun p => ?_)
  have hu := mul_le_mul_of_nonneg_right (affine (post_ok p))
    (show 0 ≤ rootWeight p from Real.sqrt_nonneg _)
  have hp : soft p = (√(post p)-post p)*rootWeight p := rfl
  rw [hp,pointH]
  rw [show 1-post p=X p by unfold post; ring] at hu
  linarith only [hu]

theorem warning_mass {P : Process} [P.data.Bounds] {E : Experiment}
    (hp : E.prior = P.data.ν) (hiw : Coordinate.inv E.warning ≤ 142/100) :
    mass E.warning ≤ 29/100 := by
  have ha := moment_high hp 1 (by decide) (by decide)
  have hh : E.b 1 ≤ 43/100 := ha.trans (by norm_num [hi,panel])
  have he := mass_bound E.warning
  rw [Experiment.warning,Experiment.power_b] at he
  unfold Experiment.warning at hiw ⊢
  norm_num only at he
  linarith only [he,hiw,pow_le_pow_left₀ (show 0 ≤ E.b 1 from moment_nonneg _ _) hh 2]

theorem exp_cap : exp (β*(133/10000)) ≤ 19/16 := by
  let u : ℝ := β*(133/10000)/16
  have hp : 0 < 1-u := by norm_num [u,β]
  have h : exp u ≤ 1/(1-u) := by
    have hu := Real.add_one_le_exp (-u)
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at hu
    apply (le_div_iff₀ hp).mpr
    linarith only [hu]
  rw [show β*(133/10000) = (16:ℕ)*u by norm_num [β,u], Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos u).le h 16).trans (by norm_num [u,β])

theorem soft_cap {E : Experiment} {r : ℝ≥0} (hr : 2*(r:ℝ) ≤ β)
    (hh : height E ≤ 133/10000) (s : Front) (t : Rear) :
    exp (level E r s t) ≤ 19/16*exp (level E r unit (erase t)) := by
  have hd : 2*(r:ℝ)*height E ≤ β*(133/10000) :=
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) r.coe_nonneg)).trans
      (by linarith only [hr])
  refine (exp_le_exp.mpr ((level_up _ _ _ _).trans (add_le_add_right hd _))).trans ?_
  rw [add_comm,exp_add]
  exact mul_le_mul_of_nonneg_right exp_cap (exp_pos _).le

#print axioms height_le
#print axioms warning_mass
#print axioms soft_cap

end BypassNext
