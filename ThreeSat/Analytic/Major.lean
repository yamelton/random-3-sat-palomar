module
public import ThreeSat.Analytic.Central
import all ThreeSat.Analytic.Central
public import ThreeSat.Analytic.Sampling
import all ThreeSat.Analytic.Sampling
@[expose] public section


/-! A summable majorant on the real frequency grid. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

open ThreeSat.Spectrum

def rowCap (j : ℕ) := (if j = 1 then 85 else 27)*Mesh.scale j
def capMass := ∑' j, rowCap j*Mesh.mass (Mesh.mode j)

theorem rowCap_nn (j : ℕ) : 0 ≤ rowCap j :=
  mul_nonneg (by split <;> norm_num) (Mesh.scale_pos _).le

theorem cap_sum : HasSum (fun j => rowCap j*Mesh.mass (Mesh.mode j)) capMass := by
  obtain ⟨U,_,hs⟩ := outer_sum
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (rowCap_nn _) (Mesh.mass_pos _).le)
    (fun j => ?_) (hs.mul_left 85).summable
  rw [rowCap,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by split <;> norm_num) (outer_pos j).le

theorem coarse_bound {x y v : ℝ} (h : |x-y| ≤ 26)
    (hx : exp x ≤ v) (hy : exp y ≤ v) :
    Mellin.gap x y ≤ 27*v := by
  have he := mul_le_mul_of_nonneg_right (abs_le.mp h).1 (exp_pos y).le
  unfold Mellin.gap; linarith only [he,hx,hy,exp_pos y]

theorem fine_bound {x y v t : ℝ} (h : |x-y| ≤ 13* |t|)
    (hx : exp x ≤ v) (hy : exp y ≤ v) :
    Mellin.gap x y ≤ 85*t^2*v := by
  have hp := (exp_pos x).le.trans hx
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs] at hs
  have hw := mul_le_mul_of_nonneg_left (show (2*exp y+exp x)/3 ≤ v by linarith)
    (show 0 ≤ (x-y)^2/2 by positivity)
  exact (Polarized.chord x y).trans (hw.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg t]) hp))

def actual (E : Experiment) (r : ℝ≥0) (t : Rear) :=
  exp (ceiling E r (t.val.re+1/2))

variable {E D : Experiment} {r : ℝ≥0}

theorem rough_diff (h : E.Calibrated) (d : D.Calibrated)
    (hu : 2*(r:ℝ) ≤ 13) (s : Front) (t : Rear) :
    |level E r s t-level D r s t| ≤ 26 := by
  rw [level,level,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ 2*(r:ℝ))]
  have he := (Complex.abs_re_le_norm _).trans (unit_out h s t)
  have hd := (Complex.abs_re_le_norm _).trans (unit_out d s t)
  have hw := (abs_sub _ _).trans (add_le_add he hd)
  exact (mul_le_mul hu hw (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem numerator_scale {A : Densities} (ha : Canonical A) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    numerator A j x * ‖divisor j x‖ =
      Mesh.scale j * density (Mesh.mode j) x := by
  have he := congrArg Norm.norm (ha.top j hx)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ numerator A j x from (topBand A).pos j x),
    abs_of_nonneg (Mesh.scale_pos _).le,abs_of_nonneg (density_nn _ _)] using he

theorem major (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hs : Safe E r) {A : Densities} (ha : Canonical A)
    (j : ℕ) {x : ℝ} (hx : x ≠ 0) (t : Rear) :
    numerator A j x*liftAt E D r (Spectrum.root j x,t) ≤
      blanket Mesh.mode rowCap j x * actual E r t := by
  let v := actual E r t
  have hv : 0 ≤ v := (exp_pos _).le
  have hx' : actual E r t = actual D r t := by simp [actual,ceiling,priorPower,hp]
  have hw (s : Front) : exp (level E r s t) ≤ v := exp_le_exp.mpr (level_cap h r s t)
  have hy (s : Front) : exp (level D r s t) ≤ v := by
    unfold v; rw [hx']; exact exp_le_exp.mpr (level_cap d r s t)
  have he : liftAt E D r (Spectrum.root j x,t) ≤
      (if j = 1 then 85 else 27)*‖divisor j x‖*v := by
    by_cases hj : j = 1
    · subst j
      simp only [if_true,divisor,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact fine_bound (central_diff (Match.of_prior h d hp hs) x t) (hw _) (hy _)
    · rw [if_neg hj]
      have hd : 1 ≤ ‖divisor j x‖ := by
        match j with
        | 0 =>
          rw [divisor]
          change 1 ≤ ‖1+4*(x:ℂ)^2‖
          refine le_trans ?_ (Complex.re_le_norm _)
          norm_num [pow_two,Complex.mul_re]
          nlinarith
        | 1 => contradiction
        | _+2 => simp [divisor]
      refine (coarse_bound (rough_diff h d hs.rate _ _) (hw _) (hy _)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hv
  apply (mul_le_mul_of_nonneg_left he ((topBand A).pos j x)).trans_eq
  rw [blanket,rowCap,mul_assoc (if j = 1 then (85:ℝ) else 27) (Mesh.scale _),← numerator_scale ha _ hx]
  change numerator A j x * _ = _
  ring

end ThreeSat.Analytic
