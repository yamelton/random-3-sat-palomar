module
public import ThreeSat.Mellin.Real
import all ThreeSat.Mellin.Real
@[expose] public section


/-! A scalar upper bound for the exponential remainder using the
chord through the two endpoints. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


theorem integrate {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ f t := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,hz]
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f g he
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  rw [hz,sub_zero,sub_zero] at h
  have hw := (le_div_iff₀ he).mp ((hg x hx.1.le).trans_eq h)
  simpa only [zero_mul] using hw

theorem positive_chord (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (t^2-6)*exp t + (2*t^2+6+6*t) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (y^2-6)*exp y+(2*y^2+6+6*y))
      ((x^2+2*x-6)*exp x+(4*x+6)) x := by
    convert (((((hasDerivAt_id' x).pow 2).sub_const 6).mul (hasDerivAt_exp x)).add
      (((((hasDerivAt_id' x).pow 2).const_mul 2).add_const 6).add
        ((hasDerivAt_id' x).const_mul 6))) using 1; simp; ring
  have he (x : ℝ) : HasDerivAt (fun y : ℝ => (y^2+2*y-6)*exp y+(4*y+6))
      ((x^2+4*x-4)*exp x+4) x := by
    convert (((((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).const_mul 2)).sub_const 6).mul
      (hasDerivAt_exp x))).add (((hasDerivAt_id' x).const_mul 4).add_const 6)) using 1; simp; ring
  have hf (x : ℝ) : HasDerivAt (fun y : ℝ => (y^2+4*y-4)*exp y+4)
      ((x^2+6*x)*exp x) x := by
    convert ((((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).const_mul 4)).sub_const 4).mul
      (hasDerivAt_exp x)).add_const 4) using 1; simp; ring
  exact integrate (by norm_num) hd (integrate (by norm_num) he
    (integrate (by norm_num) hf (fun x hx => by positivity))) t ht

theorem negative_chord (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (2*t^2-6*t+6)*exp t + (t^2-6) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (2*y^2-6*y+6)*exp y+(y^2-6))
      ((2*x^2-2*x)*exp x+2*x) x := by
    convert ((((((((hasDerivAt_id' x).pow 2).const_mul 2).sub
      ((hasDerivAt_id' x).const_mul 6)).add_const 6).mul (hasDerivAt_exp x))).add
      (((hasDerivAt_id' x).pow 2).sub_const 6)) using 1; simp; ring
  have he (x : ℝ) : HasDerivAt (fun y : ℝ => (2*y^2-2*y)*exp y+2*y)
      ((2*x^2+2*x-2)*exp x+2) x := by
    convert ((((((hasDerivAt_id' x).pow 2).const_mul 2).sub
      ((hasDerivAt_id' x).const_mul 2)).mul (hasDerivAt_exp x)).add
      ((hasDerivAt_id' x).const_mul 2)) using 1; simp; ring
  have hf (x : ℝ) : HasDerivAt (fun y : ℝ => (2*y^2+2*y-2)*exp y+2)
      ((2*x^2+6*x)*exp x) x := by
    convert (((((((hasDerivAt_id' x).pow 2).const_mul 2).add
      ((hasDerivAt_id' x).const_mul 2)).sub_const 2).mul (hasDerivAt_exp x)).add_const 2)
        using 1; simp; ring
  exact integrate (by norm_num) hd (integrate (by norm_num) he
    (integrate (by norm_num) hf (fun x hx => by positivity))) t ht

theorem chord (x y : ℝ) :
    Mellin.gap x y ≤ (x-y)^2/2*((2*exp y+exp x)/3) := by
  unfold Mellin.gap
  rcases le_total y x with h|h
  · have hh := mul_nonneg (positive_chord (x-y) (sub_nonneg.mpr h)) (exp_pos y).le
    rw [add_mul,mul_assoc,← exp_add,sub_add_cancel] at hh
    linarith only [hh]
  have hh := mul_nonneg (negative_chord (y-x) (sub_nonneg.mpr h)) (exp_pos x).le
  rw [add_mul,mul_assoc,← exp_add,sub_add_cancel] at hh
  linarith only [hh]

end ThreeSat.Polarized
