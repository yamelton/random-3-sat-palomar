module
public import ThreeSat.Polarized.Chord
import all ThreeSat.Polarized.Chord
@[expose] public section


/-! A sharper exponential remainder inequality. For t ≥ 0, subtract
t²(4t−1)² from the scaled difference. The result and its first three
derivatives vanish at zero and the fourth derivative is nonnegative. -/
open Real ThreeSat
noncomputable section
namespace BypassNext

private def model (a b c d e f g t : ℝ) :=
  (72*t^2+a*t+b)*exp t + (c*t^4+d*t^3+e*t^2+f*t+g)

private theorem slope (a b c d e f g x : ℝ) :
    HasDerivAt (model a b c d e f g)
      (model (144+a) (a+b) 0 (4*c) (3*d) (2*e) f x) x := by
  have hi := hasDerivAt_id' x
  have he := (((((hi.pow 2).const_mul 72).add (hi.const_mul a)).add_const b).mul
    (hasDerivAt_exp x))
  have hp := (((((hi.pow 4).const_mul c).add ((hi.pow 3).const_mul d)).add
    ((hi.pow 2).const_mul e)).add (hi.const_mul f)).add_const g
  unfold model
  convert he.add hp using 1 <;> simp <;> ring

private theorem remainder (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (72*t^2-480)*exp t + (169*t^2+480*t+480) := by
  let f₀ := model 0 (-480) (-16) 8 168 480 480
  let f₁ := model 144 (-480) 0 (-64) 24 336 480
  let f₂ := model 288 (-336) 0 0 (-192) 48 336
  let f₃ := model 432 (-48) 0 0 0 (-384) 48
  let f₄ := model 576 384 0 0 0 0 (-384)
  have h₀ (x : ℝ) : HasDerivAt f₀ (f₁ x) x := by
    simpa only [f₀,f₁,show (144:ℝ)+0=144 by norm_num,zero_add,
      show (4:ℝ)*(-16) = -64 by norm_num,show (3:ℝ)*8=24 by norm_num,
      show (2:ℝ)*168=336 by norm_num] using slope 0 (-480) (-16) 8 168 480 480 x
  have h₁ (x : ℝ) : HasDerivAt f₁ (f₂ x) x := by
    convert slope 144 (-480) 0 (-64) 24 336 480 x using 1 <;> norm_num [f₁,f₂]
  have h₂ (x : ℝ) : HasDerivAt f₂ (f₃ x) x := by
    convert slope 288 (-336) 0 0 (-192) 48 336 x using 1 <;> norm_num [f₂,f₃]
  have h₃ (x : ℝ) : HasDerivAt f₃ (f₄ x) x := by
    convert slope 432 (-48) 0 0 0 (-384) 48 x using 1 <;> norm_num [f₃,f₄]
  have h₄ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f₄ x := by
    have hu := mul_le_mul_of_nonneg_left (Real.one_le_exp hx)
      (by positivity : 0 ≤ 72*x^2+576*x+384)
    dsimp [f₄,model]
    linarith only [hu,sq_nonneg x,hx]
  have h := Polarized.integrate (by norm_num [f₀,model]) h₀
    (Polarized.integrate (by norm_num [f₁,model]) h₁
      (Polarized.integrate (by norm_num [f₂,model]) h₂
        (Polarized.integrate (by norm_num [f₃,model]) h₃ h₄))) t ht
  dsimp [f₀,model] at h
  linarith only [h,sq_nonneg (t*(4*t-1))]

theorem chord (x y : ℝ) :
    Mellin.gap x y ≤ (x-y)^2/2*((169/240)*exp y+(3/10)*exp x) := by
  rcases le_total y x with h|h
  · have hh := mul_nonneg (remainder (x-y) (sub_nonneg.mpr h)) (exp_pos y).le
    rw [add_mul,mul_assoc,← exp_add,sub_add_cancel] at hh
    unfold Mellin.gap
    linarith only [hh]
  refine (Polarized.chord x y).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [exp_le_exp.mpr h,exp_pos y]) (by positivity)

#print axioms chord
end BypassNext
