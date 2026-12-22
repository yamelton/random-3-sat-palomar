module
public import ThreeSat.Numeric.Affine
import all ThreeSat.Numeric.Affine
@[expose] public section


/-! Rounding proofs for the two nonlinear operations on the enclosures. -/

namespace ThreeSat.Numeric.Plane

variable {s t X Y : ℝ} {x y : Plane}

private def productError (x y : Plane) :=
  |x.c| * y.err + |y.c| * x.err + x.radius*y.radius

private def linearProduct (x y : Plane) (s t : ℝ) :=
  (↑(x.c*y.c):ℝ) + s*↑(x.a*y.c+x.c*y.a) + t*↑(x.b*y.c+x.c*y.b)

private theorem nonlinear (h : Tracks s t x X) (k : Tracks s t y Y)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |(X * (scale:ℝ)) * (Y * scale) - linearProduct x y s t| ≤ productError x y := by
  have he : (X * (scale:ℝ)) * (Y * scale) - linearProduct x y s t =
      x.c*(Y*scale - y.val s t) + y.c*(X*scale - x.val s t) +
        (X*scale-x.c)*(Y*scale-y.c) := by
    simp only [linearProduct, val, Int.cast_add, Int.cast_mul]
    ring
  simp only [he, productError, Int.cast_mul, Int.cast_abs, Int.cast_add]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul (h.radius_le hs ht) (k.radius_le hs ht) (abs_nonneg _)
      ((abs_nonneg _).trans (h.radius_le hs ht))

private theorem rounding (x y : Plane) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |linearProduct x y s t - (x*y).val s t * scale| ≤ (scale:ℝ) + scale + scale := by
  let a := x.c*y.c
  let b := x.a*y.c+x.c*y.a
  let c := x.b*y.c+x.c*y.b
  have h₀ := ediv_bound a scale scale_pos
  have h₁ := (unit_mul hs _).trans (ediv_bound b scale scale_pos)
  have h₂ := (unit_mul ht _).trans (ediv_bound c scale scale_pos)
  have e := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₀ h₁)) h₂)
  convert e using 2
  change ((a:ℝ) + s*b + t*c) - (↑(a / scale) + s*↑(b / scale) + t*↑(c / scale)) * scale = _
  ring

theorem Tracks.mul (h : Tracks s t x X) (k : Tracks s t y Y)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    Tracks s t (x*y) (X*Y) := by
  apply le_of_mul_le_mul_right _ scale_pos_real
  rw [← abs_of_pos scale_pos_real, ← abs_mul, abs_of_pos scale_pos_real,
    sub_mul, mul_assoc, mul_assoc]
  have e := (abs_sub_le (X*(scale:ℝ)*(Y*scale)) (linearProduct x y s t)
    ((x*y).val s t*scale)).trans (add_le_add (nonlinear h k hs ht) (rounding x y hs ht))
  have g : (productError x y:ℝ) < (↑(productError x y / scale) + 1 : ℝ) * scale := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (productError x y) scale_pos
  change _ ≤ (↑(productError x y / scale + 4):ℝ) * scale
  rw [Int.cast_add, Int.cast_ofNat]
  rw [show X * (Y * ((scale:ℝ) * scale)) = X * scale * (Y * scale) by ring]
  linarith only [e,g]

theorem Tracks.quot (h : Tracks s t x X) (k : Tracks s t y Y)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hy : 1/2 ≤ Y) :
    Tracks s t (x.quot y) (X/Y) := by
  let q := guess x y
  let g := q.val s t / (scale:ℝ)
  have he : g*(scale:ℝ) = q.val s t := div_mul_cancel₀ _ scale_pos_real.ne'
  have hg : Tracks s t q g := by
    unfold Tracks
    rw [he,sub_self,abs_zero]
    exact le_of_eq (Int.cast_zero (R := ℝ)).symm
  have er := (h.sub (hg.mul k hs ht)).bound_le hs ht
  change |X/Y*(scale:ℝ) - q.val s t| ≤ (↑(2*(x-q*y).bound):ℝ)
  have hY : 0 < Y := by linarith
  rw [← he, ← sub_mul, div_sub' hY.ne', div_mul_eq_mul_div, abs_div, abs_of_pos hY,
    div_le_iff₀ hY, Int.cast_mul, Int.cast_ofNat, mul_comm Y g]
  apply er.trans
  nlinarith only [mul_le_mul_of_nonneg_right hy ((abs_nonneg _).trans er)]

theorem Tracks.nonneg (h : Tracks s t x X) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hx : 0 ≤ x.low) : 0 ≤ X := by
  apply nonneg_of_mul_nonneg_left _ scale_pos_real
  exact le_trans (by exact_mod_cast hx) (h.ge hs ht)

theorem Tracks.compare (h : Tracks s t x X) (k : Tracks s t y Y)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hx : 0 ≤ (y-x).low) : X ≤ Y :=
  sub_nonneg.mp ((k.sub h).nonneg hs ht hx)

end ThreeSat.Numeric.Plane
