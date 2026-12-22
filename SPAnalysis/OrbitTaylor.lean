module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section


open Set
namespace SPA.Global

/-- Second-order enclosure with a bound on the exponential on the line
segment between the expansion point and the actual damped argument. -/
theorem exp_linear_error {b z K R : ℝ} (eb : Real.exp b≤K) (ez : Real.exp z≤K)
    (dist : |z-b|≤R) :
    |Real.exp z - Real.exp b*(1+(z-b))|≤K*R^2/2 := by
  let G (x : ℝ) := K/2*x^2-Real.exp x
  have der (x : ℝ) : HasDerivAt G (K*x-Real.exp x) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (K/2)).sub (Real.hasDerivAt_exp x)) using 1
    simp; ring
  have der2 (x : ℝ) : HasDerivAt (fun y => K*y-Real.exp y) (K-Real.exp x) x := by
    simpa using! (((hasDerivAt_id x).const_mul K).sub (Real.hasDerivAt_exp x))
  let C := Iic (max b z)
  have conv : ConvexOn ℝ C G := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic (max b z)) (hf := fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).hasDerivWithinAt) (fun x _ => (der2 x).hasDerivWithinAt)
    intro x hx
    have h : x∈C := interior_subset hx
    apply sub_nonneg.mpr ((Real.exp_le_exp.mpr h).trans ?_)
    rcases le_total b z with H|H
    · simpa [max_eq_right H] using ez
    · simpa [max_eq_left H] using eb
  have bm : b∈C := (le_max_left b z : b≤max b z)
  have zm : z∈C := (le_max_right b z : z≤max b z)
  have tan : (K*b-Real.exp b)*(z-b) ≤ G z-G b := by
    rcases lt_trichotomy b z with h|h|h
    · have q := conv.le_slope_of_hasDerivAt bm zm h (der b)
      rw [slope_def_field] at q
      exact (le_div_iff₀ (sub_pos.mpr h)).mp q
    · subst z; simp
    · have q := conv.slope_le_of_hasDerivAt zm bm h (der b)
      rw [slope_def_field] at q
      have q' := (div_le_iff₀ (sub_pos.mpr h)).mp q
      linarith only [q']
  have lo := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-b)) (Real.exp_nonneg b)
  rw [←Real.exp_add,add_sub_cancel] at lo
  rw [abs_of_nonneg (by linarith only [lo] : 0≤Real.exp z -Real.exp b*(1+(z-b)))]
  have hsq := pow_le_pow_left₀ (abs_nonneg (z-b)) dist 2
  rw [sq_abs] at hsq
  have bound := mul_le_mul_of_nonneg_left hsq ((Real.exp_nonneg b).trans eb)
  dsimp [G] at tan
  nlinarith only [tan,bound]

end SPA.Global
