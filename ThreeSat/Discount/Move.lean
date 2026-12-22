module
public import ThreeSat.Discount.Group
import all ThreeSat.Discount.Group
@[expose] public section


/-! A bound depending only on the numerator frequency for the
multiplicative change in the diagonal exponential. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Discount

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind


def shift (p : Pick) := ((ab p.1)^2+(abscissa 20 p.2)^2)*(338/10000)

theorem shift_pos (p : Pick) : 0 ≤ shift p := by unfold shift; positivity

theorem shift_cap {i : ℕ} (hi : i < G) :
    |shift (coord i)| ≤ 2^13 := by
  have ha : (↑(coord i).1:ℝ) ≤ 20 := by exact_mod_cast block_mode hi
  have hh : ab (coord i).1 ≤ 11 := by unfold ab; linarith
  have he : ab (coord i).1 ^ 2 ≤ 11^2 :=
    pow_le_pow_left₀ (by unfold ab; positivity) hh _
  have hx : |abscissa 20 (coord i).2| ≤ 9 := by
    simpa [Weights.Grid] using (grid_bounds (coord_mode i)).2
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at ht
  rw [abs_of_nonneg (shift_pos _),shift]
  linarith only [he,ht]

theorem shift_ok {i : ℕ} (hi : i < G) : exp (shift (coord i)) ≤ real (Phase.lookup moves i) := by
  let p := coord i
  have ha := Weights.base_ok p.1
  have hw := Weights.freq_ok (show 0<20 by decide) p.2
  rw [moves,Phase.get _ hi,move]
  apply ceil _ (shift_cap hi)
  have he := ((ha.mul ha).add (hw.mul hw)).mul (rat 338 (show (0:ℤ)<10000 by decide))
  simp only [Int.cast_ofNat,Nat.cast_ofNat,← sq] at he
  exact he

theorem coeff_cap (p : Pick) :
    Curvature.coeff (rowS 20 p) ≤ (ab p.1)^2 + (abscissa 20 p.2)^2 := by
  let z := (rowS 20 p).val
  have hn : 1/2 ≤ z.re := (rowS 20 p).2
  have he : ‖z-1‖ ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    linarith only [hn]
  change ‖z*(z-1)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_
  rw [← sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
  rfl

theorem moved {P : Process} {E : Experiment} (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hs : Curvature.shortfall E.warning ≤ 4/10000) (hr : 2*(P.rate:ℝ) ≤ 13)
    (p q : Pick) : level E.warning P.rate (rowS 20 p) (rowT 20 q) ≤
      level (diag E).warning P.rate (rowS 20 p) (rowT 20 q)+shift p := by
  apply (Curvature.close_level h hp hs _ _).trans
  apply add_le_add_right
  have hh := mul_le_mul hr (coeff_cap p) (norm_nonneg _) (by norm_num)
  rw [shift]
  linarith only [hh]

end ThreeSat.Discount
