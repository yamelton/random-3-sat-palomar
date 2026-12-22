module
public import TrackSharpValue.Spec
import all TrackSharpValue.Spec
public import TrackSharpSum.Roof
import all TrackSharpSum.Roof
public import ThreeSat.Slope.Fixed
import all ThreeSat.Slope.Fixed
@[expose] public section


/-! The shared nonzero-mode exponential table bounds the two ceiling
    arguments used for the sharp omission estimates. The stored values
    are rounded up to one unit in ten thousand. -/
open MeasureTheory Set Real Filter
open scoped NNReal Classical Topology
noncomputable section

namespace TrackSharpPos
open ThreeSat ThreeSat.Info ThreeSat.Mellin ThreeSat.Thin ThreeSat.Analytic
open TrackSharpSum

private theorem round_nat (x d : ℕ) (hd : 0 < d) :
    x ≤ ((x+d-1)/d)*d := by
  have he := Nat.mod_add_div (x+d-1) d
  have hh := Nat.mod_lt (x+d-1) hd
  rw [Nat.mul_comm]
  omega

theorem round_roof (x : ℕ) :
    Tint.lift x Slope.Z ≤ (((10000*x+2^96-1)/2^96 : ℕ):ℝ)/10000 := by
  rw [Tint.lift,Int.cast_natCast,Slope.Z,Int.cast_pow,Int.cast_ofNat]
  rw [div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm]
  exact_mod_cast round_nat (10000*x) (2^96) (by positivity)

theorem ceiling_low (E : Experiment) {r : ℝ≥0} (hr : 2*(r:ℝ) ≤ 13) {q : ℝ}
    (hq : 0 ≤ q) : -26 ≤ ceiling E r q := by
  have hp := (prior_mean E (q:=q) (by linarith)).nonneg
    (fun p => Real.rpow_nonneg (pre_ok p).1.le _)
  rw [ceiling]
  linarith only [hr,mul_nonneg (by positivity : 0 ≤ 2*(r:ℝ)) hp]

theorem roof {E : Experiment} {r : ℝ≥0} (ht : Tint.Accurate E.warning r TrackSlope.levels)
    (hr : 2*(r:ℝ) ≤ 13) : TrackSharpValue.Roof E r V := by
  intro j hj
  cases j with
  | zero =>
    rw [V,Vnum,if_pos rfl]
    norm_num
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (prior_le _ (by positivity)))
  | succ k =>
    have h : ceiling E.warning r ((↑(k+1:ℕ):ℝ)/2) ≤
        Tint.lift (Tint.roof TrackSlope.levels ThreeSat.Window.band03.gas false k) Tint.R :=
      ht.center (j:=k+1) (by unfold Tint.J; omega)
    have htop := Slope.top_of_bounds h (ceiling_low _ hr (by positivity))
    rw [TrackSlope.roof03_ok.get false k (by omega)] at htop
    apply ((Real.exp_le_exp.mpr htop.above).trans htop.up).trans
    rw [V,Vnum,if_neg (by omega : k+1 ≠ 0),Nat.add_sub_cancel]
    exact round_roof (TrackSlope.unpackRoof TrackSlope.roofBase k).hi

#print axioms TrackSharpPos.roof
end TrackSharpPos
