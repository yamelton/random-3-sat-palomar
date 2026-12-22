module
public import ThreeSat.Spectrum.Modes
import all ThreeSat.Spectrum.Modes
public import ThreeSat.Spectrum.Zeroth
import all ThreeSat.Spectrum.Zeroth
@[expose] public section


/-! Reconstruction before centering. The logarithmic term is finite
after subtracting the value at zero frequency in mode one. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


def baseline (a b : ℝ) :=
  Λ (a+b-a*b)-Λ a-Λ b + a*b*(1+log 2) + (b*Λ a+a*Λ b)/2
def singular (a b : ℝ) := -a*b*log (cosh ((log a-log b)/2))
def bare (a b : ℝ) (n : ℕ) (t : ℝ) :=
  mode (((n:ℝ)+1)/2) a b t - if n = 1 then a*b else 0

theorem log_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (cosh ((log a-log b)/2)) = log (a+b)-log 2-(log a + log b)/2 := by
  have he := congrArg log (half_gap ha hb)
  rw [log_mul (by norm_num) (cosh_pos _).ne',
    rad,log_div (add_pos ha hb).ne' (sqrt_pos.2 (mul_pos ha hb)).ne',
    log_sqrt (mul_pos ha hb).le,log_mul ha.ne' hb.ne'] at he
  linarith

theorem cross_eval {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    (a+b)*(cross a b-ent (cross a b)) =
      a*b+(a+b-a*b)*(log (a+b-a*b)-log (a+b)) := by
  have hh := add_pos ha.1 hb.1
  have hz : 0 < a+b-a*b := sub_pos.mpr ((mul_le_of_le_one_right ha.1.le hb.2).trans_lt
    (lt_add_of_pos_right _ hb.1))
  have he : 1-cross a b = (a+b-a*b)/(a+b) := by
    rw [cross,sub_div,div_self hh.ne']
  rw [ent,he,log_div hz.ne' hh.ne',cross]
  field_simp
  ring

theorem combined {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    Λ (a+b)-Λ a-Λ b+singular a b+(a+b)*(cross a b-ent (cross a b)) = baseline a b := by
  rw [singular,log_half ha.1 hb.1,cross_eval ha hb,baseline]
  unfold Λ
  ring

variable (D : Densities)

theorem singular_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Mean volume (fun t => numerator D 1 t*bare a b 1 t) (singular a b) := by
  refine ((D.singular (log a-log b)).scale (a*b/4)).congr (fun t => ?_) ?_
  · rw [numerator,bare,mode_formula ha hb,if_pos rfl]
    norm_num
    ring
  · unfold singular; ring

theorem bare_modes {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    Modes (fun n t => numerator D n t*bare a b n t) (baseline a b) := by
  rw [← combined ha hb]
  refine Modes.splice ?_ (singular_mean D ha.1 hb.1)
    (Modes.of_mean (s:=regular a b) (fun n => ?_) (regular_sum ha hb))
  · simpa only [bare,Nat.cast_zero,zero_add,if_neg (by decide : (0:ℕ) ≠ 1),sub_zero] using
      zeroth_mean D ha.1 hb.1
  · have he : ((n+2:ℕ):ℝ)+1 = (n:ℝ)+3 := by push_cast; ring
    simp only [bare,he,if_neg (show n+2 ≠ 1 by omega),sub_zero]
    exact regular_mean D ha.1 hb.1 n

theorem side_modes {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    Modes (fun n t => denominator D n t*mode (((n:ℝ)-1)/2) a b t) ((a+b-a*b)⁻¹) :=
  Modes.of_mean (side_mean D ha.1 hb.1) (side_sum ha hb)

end ThreeSat.Spectrum
