module
public import ThreeSat.Spectrum.Density
import all ThreeSat.Spectrum.Density
@[expose] public section


open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


def numerator (D : Densities) : ℕ → ℝ → ℝ
  | 0 => fun t => D.ρ 1 t / (1 + 4*t^2)
  | 1 => fun t => D.ρ 0 t / 4
  | n+2 => fun t => D.ρ (n+1) t / (4*((n:ℝ)+2))

def denominator (D : Densities) (n : ℕ) (t : ℝ) :=
  D.ρ (n+1) t*((n:ℝ)+1)/4

def side (a b : ℝ) (n : ℕ) := (cross a b)^n/(a+b)
def regular (a b : ℝ) (n : ℕ) := (a+b)*Info.weight n * (cross a b)^(n+2)

theorem power_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ℝ) (n : ℕ) :
    (a*b)^h*(rad a b/(a+b))^(n+1) =
      (a*b)^(h+((n:ℝ)+1)/2)/(a+b)^(n+1) := by
  rw [div_pow,← mul_div_assoc,rad,sqrt_eq_rpow,← rpow_mul_natCast (mul_pos ha hb).le,
    ← rpow_add (mul_pos ha hb)]
  push_cast
  ring_nf

variable (D : Densities)
theorem side_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Mean volume (fun t => denominator D n t*mode (((n:ℝ)-1)/2) a b t) (side a b n) := by
  refine ((weighted_mode D ha hb n (((n:ℝ)-1)/2)).mul (((n:ℝ)+1)/4)).congr
    (fun t => by unfold denominator; ring) ?_
  rw [show ∀ x y z : ℝ, z ≠ 0 → x*(4*y/z)*(z/4) = x*y by
      intro x y z h; field_simp, power_mix ha hb,
    show ((n:ℝ)-1)/2+((n:ℝ)+1)/2=n by ring,rpow_natCast,
    side,cross,div_pow,pow_succ (a+b)]
  · field_simp
  · positivity

theorem regular_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Mean volume (fun t => numerator D (n+2) t*mode (((n:ℝ)+3)/2) a b t) (regular a b n) := by
  refine ((weighted_mode D ha hb n (((n:ℝ)+3)/2)).div (4*((n:ℝ)+2))).congr
    (fun t => by rw [numerator]; ring) ?_
  rw [show ∀ w x y z : ℝ, x*(4*y/z)/(4*w) = x*y/(z*w) by
      intro w x y z; ring,power_mix ha hb,
    show ((n:ℝ)+3)/2 + ((n:ℝ)+1)/2=(n+2:ℕ) by push_cast; ring,rpow_natCast,
    regular,cross,Info.weight,div_pow,pow_succ (a+b) (n+1)]
  field_simp

end ThreeSat.Spectrum
