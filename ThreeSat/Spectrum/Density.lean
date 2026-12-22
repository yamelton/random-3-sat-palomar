module
public import ThreeSat.Mellin.Gram
import all ThreeSat.Mellin.Gram
@[expose] public section


/-! The Fourier input needed from the published analysis, followed by
the elementary inversion formulas for nonzero modes. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


structure Densities where
  ρ : ℕ → ℝ → ℝ
  pos : ∀ n t, 0 ≤ ρ n t
  even : ∀ n t, ρ n (-t) = ρ n t
  meas : ∀ n, Measurable (ρ n)
  integ : ∀ n, Integrable (ρ (n+1))
  invert : ∀ n y, (∫ t, ρ (n+1) t*cos (t*y)) = 4*(2*cosh (y/2))⁻¹^(n+1)/((n:ℝ)+1)
  singular : ∀ y, Mean volume (fun t => ρ 0 t*(cos (t*y)-1)) (-4*log (cosh (y/2)))

def node (h t : ℝ) : ℂ := ⟨h,t⟩
def root (n : ℕ) (t : ℝ) : Front :=
  ⟨node (((n:ℝ)+1)/2) t,by change (1:ℝ)/2 ≤ _; unfold node; dsimp; linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
def tail (n : ℕ) (t : ℝ) : Rear :=
  ⟨node (((n:ℝ)-1)/2) t,by dsimp only [node]; linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
def mode (h a b t : ℝ) : ℝ :=
  (wave (node h t) a*conj (wave (node h t) b)).re

@[fun_prop] theorem node_m (h : ℝ) : Measurable (node h) := by
  rw [show node h = fun t : ℝ => (h:ℂ)+t*Complex.I by funext t; apply Complex.ext <;> simp [node]]
  fun_prop

@[fun_prop] theorem root_m (n : ℕ) : Measurable (root n) :=
  (node_m _).subtype_mk

@[fun_prop] theorem tail_m (n : ℕ) : Measurable (tail n) :=
  (node_m _).subtype_mk

theorem node_neg (h t : ℝ) : node h (-t) = conj (node h t) := rfl

theorem wave_neg {a : ℝ} (ha : 0 < a) (h t : ℝ) :
    wave (node h (-t)) a = conj (wave (node h t) a) := by
  rw [wave_exp ha,wave_exp ha,node_neg,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

theorem mode_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h t : ℝ) :
    mode h a b t = (a*b)^h*cos (t*(log a-log b)) := by
  rw [mode,wave_exp ha,wave_exp hb,← Complex.exp_conj,← Complex.exp_add,Complex.exp_re,
    Real.rpow_def_of_pos (mul_pos ha hb),log_mul ha.ne' hb.ne']
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,node]
  congr 2 <;> ring

def cross (a b : ℝ) := a*b/(a+b)
def rad (a b : ℝ) := √(a*b)

theorem half_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2*cosh ((log a-log b)/2) = (a+b)/rad a b := by
  have hr : 0 < rad a b := sqrt_pos.2 (mul_pos ha hb)
  have he : log (rad a b) = (log a + log b)/2 := by
    rw [rad,log_sqrt (mul_pos ha hb).le,log_mul ha.ne' hb.ne']
  rw [cosh_eq,show (log a-log b)/2 = log (a/rad a b) by rw [log_div ha.ne' hr.ne',he]; ring,
    show -log (a/rad a b) = log (b/rad a b) by rw [log_div ha.ne' hr.ne', log_div hb.ne' hr.ne',he]; ring,
    exp_log (div_pos ha hr),exp_log (div_pos hb hr)]
  ring

variable (D : Densities)

theorem weighted_mode {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (h : ℝ) :
    Mean volume (fun t => D.ρ (n+1) t*mode h a b t)
      ((a*b)^h*(4*(rad a b/(a+b))^(n+1)/((n:ℝ)+1))) := by
  have hi : Integrable (fun t => D.ρ (n+1) t*cos (t*(log a-log b))) := by
    refine (D.integ n).mono' ((D.meas _).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ ?_)
    intro t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (D.pos _ _)]
    exact mul_le_of_le_one_right (D.pos _ _) (abs_cos_le_one _)
  have hx := D.invert n (log a-log b)
  rw [half_gap ha hb,inv_div] at hx
  refine ((show Mean _ _ _ from ⟨hi,hx⟩).scale ((a*b)^h)).congr (fun t => ?_)
  rw [mode_formula ha hb]
  ring

end ThreeSat.Spectrum
