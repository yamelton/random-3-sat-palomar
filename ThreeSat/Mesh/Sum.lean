module
public import ThreeSat.Mesh.Fourier
import all ThreeSat.Mesh.Fourier
@[expose] public section


/-! Midpoint error via Poisson summation. The same proof allows an
arbitrary offset. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology Interval
noncomputable section

namespace ThreeSat.Mesh

theorem tail_trim {g : ℤ → ℂ} {p a b : ℝ} (hp : 0 ≤ p) (hu : p < 1)
    (h : ∀ n : ℕ, ‖g n‖ ≤ p^n * a ∧ ‖g (-n)‖ ≤ p^n * b) :
    Summable g ∧ ‖(∑' n, g n) - g 0‖ ≤ (1-p)⁻¹*p*(a+b) := by
  let G (n : ℕ) := g (↑n+1)
  let H (n : ℕ) := g (-(↑n+1))
  have hs := (hasSum_geometric_of_lt_one hp hu).mul_right p
  have ha (n : ℕ) : ‖G n‖ ≤ p^n*p*a := by simpa [G,pow_succ] using (h (n+1)).1
  have hb (n : ℕ) : ‖H n‖ ≤ p^n*p*b := by simpa [H,pow_succ] using (h (n+1)).2
  have i : Summable G := .of_norm_bounded (hs.mul_right a).summable ha
  have j : Summable H := .of_norm_bounded (hs.mul_right b).summable hb
  have he : HasSum g ((∑' n, G n) + g 0 + (∑' n, H n)) := by
    refine HasSum.of_nat_of_neg_add_one ?_ j.hasSum
    simpa [G] using (hasSum_nat_add_iff (f:=fun n : ℕ => g n) 1).mp
      (by simpa only [Nat.cast_add,Nat.cast_one] using i.hasSum)
  refine ⟨he.summable,?_⟩
  rw [he.tsum_eq,add_right_comm,add_sub_cancel_right,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (i.hasSum.norm_le_of_bounded
    (hs.mul_right a) ha) (j.hasSum.norm_le_of_bounded (hs.mul_right b) hb))

def drop (d : ℝ) := (1-exp (-2*π*d))⁻¹*exp (-2*π*d)

variable {f : ℂ → ℂ} {d : ℝ}

theorem Regular.rule (h : Regular d f) (hd : 0 < d) (x : ℝ) :
    ‖(∑' n : ℤ, f ((x+n:ℝ):ℂ)) - (∫ y : ℝ, f y)‖ ≤ drop d*(edge f (-d)+edge f d) := by
  have hp := (exp_pos (-2*π*d)).le
  have hu : exp (-2*π*d) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos pi_pos hd])
  have hi := (tail_trim (g:=fun n : ℤ => 𝓕 (sectionR f) n) hp hu (by
    intro n; simpa using h.coeffs hd n)).1
  have he := Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay_of_summable
    (h.continuous hd) (by norm_num : (1:ℝ)<2) (h.big hd) hi x
  let g (n : ℤ) := 𝓕 (sectionR f) n * fourier n (x:UnitAddCircle)
  have hg (n : ℤ) : ‖g n‖ = ‖𝓕 (sectionR f) n‖ := by
    unfold g
    rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one]
  have hw := (tail_trim (g:=g) (a:=edge f (-d)) (b:=edge f d) hp hu
    (fun n => by rw [hg,hg]; simpa using h.coeffs hd n)).2
  have hz : g 0 = ∫ y : ℝ, f y := by
    simp [g,Real.fourierIntegral_real_eq_integral_exp_smul,sectionR]
  rw [hz,show (∑' n, g n) = _ from he.symm] at hw
  exact hw

theorem Regular.summable (h : Regular d f) (hd : 0 < d) (x : ℝ) :
    Summable (fun n : ℤ => f ((x+n:ℝ):ℂ)) := by
  obtain ⟨C,hC,hb⟩ := h.decay
  refine summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2))
    (isBigO_iff.mpr ⟨4*C,?_⟩)
  filter_upwards [(tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite).eventually
    (eventually_gt_atTop (2*|x|))] with n hn
  change 2*|x| < ‖(n:ℝ)‖ at hn
  rw [Real.norm_eq_abs] at hn
  have hp : (0:ℝ) < (n:ℝ)^2 := sq_pos_of_ne_zero (abs_pos.mp ((by positivity : 0 ≤ 2*|x|).trans_lt hn))
  have hw : (n:ℝ)^2 ≤ 4*(1+(x+n)^2) := by
    have hh := abs_add_le (x+n) (-x)
    rw [add_neg_cancel_comm,abs_neg] at hh
    nlinarith only [sq_abs (n:ℝ),sq_abs (x+n),abs_nonneg (n:ℝ),
      show |(n:ℝ)| ≤ 2*|x+n| by linarith]
  have he := hb ((x+n:ℝ):ℂ) (by simpa [strip] using hd.le)
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹),← div_eq_mul_inv,le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left he (by norm_num))

end ThreeSat.Mesh
