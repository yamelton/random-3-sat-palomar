module
public import ThreeSat.Blind.Branch
import all ThreeSat.Blind.Branch
@[expose] public section


/-! Identification of the two one-variable maps with the two
responses controlled by the type-I estimate. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def gain (j : Bool) (t : ℝ) (u : Triple) :=
  u.1^2 * (mag j u.2.1 u.2.2 (t*u.1) / den j u.2.1 u.2.2 (t*u.1) *
    h (arg j u.2.1 u.2.2 (t*u.1)))

def dataTriple (z : Joint) : Triple := (z.1.val,z.2.1.val,z.2.2.val)

theorem data_legal (z : Joint) : dataTriple z ∈ legalBox :=
  ⟨z.1.2,z.2.1.2,z.2.2.2⟩

theorem mag_div (j : Bool) (A B s : ℝ) : mag j A B s / den j A B s =
    (det j A B / den j A B s ^ 2)^2 := by
  simp only [mag,div_eq_mul_inv,← inv_pow]
  ring

variable {A B s : ℝ} (ha : A ∈ Ioc (0:ℝ) 1) (hb : B ∈ Ioc (0:ℝ) 1)
include ha hb

theorem den_inc (s : ℝ) :
    1-root B A*s = den true A B s / Stability.norm A B := by
  rw [root,norm_comm B A]
  have hn := norm_pos ha hb
  field_simp
  simp [Stability.norm,den]
  ring

theorem den_dec (s : ℝ) :
    1-root A B*s = den false A B s / Stability.norm A B := by
  rw [root]
  have hn := norm_pos ha hb
  field_simp
  simp [Stability.norm,den]
  ring

theorem plus_arg (s : ℝ) :
    inc (root A B) (root B A) s = arg true A B s := by
  rw [inc,den_inc ha hb,free_eq ha hb,root,arg,div_div_eq_mul_div]
  congr 1
  rw [add_mul,div_mul_cancel₀ _ (norm_pos ha hb).ne',mul_right_comm _ s,
    div_mul_cancel₀ _ (norm_pos ha hb).ne']
  simp [num]; ring

theorem minus_arg (s : ℝ) :
    dec (root A B) s = arg false A B s := by
  rw [dec,den_dec ha hb,root,arg,div_div_eq_mul_div,mul_right_comm _ (1-s),
    div_mul_cancel₀ _ (norm_pos ha hb).ne']
  rfl

theorem plus_slope (s : ℝ) :
    plusSlope (root A B) (root B A) s = det true A B / den true A B s ^ 2 := by
  rw [plusSlope,den_inc ha hb,one_sub_root ha hb,one_sub_root hb ha,norm_comm B A,
    div_pow,div_div_eq_mul_div,← mul_div_mul_comm,← pow_two,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_pos ha hb).ne'),mul_comm B A]
  rfl

theorem minus_slope (s : ℝ) :
    minusSlope (root A B) s = -(det false A B / den false A B s ^ 2) := by
  rw [minusSlope,den_dec ha hb,one_sub_root ha hb,root,div_pow,div_div_eq_mul_div,
    neg_mul,← mul_div_mul_comm,← pow_two,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_pos ha hb).ne'),neg_div,mul_right_comm A]
  rfl

omit ha hb in
theorem gain_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) :
    gain false t (dataTriple z) + gain true t (dataTriple z) = pointI t z := by
  rw [pointI_eq ht,add_comm]
  unfold gain leftCost rightCost plusGain minusGain U W dataTriple
  simp only [mag_div,plus_arg z.2.1.2 z.2.2.2,minus_arg z.2.1.2 z.2.2.2,
    plus_slope z.2.1.2 z.2.2.2,minus_slope z.2.1.2 z.2.2.2,neg_sq]

end ThreeSat.Blind

