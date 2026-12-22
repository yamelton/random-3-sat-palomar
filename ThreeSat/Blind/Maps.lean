module
public import ThreeSat.Blind.Function
import all ThreeSat.Blind.Function
@[expose] public section


/-! Real Möbius maps at a variable, with formulas also at vanishing
posterior products. The value true denotes the opposite sign. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def main (b : Bool) (A B : ℝ) := if b then B*(1-A) else A*(1-B)
def shift (b : Bool) (A B : ℝ) := if b then A*B else -(A*(1-B))
def den (b : Bool) (A B t : ℝ) :=
  if b then A+B*(1-A)*(1-t) else B+A*(1-B)*(1-t)
def num (b : Bool) (A B t : ℝ) :=
  if b then A*(1-B*(1-t)) else A*(1-B)*(1-t)
def det (b : Bool) (A B : ℝ) := if b then A*B else A*B*(1-B)
def arg (b : Bool) (A B t : ℝ) := num b A B t / den b A B t

def raw (b : Bool) (A B t : ℝ) := (main b A B)^2 / den b A B t
def mag (b : Bool) (A B t : ℝ) := det b A B ^ 2 / den b A B t ^ 3
def linear (b : Bool) (A B t : ℝ) :=
  (2*main b A B*shift b A B + raw b A B t * num b A B t)/den b A B t

variable {A B t u : ℝ} (ha : A ∈ Icc (0:ℝ) 1) (hb : B ∈ Icc (0:ℝ) 1)
  (ht : t ∈ Ico (0:ℝ) 1)

theorem det_eq (b : Bool) (A B t : ℝ) :
    shift b A B * den b A B t + main b A B * num b A B t =
      if b then det b A B else -(det b A B) := by
  cases b <;> simp only [shift,den,main,num,det,Bool.false_eq_true,↓reduceIte] <;> ring

theorem affine (b : Bool) (A B u : ℝ) : main b (A*(1-u)) B = main b A B + shift b A B*u := by
  cases b <;> simp [main,shift] <;> ring

theorem shifted (b : Bool) (A B t u : ℝ) :
    den b (A*(1-u)) B t = den b A B t - num b A B t*u := by
  cases b <;> simp [den,num] <;> ring

theorem gap (b : Bool) (A B t : ℝ) : den b A B t - num b A B t =
    if b then B*(1-t) else B := by
  cases b <;> simp [den,num] <;> ring

include ha hb ht

theorem den_nn (b : Bool) : 0 ≤ den b A B t := by
  have ha' := sub_nonneg.mpr ha.2
  have hb' := sub_nonneg.mpr hb.2
  have ht' := sub_nonneg.mpr ht.2.le
  have ha0 := ha.1
  have hb0 := hb.1
  unfold den
  split <;> positivity

theorem num_nn (b : Bool) : 0 ≤ num b A B t := by
  unfold num
  split
  · exact mul_nonneg ha.1 (sub_nonneg.mpr (mul_le_one₀ hb.2
      (sub_nonneg.mpr ht.2.le) (sub_le_self _ ht.1)))
  exact mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (sub_nonneg.mpr ht.2.le)

theorem gap_pos (hp : 0 < B) (b : Bool) : 0 < den b A B t - num b A B t := by
  rw [gap]
  split
  · exact mul_pos hp (sub_pos.mpr ht.2)
  exact hp

theorem den_pos (hp : 0 < B) (b : Bool) : 0 < den b A B t :=
  lt_of_le_of_lt (num_nn ha hb ht b) (sub_pos.mp (gap_pos ha hb ht hp b))

theorem arg_ok (hp : 0 < B) (b : Bool) : arg b A B t ∈ Ico (0:ℝ) 1 :=
  ⟨div_nonneg (num_nn ha hb ht b) (den_nn ha hb ht b),
    (div_lt_one (den_pos ha hb ht hp b)).mpr (sub_pos.mp (gap_pos ha hb ht hp b))⟩

theorem mag_nn (b : Bool) : 0 ≤ mag b A B t :=
  div_nonneg (sq_nonneg _) (pow_nonneg (den_nn ha hb ht b) _)

theorem den_factor (hp : 0 < B) (b : Bool) (u : ℝ) :
    den b (A*(1-u)) B t = den b A B t * (1-arg b A B t*u) := by
  rw [shifted,arg,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ (den_pos ha hb ht hp b).ne']

theorem raw_expansion (b : Bool) (hu : u ∈ Icc (0:ℝ) 1) :
    raw b (A*(1-u)) B t = raw b A B t + linear b A B t * u +
      mag b A B t * (u^2 / (1-arg b A B t*u)) := by
  rcases hb.1.eq_or_lt with hz|hz
  · subst B
    cases b
    · rcases ha.1.eq_or_lt with h|h
      · subst A; simp [raw,main,shift,den,num,linear,mag,det]
      have ht' := sub_pos.mpr ht.2
      rcases hu.2.eq_or_lt with h'|h'
      · subst u; simp [raw,main,shift,den,num,linear,mag,det]; field_simp; ring
      have uh := sub_pos.mpr h'
      simp only [raw,main,shift,den,num,linear,mag,det,Bool.false_eq_true,↓reduceIte,
        sub_zero,mul_zero,zero_mul,zero_div,zero_add,zero_pow (by decide : 2 ≠ 0)]
      field_simp; ring
    simp [raw,main,shift,den,num,linear,mag,det]
  have hd := den_pos ha hb ht hz b
  have hg := denom (arg_ok ha hb ht hz b) hu
  have he : (shift b A B * den b A B t + main b A B * num b A B t)^2 =
      det b A B ^ 2 := by rw [det_eq]; split <;> ring
  have hn := mul_pos hd hg
  rw [arg,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hd.ne'] at hn
  rw [raw,affine,shifted,linear,raw,mag,← he,arg]
  rw [show 1-num b A B t/den b A B t*u =
    (den b A B t-num b A B t*u)/den b A B t by field_simp]
  rw [div_div_eq_mul_div,div_eq_iff hn.ne',add_mul,mul_assoc _ _ (den b A B t - _),
    div_mul_cancel₀ _ hn.ne']
  field_simp [hd.ne']
  ring

end ThreeSat.Blind
