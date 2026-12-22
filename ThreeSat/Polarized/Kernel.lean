module
public import ThreeSat.Mellin.Real
import all ThreeSat.Mellin.Real
@[expose] public section


/-! A positive expansion of the two-field kernel. A finite polynomial
is viewed as a linear functional of an array of coefficients. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind ThreeSat.Mellin


def ratio (u w a : ℝ) := (w+free u w*a)/(1-u*a)
def row (u w a : ℝ) (j : ℕ) := free u w/(1-u*a)*ratio u w a^j

def hvec (j : ℕ) : ℝ := 28*(0:ℝ)^j+69*(9/20:ℝ)^j+3
def target (u w : ℝ) (j : ℕ) :=
  28*row u w 0 j + 69*row u w (9/20) j + 3*row u w 1 j

theorem hpos (j : ℕ) : 0 < hvec j := by unfold hvec; positivity
theorem hmin (j : ℕ) : 3 ≤ hvec j := le_add_of_nonneg_left (by positivity)

variable {u w a : ℝ} (h : Legal u w) (ha : a ∈ Icc (0:ℝ) 1)
include h ha

theorem rden : 0 < 1-u*a :=
  sub_pos.mpr (Stability.mul_mem h.first ha).2

theorem ratio_ok : ratio u w a ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg h.right (mul_nonneg h.free_pos.le ha.1)) (rden h ha).le,
    (div_le_one (rden h ha)).mpr ?_⟩
  unfold free
  linarith only [mul_le_of_le_one_right h.w_gap.le ha.2]

theorem row_ok (j : ℕ) : row u w a j ∈ Icc (0:ℝ) 1 := by
  have hr := ratio_ok h ha
  have hd := rden h ha
  unfold row
  exact ⟨mul_nonneg (div_nonneg h.free_pos.le hd.le) (pow_nonneg hr.1 _),
    mul_le_one₀ ((div_le_one hd).mpr (by unfold free; linarith only [mul_le_of_le_one_right h.left ha.2,h.right])) (pow_nonneg hr.1 _)
        (pow_le_one₀ hr.1 hr.2)⟩

theorem row_anti : Antitone (row u w a) := fun _ _ hij =>
  mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (ratio_ok h ha).1 (ratio_ok h ha).2 hij)
      (div_nonneg h.free_pos.le (rden h ha).le)

theorem row_start : row u w a 0 = free u w + u*a*row u w a 0 := by
  have hd := rden h ha
  simp only [row,pow_zero]
  field_simp
  ring

theorem row_step (j : ℕ) :
    row u w a (j+1) = u*a * row u w a (j+1) + (w+free u w*a)*row u w a j := by
  have hd := rden h ha
  rw [row,row,pow_succ,← sub_eq_iff_eq_add',← one_sub_mul]
  unfold ratio
  field_simp

omit ha
theorem targ_range (j : ℕ) : target u w j ∈ Icc (0:ℝ) 100 := by
  have a := row_ok h (show (0:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) j
  have b := row_ok h (show (9/20:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) j
  have c := row_ok h (show (1:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) j
  unfold target; constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

theorem targ_anti : Antitone (target u w) := by
  intro i j hij
  unfold target
  gcongr <;> exact row_anti h (by constructor <;> norm_num) hij

def series (u w : ℝ) : ℕ → Array2 → ℝ
  | 0,_ => 0
  | n+1,d => free u w * d 0 0 + series u w n (fun i j =>
      u*d (i+1) j + w*d i (j+1) + free u w*d (i+1) (j+1))

theorem series_mono (n : ℕ) {d e : Array2} (he : ∀ i j, d i j ≤ e i j) :
    series u w n d ≤ series u w n e := by
  induction n generalizing d e with
  | zero => simp [series]
  | succ n ih =>
    rw [series,series]
    have := h.free_pos
    have := h.left
    have := h.right
    refine add_le_add (by gcongr; exact he _ _) (ih ?_)
    intro i j
    gcongr <;> apply he

omit h

theorem series_lin (n : ℕ) (u w a b : ℝ) (d e : Array2) :
    series u w n (fun i j => a*d i j+b*e i j) = a*series u w n d+b*series u w n e := by
  induction n generalizing d e with
  | zero => simp [series]
  | succ n ih =>
    simp only [series]
    have ho := ih (fun i j => u*d (i+1) j + w*d i (j+1) + free u w*d (i+1) (j+1))
      (fun i j => u*e (i+1) j + w*e i (j+1) + free u w*e (i+1) (j+1))
    have hg : (fun i j => u*(a*d (i+1) j + b*e (i+1) j) +
        w*(a*d i (j+1) + b*e i (j+1)) + free u w*(a*d (i+1) (j+1) + b*e (i+1) (j+1))) =
      (fun i j => a*(u*d (i+1) j + w*d i (j+1) + free u w*d (i+1) (j+1)) +
        b*(u*e (i+1) j + w*e i (j+1) + free u w*e (i+1) (j+1))) := by funext i j; ring
    rw [hg,ho]; ring

theorem series_swap (n : ℕ) (u w : ℝ) (d : Array2) :
    series u w n d = series w u n (fun i j => d j i) := by
  induction n generalizing d with
  | zero => simp [series]
  | succ n ih =>
    rw [series,series,ih,show free w u = free u w by unfold free; ring]
    congr 2
    funext i j
    ring

end ThreeSat.Polarized
