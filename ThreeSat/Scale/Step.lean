module
public import ThreeSat.Scale.Shift
import all ThreeSat.Scale.Shift
public import ThreeSat.Scale.Differentiation
import all ThreeSat.Scale.Differentiation
public import ThreeSat.Scale.Concentration
import all ThreeSat.Scale.Concentration
@[expose] public section


/-!
A deletion subtracts one primary coordinate, then some edge coordinates.
Only the edge differences need to be controlled under shifts of the law.
-/

open Finset ThreeSat.Discrete Real
open ThreeSat.Matching (unitCount)
open scoped Classical
noncomputable section

namespace ThreeSat.Scale

variable {ι : Type*} [Fintype ι]

def price (h : Vec ι → ℝ) (i : ι) (d x : Vec ι) := h x - h (move (inc i d) x)
def linear (h : Vec ι → ℝ) (i : ι) (d x : Vec ι) :=
  ∑ j, ((inc i d j):ℝ) * Δ j h x
def err (h : Vec ι → ℝ) (i : ι) (d x : Vec ι) := price h i d x - linear h i d x

omit [Fintype ι] in
theorem inc_comm (i j : ι) (d : Vec ι) : inc i (inc j d) = inc j (inc i d) :=
  add_right_comm _ _ _

omit [Fintype ι] in
theorem inc_zero (i : ι) : inc i 0 = unitCount i := zero_add _

theorem err_zero (h : Vec ι → ℝ) (i : ι) (x : Vec ι) : err h i 0 x = 0 := by
  have he : linear h i 0 x = Δ i h x := by
    simp [linear,inc_zero,unitCount]
  rw [err,he,price,inc_zero]
  exact sub_self _

theorem err_succ (h : Vec ι → ℝ) (i j : ι) (d x : Vec ι) :
    err h i (inc j d) x = err h i d x +
      (Δ j h (move (inc i d) x) - Δ j h x) := by
  have he : linear h i (inc j d) x = linear h i d x + Δ j h x := by
    unfold linear
    rw [inc_comm]
    simp only [inc,Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]
    simp [unitCount]
  rw [err,err,he,price,inc_comm,move_inc,Function.comp_apply,price,Δ,Δ]
  ring

def trim (L y : ℝ) := max (-L) (min L y)
omit [Fintype ι] in
theorem trim_range {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : |trim L y| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
omit [Fintype ι] in
theorem trim_eq {L y : ℝ} (h : |y| ≤ L) : trim L y = y := by
  rw [trim,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem trim_residue (L u v : ℝ) :
    |(u-v) - (trim L u - trim L v)| ≤ |u-v| := by
  have he := le_abs_self (u-v)
  have he' := neg_le_abs (u-v)
  rw [abs_le]
  simp only [trim,max_def,min_def]
  split_ifs <;> constructor <;> linarith

variable {P : Law (Vec ι)} {k f : Vec ι → ℝ} {M L r c : ℝ} {G : Vec ι → Prop}

omit [Fintype ι] in
theorem weighted_shift {d : Vec ι} (hL : 0 ≤ L) (hf : ∀ x, |f x| ≤ L)
    (ht : P.tv (P.map (move d)) ≤ r) (k : Vec ι → ℝ) (c : ℝ) :
    |P.E (fun x => k x * (f (move d x) - f x))| ≤
      2*L*(P.E (fun x => |k x-c|) + |c| *r) := by
  have he := P.bounded_diff (P.map (move d)) hL f hf
  rw [abs_sub_comm,Law.E_map] at he
  have hb (x : Vec ι) :
      |(k x-c)*(f (move d x)-f x)| ≤ 2*L*|k x-c| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith only [hf (move d x),hf x])) (abs_nonneg _)
  have he' := (P.E_abs _).trans (P.E_mono hb)
  rw [Law.E_scale] at he'
  have ha : P.E (fun x => k x * (f (move d x)-f x)) =
      P.E (fun x => (k x-c)*(f (move d x)-f x)) +
      c * (P.E (fun x => f (move d x)) - P.E f) := by
    rw [← Law.E_sub,← Law.E_scale,← Law.E_add]
    apply P.E_congr
    intro x
    ring
  rw [ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,mul_add]
  exact add_le_add he' ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left ht (by positivity))) (abs_nonneg _)).trans_eq (by ring))

omit [Fintype ι] in
theorem trimmed_shift {d : Vec ι} (hL : 0 ≤ L)
    (ht : P.tv (P.map (move d)) ≤ r)
    (hg : ∀ x, 0 < P.atom x → G x → |f x| ≤ L ∧ |f (move d x)| ≤ L)
    (hm : ∀ x, 0 < P.atom x → |k x * (f (move d x)-f x)| ≤ M)
    (c : ℝ) :
    |P.E (fun x => k x * (f (move d x)-f x))| ≤
      2*L*(P.E (fun x => |k x-c|) + |c| *r) + M * P.mass (fun x => ¬G x) := by
  let g := fun x => trim L (f x)
  let a := fun x => k x * (f (move d x) - f x)
  let b := fun x => k x * (g (move d x) - g x)
  have he : |P.E b| ≤ _ := weighted_shift hL (f := g) (fun _ => trim_range hL _) ht k c
  have hc : |P.E a - P.E b| ≤ M * P.mass (fun x => ¬G x) := by
    rw [← Law.E_sub,Law.mass,← Law.E_scale]
    apply le_trans (P.E_abs _)
    apply P.E_mono_pos
    intro x hx
    by_cases h : G x
    · simp [a,b,g,trim_eq (hg x hx h).1,trim_eq (hg x hx h).2,h]
    · rw [ind_true h,mul_one]
      unfold a b g
      rw [← mul_sub,abs_mul]
      exact (mul_le_mul_of_nonneg_left (trim_residue L _ _) (abs_nonneg _)).trans
        (by rw [← abs_mul]; exact hm x hx)
  change |P.E a| ≤ _
  linarith only [he,hc,abs_sub_abs_le_abs_sub (P.E a) (P.E b)]

end ThreeSat.Scale
