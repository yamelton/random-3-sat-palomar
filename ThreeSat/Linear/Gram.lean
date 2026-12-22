module
public import SatPos
import all SatPos
public import ThreeSat.Linear.Split
import all ThreeSat.Linear.Split
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section


/-! Recognition of positive semidefinite forms over the reals.
The approximation error and the errors of preceding quadrature and
matrix operations are absorbed by the same diagonal margin. -/
open Finset

namespace ThreeSat.Linear


noncomputable section

abbrev Mat := ℕ → ℕ → ℝ
abbrev Vec := ℕ → ℝ

def quad (n : ℕ) (H : Mat) (y : Vec) :=
  ∑ i ∈ range n, ∑ j ∈ range n, H i j * y i * y j
def len (n : ℕ) (y : Vec) := ∑ i ∈ range n, (y i)^2
def eye (s : ℝ) (i j : ℕ) := if i=j then s else 0
def gramForm (n : ℕ) (f : Mat) (i j : ℕ) :=
  ∑ l ∈ range n, f i l * f j l
def Good (n : ℕ) (H : Mat) := ∀ y, 0 ≤ quad n H y

theorem quad_add (n : ℕ) (A B : Mat) (y : Vec) :
    quad n (fun i j => A i j+B i j) y = quad n A y + quad n B y := by
  simp only [quad,add_mul,sum_add_distrib]

theorem quad_sub (n : ℕ) (A B : Mat) (y : Vec) :
    quad n (fun i j => A i j-B i j) y = quad n A y - quad n B y := by
  simp only [quad,sub_mul,sum_sub_distrib]

theorem quad_mul (n : ℕ) (c : ℝ) (A : Mat) (y : Vec) :
    quad n (fun i j => c*A i j) y = c*quad n A y := by
  simp only [quad,mul_assoc,mul_sum]

theorem quad_eye (n : ℕ) (s : ℝ) (y : Vec) :
    quad n (eye s) y = s*len n y := by
  simp only [quad,eye,len,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi (by intro j _ hj; simp [Ne.symm hj]),if_pos rfl]
  ring

theorem quad_rank (n : ℕ) (f y : Vec) :
    quad n (fun i j => f i * f j) y = (∑ i ∈ range n, f i*y i)^2 := by
  rw [sq,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quad_sum (n : ℕ) {α : Type*} (s : Finset α) (A : α → Mat) (y : Vec) :
    quad n (fun i j => ∑ a ∈ s, A a i j) y = ∑ a ∈ s, quad n (A a) y := by
  simp only [quad,sum_mul]
  rw [sum_comm (s:=s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem quad_gram (n : ℕ) (f : Mat) : Good n (gramForm n f) := by
  intro y
  rw [show gramForm n f = fun i j => ∑ k ∈ range n, f i k * f j k from rfl,
    quad_sum n _ (fun k i j => f i k*f j k)]
  exact sum_nonneg fun k _ => (quad_rank n (fun i => f i k) y).symm ▸ sq_nonneg _

theorem quad_big (n : ℕ) (e : ℝ) (H : Mat)
    (h : ∀ i < n, ∀ j < n, |H i j| ≤ e) (y : Vec) :
    |quad n H y| ≤ n*e*len n y := by
  have he (i j : ℕ) (hi : i ∈ range n) (hj : j ∈ range n) :
      |H i j * y i * y j| ≤ e/2 * ((y i)^2+(y j)^2) := by
    have hh := h _ (mem_range.mp hi) _ (mem_range.mp hj)
    rw [abs_mul,abs_mul,mul_assoc]
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    have hw : 0 ≤ e := (abs_nonneg _).trans hh
    linarith only [mul_nonneg hw (sq_nonneg (|y i|-|y j|)),congrArg (fun z => e*z)
      (sq_abs (y i)),congrArg (fun z => e*z) (sq_abs (y j))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    fun i hi => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j hj => he i j hi hj)).trans_eq ?_)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,len]
  ring

theorem of_approx {n : ℕ} {e s : ℝ} {H F : Mat}
    (h : ∀ i < n, ∀ j < n, |H i j - gramForm n F i j - eye s i j| ≤ e)
    (hs : n*e ≤ s) : Good n H := by
  intro y
  have hh := abs_le.mp (quad_big n e _ h y)
  rw [quad_sub n (fun i j => H i j-gramForm n F i j) (eye s),
    quad_sub,quad_eye] at hh
  have hw : 0 ≤ len n y := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hh.1,quad_gram n F y,mul_le_mul_of_nonneg_right hs hw]

end
end ThreeSat.Linear

