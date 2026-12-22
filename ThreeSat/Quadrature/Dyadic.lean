module
public import ThreeSat.Quadrature.Rule
import all ThreeSat.Quadrature.Rule
@[expose] public section


/-! Split a residual signed rule into dyadic cells. The test on every
cell incurs the same approximation error even at the smallest scales. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Quadrature

open ThreeSat.Tree


def valid (D : ℤ) (L : Rule) : Bool :=
  L.all fun p => decide (0 ≤ p.1 ∧ p.1 ≤ D)
def high (D : ℤ) (L : Rule) := L.filter fun p => decide (D < 2*p.1)
def dilate (p : Point) : Point := (2*p.1,p.2)
def low (D : ℤ) (L : Rule) : Rule :=
  (L.filter fun p => decide (2*p.1 ≤ D)).map dilate
def cost (D : ℤ) (n : ℕ) : ℕ → Rule → ℤ
  | 0,L => variation L
  | k+1,L => localCost D n (high D L) + cost D n k (low D L)

variable {D : ℤ} {L : Rule}

theorem mem_ok (h : valid D L) {p : Point} (hp : p ∈ L) :
    0 ≤ p.1 ∧ p.1 ≤ D := of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem low_ok (h : valid D L) : valid D (low D L) := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hq
  have hn := mem_ok h h₁
  apply decide_eq_true
  change 0 ≤ 2*q.1 ∧ 2*q.1 ≤ D
  exact ⟨by omega, of_decide_eq_true h₂⟩

theorem high_ok (h : valid D L) : fits D (high D L) := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hp
  exact ⟨(of_decide_eq_true h₂).le,(mem_ok h h₁).2⟩

theorem split (D : ℤ) (L : Rule) (f : ℝ → ℝ) :
    eval D L f = eval D (high D L) f + eval D (low D L) (fun x => f (1/2*x)) := by
  induction L with
  | nil => simp [low,high]
  | cons p L ih =>
    rw [eval_cons,ih]
    by_cases h : D < 2*p.1
    · simp [high,low,h,not_le.mpr h,add_assoc]
    have he : (1:ℝ)/2*((2:ℤ)*p.1:ℤ)/D = p.1/D := by push_cast; ring
    simp only [low,high,List.filter_cons,h,le_of_not_gt h,decide_true,decide_false,
      Bool.false_eq_true,if_false,if_true,List.map_cons,eval_cons,dilate]
    rw [← mul_div_assoc,he]
    ring

theorem cost_bound {M : ℝ} {f : ℝ → ℝ} (hd : 0 < D) (h : valid D L) (hf : Test f M)
    (n k : ℕ) : |eval D L f| ≤ (cost D n k L:ℝ)*M := by
  induction k generalizing f L with
  | zero =>
    rw [cost]
    refine eval_le L fun p hp => hf.bound ?_
    have he := mem_ok h hp
    have hh : (0:ℝ) < D := by exact_mod_cast hd
    exact ⟨div_nonneg (by exact_mod_cast he.1) hh.le,
      (div_le_one hh).mpr (by exact_mod_cast he.2)⟩
  | succ k ih =>
    rw [split,cost,Int.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (sound hd (high_ok h) hf.localize n)
      (ih (low_ok h) (hf.scale (by constructor <;> norm_num))))

def opposite (L : Rule) : Rule := L.map fun p => (p.1,-p.2)

theorem opposite_eval (D : ℤ) (L : Rule) (f : ℝ → ℝ) :
    eval D (opposite L) f = -eval D L f := by
  induction L with
  | nil => simp [opposite]
  | cons p L ih =>
    rw [show opposite (p::L) = (p.1,-p.2)::opposite L from rfl,eval_cons,eval_cons,ih]
    simp
    ring

def check (D : ℤ) (n k : ℕ) (C : ℤ) (L R : Rule) :=
  let Z := L++opposite R
  valid D Z && decide (cost D n k Z ≤ C)

theorem check_bound {M : ℝ} {f : ℝ → ℝ} {R : Rule} {n k : ℕ} {C : ℤ}
    (hd : 0 < D) (hc : check D n k C L R) (hf : Test f M) :
    |eval D L f - eval D R f| ≤ (C:ℝ)*M := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have he := (cost_bound hd hc.1 hf n k).trans
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hc.2) hf.pos)
  simpa only [eval_append,opposite_eval,sub_eq_add_neg] using he

end ThreeSat.Quadrature
