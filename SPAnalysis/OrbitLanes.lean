module
public import SPAnalysis.OrbitGrid
import all SPAnalysis.OrbitGrid
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section


namespace SPA.Global.PackedMap
open Finset

/-- The first n base-B digits, least significant first. -/
def encode (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, d => d 0+B*encode B n (fun i => d (i+1))

def lane (B p i : ℕ) := p/B^i%B

theorem lane_encode {B n : ℕ} (hB : 0<B) (d : ℕ → ℕ) (range : ∀ i < n, d i < B)
    (i : ℕ) (hi : i < n) : lane B (encode B n d) i=d i := by
  induction n generalizing i d with
  | zero => omega
  | succ n ih =>
    have d0 := range 0 (by omega)
    cases i with
    | zero => simp [lane,encode,Nat.mod_eq_of_lt d0]
    | succ i =>
      have rest := ih (fun j => d (j+1)) (fun j hj => range (j+1) (by omega)) i (by omega)
      unfold lane at *
      rw [encode,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt d0,zero_add]
      exact rest

theorem encode_sum (B n cols : ℕ) (v : ℕ → ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ j ∈ range cols,encode B n (a j)*v j)=
    encode B n (fun i => ∑ j ∈ range cols,a j i*v j) := by
  induction n generalizing a with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    rw [ih (fun j i => a j (i+1))]

/-- The guard in the packed computation suffices for each individual digit,
even when the positive and negative sums are accumulated separately. -/
theorem dot_no_carry {B n cols m : ℕ} (hB : 0<B) (v : ℕ → ℕ) (a : ℕ → ℕ → ℕ)
    (span : ℕ → ℕ) (av : ∀ j < cols, ∀ i < n, a j i ≤ span j)
    (vv : ∀ j < cols, v j≤m) (guarded : m*(∑ j ∈ range cols,span j)<B)
    (i : ℕ) (hi : i < n) :
    lane B (∑ j ∈ range cols,encode B n (a j)*v j) i=∑ j ∈ range cols,a j i*v j := by
  rw [encode_sum]
  apply lane_encode hB _ _ i hi
  intro r hr
  apply lt_of_le_of_lt _ guarded
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm m]
  exact Nat.mul_le_mul (av j (Finset.mem_range.mp hj) r hr) (vv j (Finset.mem_range.mp hj))

theorem encode_split (B l n : ℕ) (d : ℕ → ℕ) :
    encode B (l+n) d=encode B l d+B^l*encode B n (fun j => d (l+j)) := by
  induction l generalizing d with
  | zero => simp [encode]
  | succ l ih =>
    rw [Nat.succ_add,encode,ih (fun j => d (j+1)),encode,pow_succ]
    have eqn : (fun j => d ((l+j)+1)) = (fun j => d (l+1+j)) := by funext j; congr 1; omega
    rw [eqn]
    ring

end SPA.Global.PackedMap
