module
public import ThreeSat.Reference.Certified
import all ThreeSat.Reference.Certified
public import Mathlib.Data.Int.ModEq
@[expose] public section


/-! Exact signed convolution by polynomial evaluation. The 2052
grid coordinates form 54 shifts of 38 columns. Evaluation modulo
the radix to the power 2052 discards precisely the shifted tails.
A strict coefficient bound makes evaluation injective on the range
used by the product checker. -/

namespace TrackReference.Polynomial
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def poly (B : ℤ) (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * B^i

def delay (k : ℕ) (f : ℕ → ℤ) (i : ℕ) := if i < k then 0 else f (i-k)

def action (w n : ℕ) (r : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ range n, delay (i-i%w) (r (i%w)) j * v i

def condensed (B : ℤ) (w h : ℕ) (r : ℕ → ℕ → ℤ) (v : ℕ → ℤ) :=
  ∑ a ∈ range w, poly B (h*w) (r a) * poly (B^w) h (fun k => v (k*w+a))

theorem poly_succ (B : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    poly B (n+1) f = f 0 + B * poly B n (fun i => f (i+1)) := by
  rw [poly,Finset.sum_range_succ',poly,mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem poly_grow (B : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    poly B n f ≡ poly B (n+1) f [ZMOD B^n] := by
  rw [poly,poly,sum_range_succ,mul_comm (f n)]
  exact Int.modEq_add_fac_self.symm

theorem poly_delay (B : ℤ) (n k : ℕ) (f : ℕ → ℤ) :
    poly B n (delay k f) ≡ B^k * poly B n f [ZMOD B^n] := by
  induction n generalizing k with
  | zero => simp [poly]
  | succ n ih =>
    cases k with
    | zero =>
      have : delay 0 f = f := by funext i; simp [delay]
      simp [this]
    | succ k =>
      have hh : (fun i => delay (k+1) f (i+1)) = delay k f := by
        funext i
        simp [delay]
      rw [poly_succ,show delay (k+1) f 0 = 0 by simp [delay],zero_add,hh,
          pow_succ' B n,pow_succ' B k,mul_assoc]
      exact ((ih k).trans ((poly_grow B n f).mul_left (B^k))).mul_left'

theorem equal_small {B x y : ℤ} (hb : 0 < B) (h : x ≡ y [ZMOD B]) (hxy : |x-y| < B) :
    x = y := by
  obtain ⟨k,hk⟩ := h.symm.dvd
  by_cases hz : k = 0
  · rw [hz,mul_zero] at hk
    omega
  have ha : 1 ≤ |k| := by rw [abs_eq_max_neg]; omega
  have hc := mul_le_mul_of_nonneg_left ha hb.le
  rw [hk,abs_mul,abs_of_pos hb] at hxy
  rw [mul_one] at hc
  exact False.elim ((not_lt_of_ge hc) hxy)

theorem leading (B a b : ℤ) : a+B*b ≡ a [ZMOD B] := Int.modEq_add_fac_self

theorem injective {B : ℤ} (hb : 0 < B) {n : ℕ} {f g : ℕ → ℤ}
    (h : poly B n f ≡ poly B n g [ZMOD B^n])
    (hs : ∀ i < n, |f i-g i| < B) : ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [poly_succ,poly_succ,pow_succ'] at h
    have hh := h.of_dvd (dvd_mul_right B (B^n))
    have h₀ := equal_small hb (((leading B _ _).symm.trans hh).trans (leading B _ _))
        (hs 0 (Nat.zero_lt_succ _))
    rw [h₀] at h
    have ht := Int.ModEq.mul_left_cancel' hb.ne' (Int.ModEq.add_left_cancel' (g 0) h)
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih ht (fun j hj => hs _ (Nat.succ_lt_succ hj)) i (Nat.lt_of_succ_lt_succ hi)

theorem modEq_sum {s : Finset ℕ} {B : ℤ} {f g : ℕ → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD B]) :
    (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [ZMOD B] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem grouped (w h : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range (h*w), f i) = ∑ k ∈ range h, ∑ a ∈ range w, f (k*w+a) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,sum_range_succ]

theorem regroup (B : ℤ) (w h : ℕ) (r : ℕ → ℕ → ℤ) (v : ℕ → ℤ) :
    (∑ i ∈ range (h*w), B^(i-i%w) * poly B (h*w) (r (i%w)) * v i) =
      condensed B w h r v := by
  rw [grouped,Finset.sum_comm,condensed]
  refine Finset.sum_congr rfl fun a ha => ?_
  unfold poly
  rw [mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmod : (k*w+a)%w = a := by
    rw [mul_comm k, Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp ha)]
  rw [hmod,Nat.add_sub_cancel,←pow_mul,mul_comm w k]
  ring

theorem compressed (B : ℤ) (w h : ℕ) (r : ℕ → ℕ → ℤ) (v : ℕ → ℤ) :
    poly B (h*w) (action w (h*w) r v) ≡ condensed B w h r v [ZMOD B^(h*w)] := by
  rw [← regroup]
  have he : poly B (h*w) (action w (h*w) r v) =
      ∑ i ∈ range (h*w), poly B (h*w) (delay (i-i%w) (r (i%w))) * v i := by
    unfold poly action
    simp only [sum_mul]
    rw [sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact modEq_sum (fun i _ => (poly_delay B (h*w) (i-i%w) (r (i%w))).mul_right (v i))

theorem action_bound {w n : ℕ} {r : ℕ → ℕ → ℤ} {v : ℕ → ℤ} {C : ℤ}
    (hw : 0 < w) (hc : 0 ≤ C) (hr : ∀ a < w, ∀ j < n, |r a j| ≤ C)
    (hv : ∀ i < n, |v i| ≤ C) (j : ℕ) (hj : j < n) :
    |action w n r v j| ≤ (n:ℤ)*(C*C) := by
  unfold action
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g := fun _ => C*C) ?_).trans (by simp)
  intro i hi
  rw [abs_mul]
  apply mul_le_mul _ (hv i (mem_range.mp hi)) (abs_nonneg _) hc
  unfold delay
  split
  · simpa using hc
  exact hr _ (Nat.mod_lt i hw) _ (by omega)

end TrackReference.Polynomial
