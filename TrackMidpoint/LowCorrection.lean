module
public import TrackMidpoint.Tiles
import all TrackMidpoint.Tiles
@[expose] public section


/-! Signed inner products of a pair of rows and a pair of weighted rows.
Use one common bias per retained entry and prove the unsigned arithmetic
fits inside a single 128-bit lane. -/
namespace TrackMidpoint.Low
open TrackBatch Radix TrackPower.Dense Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def total (r : Nat) (x y : Nat → Nat) := ∑ k ∈ range r, (x k + y k)
def product (r : Nat) (x y u v : Nat → Nat) := ∑ k ∈ range r, (x k * u k + y k * v k)

def entry (r : Nat) (x y u v : Nat → Nat) :=
  product r x y u v + Lanes.bias r - (2^47 * total r u v + 2^65 * total r x y)

theorem bias_eq (r : Nat) : Lanes.bias r = 2^127 + r*2^113 := by
  change 2^127 + (r <<< 113) = _
  rw [Nat.shiftLeft_eq]

theorem total_le {r c : Nat} {x y : Nat → Nat} (hr : r ≤ 2600)
    (hx : ∀ k < r, x k ≤ c) (hy : ∀ k < r, y k ≤ c) :
    total r x y ≤ 2600*(c+c) := by
  calc
    _ ≤ ∑ _ ∈ range r, (c+c) :=
      sum_le_sum fun k hk => Nat.add_le_add (hx k (mem_range.mp hk)) (hy k (mem_range.mp hk))
    _ = r*(c+c) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hr

theorem product_le {r : Nat} {x y u v : Nat → Nat} (hr : r ≤ 2600)
    (hx : ∀ k < r, x k ≤ 2^48) (hy : ∀ k < r, y k ≤ 2^48)
    (hu : ∀ k < r, u k ≤ 2^66) (hv : ∀ k < r, v k ≤ 2^66) :
    product r x y u v ≤ 2600*(2^48*2^66+2^48*2^66) :=
  total_le (x:=fun k => x k*u k) (y:=fun k => y k*v k) hr
    (fun k hk => Nat.mul_le_mul (hx k hk) (hu k hk))
    (fun k hk => Nat.mul_le_mul (hy k hk) (hv k hk))

theorem correction_le {r : Nat} {x y u v : Nat → Nat} (hr : r ≤ 2600)
    (hx : ∀ k < r, x k ≤ 2^48) (hy : ∀ k < r, y k ≤ 2^48)
    (hu : ∀ k < r, u k ≤ 2^66) (hv : ∀ k < r, v k ≤ 2^66) :
    2^47 * total r u v + 2^65 * total r x y ≤ product r x y u v + Lanes.bias r := by
  have hc : 2^47 * total r u v + 2^65 * total r x y ≤ 2^127 :=
    le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (total_le hr hu hv))
      (Nat.mul_le_mul_left _ (total_le hr hx hy))) (by decide)
  rw [bias_eq]
  omega

theorem entry_lt {r : Nat} {x y u v : Nat → Nat} (hr : r ≤ 2600)
    (hx : ∀ k < r, x k ≤ 2^48) (hy : ∀ k < r, y k ≤ 2^48)
    (hu : ∀ k < r, u k ≤ 2^66) (hv : ∀ k < r, v k ≤ 2^66) :
    entry r x y u v < 2^128 := by
  have hp := product_le hr hx hy hu hv
  have he : product r x y u v + (2^127 + r*2^113) < 2^128 :=
    lt_of_le_of_lt (Nat.add_le_add hp (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _))
      (by decide)
  rw [entry,bias_eq]
  exact lt_of_le_of_lt (Nat.sub_le _ _) he

theorem entry_eq {r : Nat} {x y u v : Nat → Nat} (hr : r ≤ 2600)
    (hx : ∀ k < r, x k ≤ 2^48) (hy : ∀ k < r, y k ≤ 2^48)
    (hu : ∀ k < r, u k ≤ 2^66) (hv : ∀ k < r, v k ≤ 2^66) :
    (entry r x y u v : Int)-2^127 =
      ∑ k ∈ range r, (((x k:Int)-2^47)*((u k:Int)-2^65)+
        ((y k:Int)-2^47)*((v k:Int)-2^65)) := by
  have he := correction_le hr hx hy hu hv
  rw [entry,Nat.cast_sub he,bias_eq]
  calc
    _ = (∑ k ∈ range r, ((x k:Int)*u k+(y k:Int)*v k)) + (r:Int)*2^113 -
        (2^47*(∑ k ∈ range r, ((u k:Int)+v k)) +
         2^65*(∑ k ∈ range r, ((x k:Int)+y k))) := by
      unfold product total
      push_cast
      ring
    _ = _ := by
      rw [show (r:Int)*2^113 = ∑ _k ∈ range r, (2^113:Int) by simp]
      simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring

#print axioms entry_eq
end TrackMidpoint.Low
