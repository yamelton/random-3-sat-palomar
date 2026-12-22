module
public import TrackPower.Coarse
import all TrackPower.Coarse
@[expose] public section


namespace TrackPower.Moment
open ThreeSat Packet Enclosure

def price (p : List Ends) (v : Mark × List Ends) := innerB (axis right p) v.1 v.2

def bound (x : B) (a b : ℕ) := Nat.ble ((x.c.p+x.e)*a) (b*d+x.c.n*a)

theorem bound_iff (x : B) (a b : ℕ) :
    bound x a b = true ↔ x.val.hi * a ≤ b * D := by
  rw [bound,Nat.ble_eq,← Int.ofNat_le]
  simp only [Int.natCast_add,Int.natCast_mul,cast_d,B.val,TrackStability.Z.val,Box.hi]
  rw [show (x.c.p:ℤ) - x.c.n + x.e = (x.c.p:ℤ) + x.e - x.c.n by ring,
      sub_mul,sub_le_iff_le_add]

theorem sufficient (p : List Ends) (t : List (List Ends)) (v : List B)
    (e : Prior.initial = restore p t)
    (h : validTable left.size right.size p t = true)
    (r : (left.toList.zip t).map (price p) = v)
    (h₁ : bound (massB (axis right p)) (10^6) 254690 = true)
    (h₂ : bound (acc v) (10^10) 1990851100 = true) :
    decide (Prior.coarse Prior.initial left right = true) = true := by
  apply decide_eq_true
  rw [e,Prior.coarse]
  apply decide_eq_true
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  rw [← massB_eq _ _ _ hp,← allB_eq _ _ _ _ h]
  rw [bound_iff] at h₁ h₂
  rw [← r] at h₂
  change _ ∧ ((acc ((left.toList.zip t).map (price p))).val.hi*10^10 ≤ 1990851100*D)
  exact ⟨by simpa only [Int.natCast_pow,Nat.cast_ofNat] using h₁,
    by simpa only [Int.natCast_pow,Nat.cast_ofNat] using h₂⟩

end TrackPower.Moment

