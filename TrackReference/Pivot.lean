module
public import TrackPower.Window
import all TrackPower.Window
@[expose] public section


namespace TrackReference.Windows
open ThreeSat
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def natPivot (x : ℕ) : ℕ → ℕ :=
  Nat.rec (Nat.pow 2 (Nat.succ (Nat.div (Nat.log2 x) 2)))
    (fun _ t => Nat.div (Nat.add t (Nat.div x t)) 2)

theorem natPivot_eq (x j : ℕ) :
    (natPivot x j : ℤ) = Linear.pivot x j := by
  induction j with
  | zero =>
    simp [natPivot,Linear.pivot]
    rfl
  | succ j ih =>
    change (((natPivot x j+x/natPivot x j)/2 : ℕ) : ℤ) = _
    rw [Linear.pivot,Int.natCast_ediv,Int.natCast_add,Int.natCast_ediv,ih]
    rfl

def hi (x : ℕ) :=
  let v := Nat.succ (natPivot x 11)
  Bool.rec (motive := fun _ => ℕ) (Nat.succ x) v (Nat.ble x (Nat.mul v v))

theorem highRoot_eq (x : ℕ) :
    (hi x : ℤ) = Prior.highRoot x := by
  let v := Nat.succ (natPivot x 11)
  have he : (v : ℤ) = Linear.pivot x 11 + 1 := by rw [show v = _ from rfl,Int.natCast_succ,natPivot_eq]
  rw [Prior.highRoot]
  simp only [← he,Nat.cast_nonneg,true_and,← Int.natCast_mul,Int.ofNat_le]
  change ((Bool.rec (motive := fun _ => ℕ) (Nat.succ x) v (Nat.ble x (v*v))) : ℤ) = _
  cases h : Nat.ble x (v*v) with
  | false =>
    rw [if_neg (show ¬ x ≤ v*v by rw [← Nat.ble_eq,h]; decide)]
    rfl
  | true =>
    rw [if_pos (Nat.ble_eq.mp h)]

end TrackReference.Windows
