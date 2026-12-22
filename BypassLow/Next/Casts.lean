module
public import BypassLow.Next.Numbers
import all BypassLow.Next.Numbers
public import TrackBatch.PriceCasts
import all TrackBatch.PriceCasts
public import TrackBatch.PriceAlgebra
import all TrackBatch.PriceAlgebra
@[expose] public section


/-! The guard is checked in both representations. Both branches, including
the default cost when the bracket fails, agree as integers. -/
set_option Elab.async false
set_option maxHeartbeats 160000
namespace BypassNext.Prices
open ThreeSat.Profile (normalCost sharedCost newton)
open BypassNext.Profile
open TrackBatch.Prices (ceilCost ceil_eq root root_eq Rule lift lift_total total_append
  denom allRows total isSeven)

theorem mix_eq {D s A B q : Nat} (j : Nat) (hd : 0 < D) (hs : s ≤ 20)
    (ha : A ≤ D) (hb : B ≤ D) (hq : q ≤ D) :
    (mix D s A B q j : Int) = joint D s A B q j := by
  have ea := Nat.mul_le_mul hs ha
  have eq := Nat.mul_le_mul hs hq
  have ev : s*(q+1) ≤ 20*D+s*D := by
    rw [Nat.mul_add, Nat.mul_one]
    have hl := Nat.mul_le_mul_left s hq
    omega
  change ((338 * ceilCost (20*A*B) (B*(20*D-s*A)) (s*A*(D-B)+20*B*D) j +
      171 * ceilCost (20*(q+1)) (20*D-s*q) (20*D+s*D-s*(q+1)) j : Nat) : Int) = _
  rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,ceil_eq,ceil_eq]
  rw [Int.natCast_mul B, Int.ofNat_sub ea,
      Int.natCast_add (s*A*(D-B)), Int.natCast_mul (s*A), Int.ofNat_sub hb,
      Int.ofNat_sub eq, Int.ofNat_sub ev, Int.natCast_add (20*D), Int.natCast_mul s D,
      Int.add_sub_assoc]
  unfold joint normalCost sharedCost
  rw [Int.mul_sub (s:Int) (D:Int) ((q:Int)+1)]
  rfl

private def priceWith (r : Int → Nat → Int) (D A B : Int) (j : Nat) : Int :=
  let q := r (A*B) 10
  if 0 ≤ q ∧ q*q ≤ A*B ∧ A*B ≤ (q+1)*(q+1) then
    528*joint D 17 A B q j + 462*joint D 10 A B q j + 10*joint D 0 A B q j
  else 10^12

private theorem priceWith_eq : price = priceWith newton := rfl

private theorem priceSum {D A B : Nat} (j q : Nat) (hd : 0 < D) (ha : A ≤ D) (hb : B ≤ D)
    (hqq : q*q ≤ A*B) :
    ((528*mix D 17 A B q j + 462*mix D 10 A B q j + 10*mix D 0 A B q j : Nat) : Int) =
      528*joint D 17 A B q j + 462*joint D 10 A B q j + 10*joint D 0 A B q j := by
  have hqd := Nat.mul_self_le_mul_self_iff.mp (Nat.le_trans hqq (Nat.mul_le_mul ha hb))
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
    mix_eq j hd (by decide) ha hb hqd, mix_eq j hd (by decide) ha hb hqd,
    mix_eq j hd (by decide) ha hb hqd]
  rfl

private theorem guards (q A B : Nat) :
    (0 ≤ (q:Int) ∧ (q:Int)*q ≤ (A:Int)*B ∧
        (A:Int)*B ≤ ((q:Int)+1)*((q:Int)+1)) ↔
      (Nat.ble (q*q) (A*B) && Nat.ble (A*B) ((q+1)*(q+1))) = true := by
  simp only [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨fun h => ⟨Int.ofNat_le.mp h.2.1, Int.ofNat_le.mp h.2.2⟩,
    fun h => ⟨Int.ofNat_zero_le q, Int.ofNat_le.mpr h.1, Int.ofNat_le.mpr h.2⟩⟩

private theorem guarded (g : Bool) (p : Prop) [Decidable p] (x : Nat) (y : Int)
    (hp : p ↔ g = true) (h : p → (x:Int) = y) :
    ((bif g then x else 1000000000000 : Nat) : Int) = if p then y else 10^12 := by
  by_cases hp' : p
  · rw [hp.mp hp', cond_true, if_pos hp']
    exact h hp'
  · have hg : g = false := Bool.eq_false_iff.mpr (fun he => hp' (hp.mpr he))
    rw [hg,cond_false,if_neg hp']
    decide +kernel

private theorem cost_aux (r : Int → Nat → Int) {D A B : Nat} (j q : Nat) (hd : 0 < D) (ha : A ≤ D) (hb : B ≤ D) :
    r ((A:Int)*B) 10 = q →
    ((bif Nat.ble (q*q) (A*B) && Nat.ble (A*B) ((q+1)*(q+1)) then
          528*mix D 17 A B q j + 462*mix D 10 A B q j + 10*mix D 0 A B q j
          else 1000000000000 : Nat) : Int) = priceWith r D A B j := by
  intro hq
  unfold priceWith
  rw [hq]
  exact guarded _ _ _ _ (guards q A B) (fun h => priceSum j q hd ha hb (Int.ofNat_le.mp h.2.1))

theorem cost_eq {D A B : Nat} (j : Nat) (hd : 0 < D) (ha : A ≤ D) (hb : B ≤ D) :
    (cost D A B j : Int) = price D A B j :=
  by rw [priceWith_eq]; exact cost_aux newton j (root (A*B) 10) hd ha hb (root_eq _ _).symm

theorem lift_both (p : Rule) (D j : Nat) (hd : 0 < D) (hp : ∀ a ∈ p, a.1 ≤ D) :
    (subtotal D p p j : Int) = totalPrice D (lift p) j := by
  apply lift_total
  intro a ha
  apply lift_total
  intro b hb
  exact cost_eq j hd (hp a ha) (hp b hb)

def Cert (p : Rule) (f : Nat → Nat) :=
  ∀ j < 9, subtotal denom p allRows j = f j

theorem fromCheck {p : Rule} {f : Nat → Nat}
    (h : check (subtotal denom p allRows) f = true) : Cert p f := by
  simp only [check, TrackBatch.Prices.check, isSeven, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  intro j hj
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | _+9 => omega

theorem combine {p q : Rule} {f g : Nat → Nat} (h : Cert p f) (k : Cert q g) :
    Cert (p ++ q) (fun j => f j + g j) := by
  intro j hj
  dsimp only
  rw [← h j hj, ← k j hj]
  exact total_append _ _ _

#print axioms lift_both
end BypassNext.Prices
