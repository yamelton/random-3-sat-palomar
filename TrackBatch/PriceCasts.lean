module
public import TrackBatch.PriceNumbers
import all TrackBatch.PriceNumbers
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 80000

/-! The auxiliary natural computations implement the original integer
prices. We keep the original guard, including the fallback branch, and
identify the Newton iteration itself rather than only its postcondition. -/
namespace TrackBatch.Prices
open ThreeSat.Profile

private theorem level_aux (x a : Nat) :
    (bif Nat.ble (2^(2*a)) x && !(Nat.ble (2^(2*(a+1))) x)
          then a else x.log2 / 2) = x.log2 / 2 := by
  cases h : Nat.ble (2^(2*a)) x && !(Nat.ble (2^(2*(a+1))) x) with
  | false => rfl
  | true =>
    have h₁ : 2^(2*a) ≤ x := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1
    have h₂ : x < 2^(2*(a+1)) := by
      have hh := (Bool.and_eq_true_iff.mp h).2
      apply Nat.lt_of_not_ge
      intro he
      rw [Nat.ble_eq_true_of_le he] at hh
      contradiction
    have hx : x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h₁)
    change a = x.log2 / 2
    have h₃ := (Nat.le_log2 hx).mpr h₁
    have h₄ := (Nat.log2_lt hx).mpr h₂
    omega

theorem level_eq (x : Nat) : level x = x.log2 / 2 := level_aux x (propose x)

theorem root_eq (x k : Nat) : (root x k : Int) = newton x k := by
  induction k with
  | zero =>
    change ((2^(level x+1) : Nat) : Int) = (2:Int)^(x.log2/2+1)
    rw [level_eq,Int.natCast_pow]
    rfl
  | succ k ih =>
    rw [newton, ← ih]
    rfl

theorem ceil_eq (u v w j : Nat) : (ceilCost u v w j : Int) = ceilingCost u v w j := by
  change ((1000000*u*v^j/w^(j+1)+1 : Nat) : Int) = _
  rw [Int.natCast_add, Int.natCast_ediv, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
  rfl

theorem mix_eq {D s A B q : Nat} (j : Nat) (hd : 0 < D) (hs : s ≤ 20)
    (ha : A ≤ D) (hb : B ≤ D) (hq : q ≤ D) :
    (mix D s A B q j : Int) = joint D s A B q j := by
  have ea := Nat.mul_le_mul hs ha
  have eq := Nat.mul_le_mul hs hq
  have ev : s*(q+1) ≤ 20*D+s*D := by
    rw [Nat.mul_add, Nat.mul_one]
    have hl := Nat.mul_le_mul_left s hq
    omega
  change ((20 * ceilCost (20*A*B) (B*(20*D-s*A)) (s*A*(D-B)+20*B*D) j +
      11 * ceilCost (20*(q+1)) (20*D-s*q) (20*D+s*D-s*(q+1)) j : Nat) : Int) = _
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
    28*joint D 20 A B q j + 69*joint D 11 A B q j + 3*joint D 0 A B q j
  else 10^10

private theorem priceWith_eq : price = priceWith newton := rfl

private theorem priceSum {D A B : Nat} (j q : Nat) (hd : 0 < D) (ha : A ≤ D) (hb : B ≤ D)
    (hqq : q*q ≤ A*B) :
    ((28*mix D 20 A B q j + 69*mix D 11 A B q j + 3*mix D 0 A B q j : Nat) : Int) =
      28*joint D 20 A B q j + 69*joint D 11 A B q j + 3*joint D 0 A B q j := by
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
    ((bif g then x else 10000000000 : Nat) : Int) = if p then y else 10^10 := by
  by_cases hp' : p
  · rw [hp.mp hp', cond_true, if_pos hp']
    exact h hp'
  · have hg : g = false := Bool.eq_false_iff.mpr (fun he => hp' (hp.mpr he))
    rw [hg,cond_false,if_neg hp']
    decide +kernel

private theorem cost_aux (r : Int → Nat → Int) {D A B : Nat} (j q : Nat) (hd : 0 < D) (ha : A ≤ D) (hb : B ≤ D) :
    r ((A:Int)*B) 10 = q →
    ((bif Nat.ble (q*q) (A*B) && Nat.ble (A*B) ((q+1)*(q+1)) then
          28*mix D 20 A B q j + 69*mix D 11 A B q j + 3*mix D 0 A B q j
          else 10000000000 : Nat) : Int) = priceWith r D A B j := by
  intro hq
  unfold priceWith
  rw [hq]
  exact guarded _ _ _ _ (guards q A B) (fun h => priceSum j q hd ha hb (Int.ofNat_le.mp h.2.1))

theorem cost_eq {D A B : Nat} (j : Nat) (hd : 0 < D) (ha : A ≤ D) (hb : B ≤ D) :
    (cost D A B j : Int) = price D A B j :=
  by rw [priceWith_eq]; exact cost_aux newton j (root (A*B) 10) hd ha hb (root_eq _ _).symm

def lift (p : Rule) : List (Int × Int) := p.map (fun x => (x.1,x.2))

theorem lift_total (p : Rule) (f : Nat → Nat) (g : Int → Int)
    (hf : ∀ a ∈ p, (f a.1 : Int) = g a.1) :
    (total p f : Int) = ThreeSat.FixedLog.total (lift p) g := by
  have aux (z : Int) :
      (lift p).foldl (fun s a => s+a.2*g a.1) z = z + (total p f : Int) := by
    induction p generalizing z with
    | nil => exact (Int.add_zero _).symm
    | cons a t ih =>
      change (lift t).foldl (fun s a => s+a.2*g a.1) (z+a.2*g a.1)
          = z + ((a.2 * f a.1 + total t f : Nat) : Int)
      rw [ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)), Int.add_assoc, Int.natCast_add,
          Int.natCast_mul, hf a (List.mem_cons_self ..)]
  exact (Int.zero_add _).symm.trans (aux 0).symm

theorem lift_both (p : Rule) (D j : Nat) (hd : 0 < D) (hp : ∀ a ∈ p, a.1 ≤ D) :
    (subtotal D p p j : Int) = totalPrice D (lift p) j := by
  apply lift_total
  intro a ha
  apply lift_total
  intro b hb
  exact cost_eq j hd (hp a ha) (hp b hb)

end TrackBatch.Prices
