module
public import ThreeSat.Matching.Pool
import all ThreeSat.Matching.Pool
@[expose] public section


/-! Exact counting by deleting a distinguished edge. -/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α β : Type*}

abbrev Marked (α β : Type*) := Σ _ : Edges α β, α × β

def drop (z : Marked α β) : Marked α β := ⟨z.1.erase z.2,z.2⟩
def restore (z : Marked α β) : Marked α β := ⟨insert z.2 z.1,z.2⟩

variable (s : Finset α) (t : Finset β) (m : ℕ)

def markedSpace : Finset (Marked α β) := (pool s t (m+1)).sigma id
def spareSpace : Finset (Marked α β) :=
  (pool s t m).sigma (fun r => freeL s r ×ˢ freeR t r)

theorem marked_equiv : (markedSpace s t m).card = (spareSpace s t m).card := by
  refine card_nbij' drop restore ?_ ?_ ?_ ?_
  · rintro ⟨r,e⟩ h
    obtain ⟨hr,he⟩ := mem_sigma.mp h
    obtain ⟨hv,hm⟩ := mem_pool.mp hr
    change e ∈ r at he
    exact mem_sigma.mpr ⟨mem_pool.mpr ⟨hv.erase e,by
      change (r.erase e).card = m
      rw [card_erase_of_mem he,hm]; omega⟩,hv.removed he⟩
  · rintro ⟨r,e⟩ h
    obtain ⟨hr,he⟩ := mem_sigma.mp h
    obtain ⟨hv,hm⟩ := mem_pool.mp hr
    change e ∈ freeL s r ×ˢ freeR t r at he
    exact mem_sigma.mpr ⟨mem_pool.mpr ⟨hv.insert he,by
      change (insert e r).card = m+1
      rw [card_insert_of_notMem (fresh he),hm]⟩,mem_insert_self _ _⟩
  · rintro ⟨r,e⟩ h
    have he : e ∈ r := (mem_sigma.mp h).2
    simp [restore,drop,insert_erase he]
  · rintro ⟨r,e⟩ h
    have he : e ∈ freeL s r ×ˢ freeR t r := (mem_sigma.mp h).2
    simp [restore,drop,fresh he]

theorem size_succ :
    size s t (m+1) * (m+1) = size s t m * ((s.card-m)*(t.card-m)) := by
  have he := marked_equiv s t m
  rw [markedSpace,spareSpace,card_sigma,card_sigma] at he
  have h₀ : (∑ r ∈ pool s t (m+1), (id r).card) = ∑ _r ∈ pool s t (m+1), (m+1) :=
    sum_congr rfl fun _ h => (mem_pool.mp h).2
  have h₁ : (∑ r ∈ pool s t m, (freeL s r ×ˢ freeR t r).card) =
      ∑ _r ∈ pool s t m, (s.card-m)*(t.card-m) := by
    apply sum_congr rfl
    intro r hr
    obtain ⟨hv,hm⟩ := mem_pool.mp hr
    rw [card_product,hv.freeL_card,hv.freeR_card,hm]
  rw [h₀,h₁,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at he
  exact he

theorem size_count :
    size s t m * m.factorial = s.card.descFactorial m * t.card.descFactorial m := by
  induction m with
  | zero => simp [size_zero]
  | succ m ih =>
    rw [Nat.factorial_succ,← mul_assoc,size_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
    rw [mul_right_comm _ _ m.factorial,ih]
    ring

theorem size_pos :
    0 < size s t m ↔ m ≤ s.card ∧ m ≤ t.card := by
  have he := congrArg (fun x : ℕ => 0 < x) (size_count s t m)
  dsimp only at he
  rw [Nat.mul_pos_iff_of_pos_right (Nat.factorial_pos m), Nat.pos_iff_ne_zero (n := _ * _),
    mul_ne_zero_iff,← Nat.pos_iff_ne_zero,← Nat.pos_iff_ne_zero,
    Nat.descFactorial_pos,Nat.descFactorial_pos] at he
  exact iff_of_eq he

theorem size_full : size s t s.card = t.card.descFactorial s.card := by
  have he := size_count s t s.card
  rw [Nat.descFactorial_self,mul_comm (s.card.factorial)] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) he

end ThreeSat.Matching
