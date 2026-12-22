module
public import TrackBatch.PriceData
import all TrackBatch.PriceData
@[expose] public section


/-! Composition of the row certificates, separately for all seven costs. -/
namespace TrackBatch.Prices

def Cert (p : Rule) (f : Nat → Nat) :=
  ∀ j < 7, subtotal denom p allRows j = f j

theorem fromCheck {p : Rule} {f : Nat → Nat}
    (h : check (subtotal denom p allRows) f = true) : Cert p f := by
  simp only [check, isSeven, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  intro j hj
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | _+7 => omega

theorem total_append (p q : Rule) (f : Nat → Nat) :
    total (p ++ q) f = total p f + total q f := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons a t ih =>
    change a.2 * f a.1 + total (t ++ q) f = (a.2 * f a.1 + total t f) + total q f
    rw [ih, Nat.add_assoc]

theorem combine {p q : Rule} {f g : Nat → Nat} (h : Cert p f) (k : Cert q g) :
    Cert (p ++ q) (fun j => f j + g j) := by
  intro j hj
  dsimp only
  rw [← h j hj, ← k j hj]
  exact total_append _ _ _

end TrackBatch.Prices
