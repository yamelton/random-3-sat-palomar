module
public import ThreeSat.Problem
import all ThreeSat.Problem
public import ThreeSat.Lower
import all ThreeSat.Lower
@[expose] public section


/-! Bijection between formulas of signed triples and formulas of
partial Boolean maps with support of size three. -/

open OAI.FixedClauseThreshold

namespace Random3SAT

variable {n m : ℕ}

def toProper (n m : ℕ) : (Fin m → Clause n) ≃ Formula n 3 m :=
  Equiv.piCongrRight (fun _ => (properClauseEquiv n 3).symm)

theorem signed_iff (C : Clause n) (σ : Assignment n) :
    (∃ i : ↥C.1.val, σ i.val = C.2 i) ↔
      SatisfiesClause σ ((properClauseEquiv n 3).symm C) := by
  change _ ↔ ∃ i : Fin n,
    (if h : i ∈ C.1.val then some (C.2 ⟨i,h⟩) else none) = some (σ i)
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val,by rw [dif_pos i.property, h]⟩
  rintro ⟨i,hi⟩
  split_ifs at hi with hi'
  · exact ⟨⟨i,hi'⟩, (Option.some.inj hi).symm⟩

theorem sat_iff (f : Fin m → Clause n) : Sat f ↔ Satisfiable (toProper n m f) := by
  unfold Sat Satisfiable Satisfies
  exact exists_congr fun σ => forall_congr' fun j => signed_iff (f j) σ

theorem probability_eq (n m : ℕ) : probability n m = properSATProbability n 3 m := by
  classical
  have he : {f : Fin m → Clause n // Sat f} ≃ {f : Formula n 3 m // Satisfiable f} :=
    (toProper n m).subtypeEquiv sat_iff
  unfold probability properSATProbability
  rw [Fintype.card_congr he,card_formula]
  push_cast
  ring

theorem threshold_iff (r : ℝ) : Threshold r ↔ ThreeSat.IsThreshold r := by
  simp only [Threshold, ThreeSat.IsThreshold, ThreeSat.SatisfiableBelow,
    ThreeSat.UnsatisfiableAbove, probability_eq]

end Random3SAT
