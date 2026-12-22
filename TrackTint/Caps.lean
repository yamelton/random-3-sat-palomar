module
public import TrackTint.LevelEnds
import all TrackTint.LevelEnds
public import TrackTint.Matrix
import all TrackTint.Matrix
public import TrackTint.Tolls
import all TrackTint.Tolls
@[expose] public section


/-!
Round the two independently enclosed endpoints to the published
integer precision. Every 17-bit value is checked on both sides. A
failed rounding test would prevent a certificate for that cell.
-/
namespace TrackTint
open ThreeSat ThreeSat.Enclosure
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def estimate (u v t j k : ℕ) := endpoints (dot u v).val (budget t j k)

def capValue (c j k : ℕ) :=
  if j < 8 then
    if k < 161 then slice 17 c (161*j+k) else 0
  else if j < 41 ∧ k = 0 then slice 17 c (1288+(j-8)) else 0

def capTest (r s : ℕ → ℕ) (t c j k : ℕ) :=
  let p := estimate (r j) (s k) t j k
  decide (p.1 = (capValue c j k:ℤ) ∧ p.2 = (capValue c j k:ℤ))

def capTail (r s : ℕ → ℕ) (t c i : ℕ) := capTest r s t c (8+i) 0

theorem capTest_eq {r s : ℕ → ℕ} {t c j k J K : ℕ}
    (hr : RealRow j (r j)) (hs : ImagRow 20 k (s k))
    (ht : All (validToll 20 t) 161) (hk' : k < 161)
    (h : capTest r s t c j k = true) (hj : j < J) (hk : k < K) :
    Discount.above (Phase.cell
      (Phase.levels 20 J K (Reference.marks Reference.atoms)) j k) = (capValue c j k:ℤ) := by
  have hp := price_ends (approx_panel hj hk hr hs) (Int.natCast_nonneg (budget t j k))
  have h := of_decide_eq_true h
  simp only [estimate] at h
  dsimp only at hp
  rw [h.1,h.2,budget_eq ht j hk'] at hp
  simp only [Phase.cell,Phase.levels,lookup_arr _ hj,lookup_arr _ hk]
  exact le_antisymm hp.2 hp.1

private theorem lookup_out {α : Type} [Inhabited α] {i n : ℕ} (f : ℕ → α) (hi : n ≤ i) :
    Phase.lookup (Phase.arr n f) i = default := by
  rw [Phase.lookup,Phase.arr,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_none (by simpa using hi)]
  rfl

theorem caps_exact {r s : ℕ → ℕ} {t c : ℕ}
    (hr : ∀ j < 81, RealRow j (r j)) (hs : ∀ k < 161, ImagRow 20 k (s k))
    (ht : All (validToll 20 t) 161)
    (h : Matrix (capTest r s t c) 161 8) (tail : All (capTail r s t c) 33) (j k : ℕ) :
    Discount.read (Discount.caps (Reference.marks Reference.atoms)) j k = (capValue c j k:ℤ) := by
  by_cases hj : j < 41
  · simp only [Discount.read,Discount.caps,lookup_arr _ hj]
    by_cases hj' : j < 8
    · rw [if_pos hj']
      by_cases hk : k < 161
      · rw [lookup_arr _ hk]
        exact capTest_eq (hr j (by omega)) (hs k hk) ht hk (h j hj' k hk) hj' hk
      · rw [lookup_out _ (Nat.le_of_not_gt hk),capValue,if_pos hj',if_neg hk]
        rfl
    · rw [if_neg hj']
      by_cases hk : k = 0
      · subst k
        rw [lookup_arr _ (show 0 < 1 by decide)]
        have e := tail (j-8) (by omega)
        rw [capTail,show 8+(j-8) = j by omega] at e
        exact capTest_eq (hr j (by omega)) (hs 0 (by decide)) ht (by decide)
          e hj (by decide)
      · rw [lookup_out _ (show 1 ≤ k by omega),capValue,if_neg (by omega),if_neg (by omega)]
        rfl
  · simp only [Discount.read,Discount.caps,lookup_out _ (Nat.le_of_not_gt hj),capValue,
      if_neg (show ¬ j < 8 by omega),if_neg (show ¬(j < 41 ∧ k = 0) by omega)]
    change Phase.lookup (#[] : Array ℤ) k = _
    simp [Phase.lookup,Array.getD_eq_getD_getElem?]

namespace Build
open Lean

def valLit (name : Name) : CoreM Nat := do
  let .defnInfo d ← getConstInfo name | throwError "Expected a numeral declaration."
  let .lit (.natVal n) := d.value | throwError "Expected a raw natural number."
  return n

def capData (xs ys t name : Name) : CoreM Unit := do
  let now ← IO.monoMsNow
  let table ← valLit t
  let mut c := 0
  let mut pos := 0
  for j in [0:41] do
    let u ← valLit (.num xs j)
    for k in [0:(if j < 8 then 161 else 1)] do
      let v ← valLit (.num ys k)
      let p := estimate u v table j k
      unless p.1 = p.2 ∧ p.1 ≥ 0 ∧ p.1 < 2^17 do
        throwError "Inconclusive cap ({j}, {k}) lower = {p.1} upper = {p.2}."
      c := c + (p.1.toNat <<< (17*pos))
      pos := pos + 1
  literal name c
  IO.println s!"Proposed {pos} cap values in {(← IO.monoMsNow)-now} ms."

end Build
end TrackTint
