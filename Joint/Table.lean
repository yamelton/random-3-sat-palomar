module
public import SPAnalysis.OrbitExpTable
import all SPAnalysis.OrbitExpTable
@[expose] public section


/-! Check the exact same 5 x 256 Boolean array in bounded blocks.
The block proofs share the table within one kernel conversion and
release the reduction cache before the next block. -/
namespace K3Table
open SPA.Global.Grid

def run (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => run f a n && f (a+n)

def block (f : ℕ → ℕ → Bool) (i : ℕ) := run (f (i/16)) (i%16*16) 16

def Checked (p : ℕ → Bool) (n : ℕ) : Prop := ∀ i < n, p i = true

theorem init (p : ℕ → Bool) : Checked p 0 :=
  fun i hi => (Nat.not_lt_zero i hi).elim

theorem step (p : ℕ → Bool) (n : ℕ) (h : Checked p n) (e : p n = true) :
    Checked p (n+1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
  · exact h i hl
  · exact e

theorem get {f : ℕ → Bool} {a n : ℕ} (h : run f a n = true)
    (j : ℕ) (hl : a ≤ j) (hh : j < a+n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_eq_of_le (show j ≤ a+n by omega) with hb|rfl
    · exact ih hp hb
    · exact he

theorem sufficient (h : Checked (block entryOK) 80) :
    decide (∀ t : Fin 5, ∀ j : Fin 256, entryOK t j = true) = true := by
  apply decide_eq_true
  intro t j
  have he := h (t.val*16 + j.val/16) (by omega)
  unfold block at he
  rw [show (t.val*16 + j.val/16) / 16 = t.val by omega] at he
  exact get he j.val (by omega) (by omega)

end K3Table
namespace K3Table

abbrev Pick := ∀ p : Prop, p → p → p

theorem transfer (F : Pick → ℕ → ℕ → Bool) (a b : Pick)
    (h : Checked (block (F a)) 80) : Checked (block (F b)) 80 := h

end K3Table
