module
public import ThreeSat.Peeling
import all ThreeSat.Peeling
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Choose
@[expose] public section


/-! Legal warning configurations, with an explicit set of exceptional clauses.
Only good clauses are used in the peeling argument. -/

namespace ThreeSat
open Peel

inductive Colour
  | A | B | C
  deriving DecidableEq

instance : Fintype Colour where
  elems := {.A, .B, .C}
  complete c := by cases c <;> simp

namespace Warning
open Colour

variable {V I : Type*} (f : Formula V I) (z : I → Fin 3 → Colour)

/-- The clause either requests the remaining literal, or sends no warnings. -/
def ClauseOK (c : I) : Prop :=
  (∃ i, z c i = B ∧ ∀ j, j ≠ i → z c j = A) ∨
    ((∀ i, z c i ≠ B) ∧ ∀ i j, z c i = A → z c j = A → i = j)

/-- An all-C variable is free. Otherwise there is a request, all requests
agree, and all slots of the opposite sign send A. -/
def VariableOK (v : V) : Prop :=
  (∀ c i, (f c).1 i = v → z c i = C) ∨
    ∃ b : Bool, (∃ c i, (f c).1 i = v ∧ (f c).2 i = b ∧ z c i = B) ∧
      ∀ c i, (f c).1 i = v → (z c i = A ↔ (f c).2 i ≠ b)

/-- A partial assignment agrees with a single slot. -/
def Agrees (p : Option Bool) (b : Bool) : Colour → Prop
  | A => p = some (!b)
  | B => p = some b
  | C => p = none ∨ p = some b

theorem variable_witness (v : V) (hv : VariableOK f z v) :
    ∃ p : Option Bool, (p = none ↔ ∀ c i, (f c).1 i = v → z c i = C) ∧
      ∀ c i, (f c).1 i = v → Agrees p ((f c).2 i) (z c i) := by
  rcases hv with hf | ⟨b, ⟨d, j, hj, _, hb⟩, h⟩
  · refine ⟨none, iff_of_true rfl hf, ?_⟩
    intro c i hi
    rw [hf c i hi]
    exact Or.inl rfl
  · refine ⟨some b, iff_of_false (Option.some_ne_none _) (fun hf => ?_), ?_⟩
    · have he := (hf d j hj).symm.trans hb
      contradiction
    intro c i hi
    have hh := h c i hi
    cases he : z c i with
    | A =>
      have hn := hh.mp he
      simp only [Agrees]
      cases b <;> cases hs : (f c).2 i <;> simp_all
    | B =>
      have heq : (f c).2 i = b := by
        by_contra hn
        exact Colour.noConfusion (he.symm.trans (hh.mpr hn))
      simp [Agrees, heq]
    | C =>
      have heq : (f c).2 i = b := by
        by_contra hn
        exact Colour.noConfusion (he.symm.trans (hh.mpr hn))
      simp [Agrees, heq]

theorem assignment (hv : ∀ v, VariableOK f z v) :
    ∃ w : V → Option Bool,
      (∀ v, w v = none ↔ ∀ c i, (f c).1 i = v → z c i = C) ∧
      ∀ c i, Agrees (w ((f c).1 i)) ((f c).2 i) (z c i) := by
  choose w hf he using fun v => variable_witness f z v (hv v)
  exact ⟨w, hf, fun c i => he _ c i rfl⟩

/-- Sockets are counted with multiplicity, so this also holds for relaxed clauses. -/
def TwoFree (w : V → Option Bool) (c : I) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ w ((f c).1 i) = none ∧ w ((f c).1 j) = none

theorem two_free {w : V → Option Bool} {c : I}
    (hc : ClauseOK z c)
    (hw : ∀ i, Agrees (w ((f c).1 i)) ((f c).2 i) (z c i))
    (hr : ¬FixedHit w (f c)) : TwoFree f w c := by
  have hn (i : Fin 3) : z c i ≠ B := by
    intro h
    have hh := hw i
    rw [h] at hh
    exact hr ⟨i, hh⟩
  have hfree (i : Fin 3) (h : z c i ≠ A) : w ((f c).1 i) = none := by
    have hh := hw i
    cases he : z c i with
    | A => exact (h he).elim
    | B => exact (hn i he).elim
    | C =>
      rw [he] at hh
      exact Or.resolve_right hh (fun e => hr ⟨i, e⟩)
  rcases hc with ⟨i, h, _⟩ | ⟨_, hu⟩
  · exact (hn i h).elim
  by_cases h0 : z c 0 = A
  · exact ⟨1, 2, by decide, hfree 1 (fun h => absurd (hu 0 1 h0 h) (by decide)),
      hfree 2 (fun h => absurd (hu 0 2 h0 h) (by decide))⟩
  by_cases h1 : z c 1 = A
  · exact ⟨0, 2, by decide, hfree 0 h0,
      hfree 2 (fun h => absurd (hu 1 2 h1 h) (by decide))⟩
  exact ⟨0, 1, by decide, hfree 0 h0, hfree 1 h1⟩

/-- At the root, require support in two different slots. -/
def pairSupport (w : V → Option Bool) (good : I → Prop) (k : ℕ) (c : I) : Prop :=
  let S := residual f w good
  S c ∧ ∃ i j : Fin 3, i ≠ j ∧ support f w S k c i ∧ support f w S k c j

theorem leftover {w : V → Option Bool} (good : I → Prop)
    (hc : ∀ c, good c → ClauseOK z c)
    (hw : ∀ c, good c → ∀ i, Agrees (w ((f c).1 i)) ((f c).2 i) (z c i))
    {k : ℕ} {c : I} (h : left f w (residual f w good) k c) :
    pairSupport f w good k c := by
  have hr := left_sub f w _ k h
  obtain ⟨i, j, hij, hi, hj⟩ := two_free f z (hc c hr.1) (hw c hr.1) hr.2
  exact ⟨hr, i, j, hij, necessary f w _ k h i hi, necessary f w _ k h j hj⟩

open Finset
open scoped Classical

theorem count [Fintype I] {w : V → Option Bool} (good : I → Prop)
    (hc : ∀ c, good c → ClauseOK z c)
    (hw : ∀ c, good c → ∀ i, Agrees (w ((f c).1 i)) ((f c).2 i) (z c i))
    (k : ℕ) :
    ∃ s, Extends w s ∧
      (univ.filter fun c => ¬Hit s (f c)).card ≤
        (univ.filter fun c => ¬good c).card + (univ.filter (pairSupport f w good k)).card := by
  obtain ⟨s, hs, h⟩ := Peel.count f w good k
  refine ⟨s, hs, h.trans (Nat.add_le_add_left (card_le_card ?_) _)⟩
  intro c hc'
  exact mem_filter.mpr ⟨mem_univ _, leftover f z good hc hw (mem_filter.mp hc').2⟩

end Warning
end ThreeSat
