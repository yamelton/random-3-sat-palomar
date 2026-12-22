module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Push
@[expose] public section


/-!
Parallel pure literal elimination, on an arbitrary signed incidence graph.
The variable map need not be injective within a clause. In particular these results
apply before conditioning the random formula on distinct variables within clauses.
-/

namespace ThreeSat

abbrev Clause (V : Type*) := (Fin 3 → V) × (Fin 3 → Bool)
abbrev Formula (V I : Type*) := I → Clause V

variable {V I : Type*}

def Hit (s : V → Bool) (C : Clause V) : Prop :=
  ∃ i, s (C.1 i) = C.2 i

def FixedHit (w : V → Option Bool) (C : Clause V) : Prop :=
  ∃ i, w (C.1 i) = some (C.2 i)

def Extends (w : V → Option Bool) (s : V → Bool) : Prop :=
  ∀ v b, w v = some b → s v = b

theorem FixedHit.hit {w : V → Option Bool} {s : V → Bool} {C : Clause V}
    (h : FixedHit w C) (hs : Extends w s) : Hit s C := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hs _ _ hi⟩

namespace Peel

variable (f : Formula V I) (w : V → Option Bool)

def Occurs (S : I → Prop) (v : V) (b : Bool) : Prop :=
  ∃ c, S c ∧ ∃ i, (f c).1 i = v ∧ (f c).2 i = b

def Opp (S : I → Prop) (c : I) (i : Fin 3) : Prop :=
  Occurs f S ((f c).1 i) (!(f c).2 i)

/-- Keep clauses for which every unassigned literal has an opposite occurrence. -/
def step (S : I → Prop) (c : I) : Prop :=
  S c ∧ ∀ i, w ((f c).1 i) = none → Opp f S c i

def left (S : I → Prop) : ℕ → I → Prop
  | 0 => S
  | k+1 => step f w (left S k)

theorem left_sub (S : I → Prop) (k : ℕ) {c : I} (h : left f w S k c) : S c := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

def Pure (S : I → Prop) (v : V) (b : Bool) : Prop :=
  w v = none ∧ Occurs f S v b ∧ ¬ Occurs f S v (!b)

theorem pure_unique {S : I → Prop} {v : V} {a b : Bool}
    (ha : Pure f w S v a) (hb : Pure f w S v b) : a = b := by
  by_contra h
  have he : b = !a := by cases a <;> cases b <;> simp_all
  exact ha.2.2 (he ▸ hb.2.1)

open Classical in
noncomputable def restore (S : I → Prop) (s : V → Bool) (v : V) :=
  if h : ∃ b, Pure f w S v b then h.choose else s v

theorem restore_extends {S : I → Prop} {s : V → Bool}
    (hs : Extends w s) : Extends w (restore f w S s) := by
  intro v b hv
  have hh : ¬∃ a, Pure f w S v a := by
    rintro ⟨a, ha⟩
    exact (Option.some_ne_none b) (hv.symm.trans ha.1)
  simp [restore, hh, hs v b hv]

theorem restore_new {S : I → Prop} (s : V → Bool) {c : I}
    (hc : S c) (hd : ¬step f w S c) : Hit (restore f w S s) (f c) := by
  have hh : ¬∀ i, w ((f c).1 i) = none → Opp f S c i := fun h => hd ⟨hc, h⟩
  push Not at hh
  obtain ⟨i, hfree, hno⟩ := hh
  have hp : Pure f w S ((f c).1 i) ((f c).2 i) :=
    ⟨hfree, ⟨c, hc, i, rfl, rfl⟩, hno⟩
  have hex : ∃ a, Pure f w S ((f c).1 i) a := ⟨_, hp⟩
  refine ⟨i, ?_⟩
  unfold restore
  rw [dif_pos hex]
  exact pure_unique f w hex.choose_spec hp

theorem restore_old {S : I → Prop} {s : V → Bool} {c : I}
    (hc : step f w S c) (hs : Hit s (f c)) : Hit (restore f w S s) (f c) := by
  obtain ⟨i, hi⟩ := hs
  have hn : ¬∃ a, Pure f w S ((f c).1 i) a := by
    rintro ⟨a, ha⟩
    apply ha.2.2
    by_cases h : a = (f c).2 i
    · rw [h]
      exact hc.2 i ha.1
    · exact ⟨c, hc.1, i, rfl, by cases a <;> cases he : (f c).2 i <;> simp_all⟩
  exact ⟨i, by simp [restore, hn, hi]⟩

/-- Assign the pure literals in reverse order. Even a partially completed run
gives a witness simultaneously satisfying every deleted clause. -/
theorem reconstruction (S : I → Prop) (k : ℕ) :
    ∃ s, Extends w s ∧ ∀ c, S c → ¬left f w S k c → Hit s (f c) := by
  induction k generalizing S with
  | zero =>
    exact ⟨fun v => (w v).getD false, fun v b hv => by simp [hv],
      fun _ h hh => False.elim (hh h)⟩
  | succ k ih =>
    obtain ⟨s, hs, hsol⟩ := ih (step f w S)
    refine ⟨restore f w S s, restore_extends f w hs, ?_⟩
    intro c hc hd
    by_cases h : step f w S c
    · have hshift : ∀ j, left f w (step f w S) j = left f w S (j + 1) := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => exact congrArg (step f w) hj
      exact restore_old f w h (hsol c h (by rwa [hshift]))
    · exact restore_new f w s hc h

def residual (good : I → Prop) (c : I) := good c ∧ ¬FixedHit w (f c)

theorem witness (good : I → Prop) (k : ℕ) :
    ∃ s, Extends w s ∧ ∀ c, ¬Hit s (f c) →
      ¬good c ∨ left f w (residual f w good) k c := by
  obtain ⟨s, hs, hd⟩ := reconstruction f w (residual f w good) k
  refine ⟨s, hs, ?_⟩
  intro c hc
  by_cases hg : good c
  · right
    by_contra hn
    exact hc (hd c ⟨hg, fun h => hc (h.hit hs)⟩ hn)
  · exact Or.inl hg

open Finset
open scoped Classical

theorem count [Fintype I] (good : I → Prop) (k : ℕ) :
    ∃ s, Extends w s ∧
      (univ.filter fun c => ¬Hit s (f c)).card ≤
        (univ.filter fun c => ¬good c).card +
        (univ.filter (left f w (residual f w good) k)).card := by
  obtain ⟨s, hs, hd⟩ := witness f w good k
  refine ⟨s, hs, le_trans (card_le_card ?_) (card_union_le _ _)⟩
  intro c hc
  simpa only [mem_union, mem_filter, mem_univ, true_and] using hd c (mem_filter.mp hc).2

/-- Deterministic support on the unfolded graph. On a tree the requirement
only looks away from the parent slot. -/
def support (S : I → Prop) : ℕ → I → Fin 3 → Prop
  | 0, c, i => w ((f c).1 i) = none
  | k+1, c, i => w ((f c).1 i) = none ∧ ∃ b, S b ∧ ∃ j,
      (f b).1 j = (f c).1 i ∧ (f b).2 j = !(f c).2 i ∧
        ∀ l, l ≠ j → w ((f b).1 l) = none → support S k b l

theorem necessary (S : I → Prop) (k : ℕ) {c : I} (hc : left f w S k c)
    (i : Fin 3) (hi : w ((f c).1 i) = none) : support f w S k c i := by
  induction k generalizing c i with
  | zero => exact hi
  | succ k ih =>
    obtain ⟨b, hb, j, hv, hsign⟩ := hc.2 i hi
    exact ⟨hi, b, left_sub f w S k hb, j, hv, hsign, fun l _ hl => ih hb l hl⟩

end Peel
end ThreeSat
