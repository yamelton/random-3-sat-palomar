module
public import ThreeSat.Explore.Values
import all ThreeSat.Explore.Values
@[expose] public section


/-! Any remaining clause is charged to a supported free port, without
an assumption of local tree structure or distinct variables. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

open ThreeSat.Encode
variable {T : Template} {F : Format T} {w : T.L.X → Option Bool}
    {x : T.Profile} {z : T.Config} {n m : ℕ} [NeZero n] [NeZero m]
    {c : Fin n → T.L.A} {d : Fin m → T.R.A} {f : Text n m}

namespace Shown

variable (h : Shown F x z c d f) {p : T.L.Port} {q : T.R.Port} {b : Fin m} {j : Fin 3}


def active (F : Format T) (w : T.L.X → Option Bool) (z : T.Config)
    (c : Fin n → T.L.A) (d : Fin m → T.R.A) (f : Text n m) (k : ℕ) :=
  Peel.left (toFormula f) (value w z c) (residual F w z c d f) k

include h
theorem agreeStar {b' : Fin m} {j' : Fin 3} {p' : T.L.Port}
    (hp : (p,Position (T := T) d b j) ∈ z.2)
    (hp' : (p',Position (T := T) d b' j') ∈ z.2)
    (hr : (toFormula f b').1 j' = (toFormula f b).1 j)
    (hg : (toFormula f b').2 j' = !((toFormula f b).2 j)) :
    p'.1 = p.1 ∧ p'.2 ∈ opposite F (z.1.1 p.1) p.2 := by
  obtain ⟨hl,hs,_⟩ := h.assigned (fun _ => none) hp
  obtain ⟨hl',hs',_⟩ := h.assigned (fun _ => none) hp'
  have he := (numbers h.lhs).inj (h.marked hp').2.1 (h.marked hp).2.1
    (hl'.symm.trans (hr.trans hl))
  rw [he] at hs'
  refine ⟨he,mem_filter.mpr ⟨?_,?_⟩⟩
  · rw [← he]; exact (h.marked hp').2.2.2
  · rw [← hs',← hs]; exact hg

theorem survives {k : ℕ} (hr : active F w z c d f k b)
    (hp : (p,Position (T := T) d b j) ∈ z.2) : branch F w k p z := by
  induction k generalizing b j p with
  | zero =>
    rw [branch]
    exact h.not_hit hp hr
  | succ k ih =>
    rw [branch]
    have hr' := Peel.left_sub _ _ _ (k+1) hr
    rcases h.not_hit hp hr' with hn|hw
    · exact .inl hn
    right
    refine ⟨hw,?_⟩
    have hu := (h.assigned w hp).2.2.trans hw
    obtain ⟨b',hrb',j',he,hg⟩ := hr.2 j hu
    obtain ⟨p',hp',_⟩ := (Peel.left_sub _ _ _ k hrb').1 j'
    obtain ⟨hv,ho⟩ := h.agreeStar hp hp' he hg
    refine ⟨p'.2,ho,Position (T := T) d b' j',?_,?_⟩
    · rw [← hv,Prod.mk.eta]; exact hp'
    change every (cross (branch F w k)) ((slots T.R (z.1.2 (locate d b'))).erase j'.val)
      (locate d b') (turn z)
    intro l hl
    obtain ⟨_,hl⟩ := mem_erase.mp hl
    have hh := mem_range.mp hl
    rw [F.three] at hh
    let i : Fin 3 := ⟨l,hh⟩
    obtain ⟨a,ha,_⟩ := (Peel.left_sub _ _ _ k hrb').1 i
    rw [cross_turn]
    exact ⟨a,ha,ih hrb' ha⟩

theorem survives_count (hs : Protected F w) (k : ℕ) :
    (univ.filter (active F w z c d f k)).card ≤ count T (supports F w k) x z := by
  let X := (T.s x).filter (fun p => supports F w k p z)
  let Y := z.2.filter (fun e => e.1 ∈ X)
  have he : Y.image Prod.fst ⊆ X := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp he).2
  have hc : Y.card ≤ X.card := by
    have hi := h.valid.fills.first.mono
      (show (Y : Set T.Wire) ⊆ (z.2 : Set T.Wire) from fun _ h => (mem_filter.mp h).1)
    rw [← card_image_of_injOn hi]
    exact card_le_card he
  refine le_trans (card_le_card ?_) (le_trans (card_image_le (s := Y)
    (f := fun e => number d e.2.1)) hc)
  intro b hb
  have hr := (mem_filter.mp hb).2
  obtain ⟨j,p,hp,hf⟩ := h.any_free hs (Peel.left_sub _ _ _ k hr)
  exact mem_image.mpr ⟨(p,Position (T := T) d b j),
    mem_filter.mpr ⟨hp,mem_filter.mpr ⟨(h.marked hp).1,hf,h.survives hr hp⟩⟩,
    (locate_ok h.rhs b).2.1⟩

end Shown
end ThreeSat.Explore
