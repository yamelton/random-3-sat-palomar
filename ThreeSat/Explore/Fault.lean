module
public import ThreeSat.Explore.Values
import all ThreeSat.Explore.Values
@[expose] public section


/-! Charges for terminals and for unmatched clause ports. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

open ThreeSat.Encode
variable {T : Template} {F : Format T} {w : T.L.X → Option Bool}
    {x : T.Profile} {z : T.Config} {n m : ℕ} [NeZero n] [NeZero m]
    {c : Fin n → T.L.A} {d : Fin m → T.R.A} {f : Text n m}


def terminalWidth (F : Format T) (a : T.L.A) :=
  if F.terminal a then T.L.S.width a else 0
def terminals (F : Format T) (x : T.Profile) :=
  ∑ a, (T.summary x).1 a * terminalWidth F a
def terminalSum (F : Format T) := ∑ a, T.L.mass a * terminalWidth F a

theorem terminal_slots (F : Format T) (x : T.Profile) :
    ((T.s x).filter (fun p => F.terminal p.1.1)).card = terminals F x := by
  have he := socket_sum T.L (T.n x) (fun p => ind (F.terminal p.1.1))
  have hg (v : T.L.V) :
      ∑ _j ∈ range (T.L.S.width v.1), ind (F.terminal v.1) = terminalWidth F v.1 := by
    by_cases h : F.terminal v.1 <;> simp [h,terminalWidth]
  have hh := hist_sum Prod.fst (T.L.vertices (T.n x)) (terminalWidth F)
  rw [T.L.vertex_counts] at hh
  simp only [smul_eq_mul] at hh
  simp only [hg] at he
  simp only [ind,sum_boole,← Nat.cast_sum] at he
  exact (Nat.cast_injective (R := ℝ) he).trans hh

theorem clause_slots (F : Format T) (x : T.Profile) :
    (T.t x).card = clauses T x * 3 := by
  have he := socket_sum T.R (T.k x) (fun _ => 1)
  have hc : (T.R.vertices (T.k x)).card = clauses T x := by
    rw [← total_hist Prod.fst,T.R.vertex_counts]; rfl
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range,F.three,hc] at he
  exact_mod_cast he

namespace Shown

variable (h : Shown F x z c d f)
include h
theorem faulty :
    (univ.filter (fun b => ¬good F z d b)).card ≤
    (clauses T x * 3 - pairs T x) + terminals F x := by
  let U := freeR (T.t x) z.2
  let X := (T.s x).filter (fun p => F.terminal p.1.1)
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
  have hu : U.card = clauses T x * 3 - pairs T x := by
    unfold U
    rw [h.valid.fills.freeR_card,pairs_eq h.valid,clause_slots F]
  rw [← hu,← terminal_slots]
  refine le_trans (card_le_card ?_) (le_trans (card_union_le
    (U.image (fun p => number d p.1)) (Y.image (fun e => number d e.2.1)))
      (Nat.add_le_add card_image_le (card_image_le.trans hc)))
  intro b hb
  obtain ⟨j,hj⟩ := not_forall.mp (mem_filter.mp hb).2
  let q := Position (T := T) d b j
  have hn : number d q.1 = b := (locate_ok h.rhs b).2.1
  by_cases hh : q ∈ right z.2
  · obtain ⟨p,hp⟩ := right_some.mp hh
    have ht : F.terminal p.1.1 := by
      by_contra ht
      exact hj ⟨p,hp,ht⟩
    exact mem_union_right _ (mem_image.mpr ⟨(p,q),
      mem_filter.mpr ⟨hp,mem_filter.mpr ⟨(h.marked hp).1,ht⟩⟩,hn⟩)
  · letI : DecidableEq T.R.Port := fun a b => Classical.propDecidable (a = b)
    apply mem_union_left
    exact mem_image.mpr ⟨q,mem_sdiff.mpr ⟨h.clause b j,hh⟩,hn⟩

end Shown

end ThreeSat.Explore
