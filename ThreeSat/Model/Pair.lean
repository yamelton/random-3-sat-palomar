module
public import ThreeSat.Model.Dependence
import all ThreeSat.Model.Dependence
@[expose] public section


/-! A distinguished edge uses two independent public pools. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity

theorem pair_draw {A B : Type} [Nonempty A] [Nonempty B] {s : Finset A} {t : Finset B}
    (hs : s.Nonempty) (ht : t.Nonempty) :
    Law.draw (s ×ˢ t) = (Law.draw s).prod (Law.draw t) := by
  apply Law.atom_ext
  rintro ⟨x,y⟩
  rw [Law.draw_atom (hs.product ht),Law.prod_atom,Law.draw_atom hs,Law.draw_atom ht,
    mem_product,ind_and,card_product,Nat.cast_mul,mul_div_mul_comm]

namespace Template
variable (T : Template)

def pairRequest (k : T.P.K) : T.Insertion Bool (T.P.Colour k) T.Wire where
  prior := T.P.prior k
  kind b := (b,k)
  ask i _ := i.val
  correct i _ := i.property
  kernel i z := T.choosePair z.1 i z.2.2
  uniform g := T.edgeUniform k (g,())
  pick _ w b := if b then T.leftSlot w.1 else T.rightSlot w.2

variable {k : T.P.K}

def pairPrice (i : T.P.Colour k) (x : T.Profile) :=
  ((collect T.P.f (T.openings x) k:ℝ) * collect T.P.f (T.flip.openings x) k) /
    ((T.openings x i:ℝ) * T.flip.openings x i.val)

theorem pair_weight (i : T.P.Colour k) :
    (T.pairRequest k).weight i = (T.P.mass k/T.P.e i) * (T.P.mass k/T.P.e i) := by
  simp [Request.weight,pairRequest,Palette.inverse,i.property,pow_two,div_eq_mul_inv]

def both (x : T.Profile) :=
  (∀ i, 0 < T.openings x i) ∧ (∀ i, 0 < T.flip.openings x i)

def localEdges (i : T.P.I) (z : T.Record) :=
  choices (T.L.S.colour z.2.2.1.1) (T.R.S.colour z.2.2.1.2) (T.s z.1) (T.t z.1) i z.2.2.2

def publicEdgesAt (k : T.P.K) (z : T.Record) :=
  T.leftPool k (T.showAll z) ×ˢ T.rightPool k (T.showAll z)

variable {T} {z : T.Record}
theorem pair_size (hv : T.Valid z.1 z.2.2) (i : T.P.I) :
    (T.localEdges i z).card = T.openings z.1 i * T.flip.openings z.1 i := by
  rw [localEdges,hv.fills.options,hv.tags.1,hv.tags.2]
  rfl

theorem pair_nonempty (hv : T.Valid z.1 z.2.2) (h : T.both z.1) (i : T.P.I) :
    (T.localEdges i z).Nonempty :=
  card_pos.mp ((pair_size hv i).symm ▸ Nat.mul_pos (h.1 _) (h.2 _))

theorem pair_ratio (hv : T.Valid z.1 z.2.2) (i : T.P.Colour k) :
    ((T.publicEdgesAt k z).card:ℝ)/(T.localEdges i z).card = T.pairPrice i z.1 := by
  rw [publicEdgesAt,card_product,left_count hv,right_count hv,pair_size hv,
    Nat.cast_mul,Nat.cast_mul,pairPrice]

theorem local_iff (_hv : T.Valid z.1 z.2.2) (i : T.P.Colour k) {w : T.Wire}
    (hw : w ∈ T.publicEdgesAt k z) :
    w ∈ T.localEdges i z ↔
      ((T.pairRequest k).lab (T.showAll z) w (i,z)).2 = (T.pairRequest k).ask i := by
  change w ∈ choices T.L.name T.R.name (T.s z.1) (T.t z.1) k z.2.2.2 at hw
  rw [localEdges,mem_choices,and_iff_right (mem_choices.mp hw).1]
  rw [funext_iff]
  constructor
  · intro h b
    cases b
    · exact h.2
    · exact h.1
  · exact fun h => ⟨h true,h false⟩

theorem local_sub (hv : T.Valid z.1 z.2.2) (i : T.P.Colour k) :
    T.localEdges i z ⊆ T.publicEdgesAt k z := by
  intro w hw
  obtain ⟨he,h₁,h₂⟩ := mem_choices.mp hw
  obtain ⟨hl,hr⟩ := mem_product.mp he
  refine mem_choices.mpr ⟨he,?_,?_⟩
  · rw [← T.L.agrees hv.left _ (freeL_sub _ _ hl),h₁,i.property]
  · rw [← T.R.agrees hv.right _ (freeR_sub _ _ hr),h₂,i.property]

theorem pair_exact (hv : T.Valid z.1 z.2.2) (h : T.both z.1) (k : T.P.K) :
    (T.pairRequest k).mismatch (T.showAll z) = 0 := by
  have hl : (T.leftPool k (T.showAll z)).Nonempty :=
    card_pos.mp (by rw [left_count hv]; exact collect_pos T.P.onto h.1 k)
  have hr : (T.rightPool k (T.showAll z)).Nonempty :=
    card_pos.mp (by rw [right_count hv]; exact collect_pos T.P.onto h.2 k)
  have he : (T.pairRequest k).uniform (T.showAll z) =
      (Law.draw (T.leftPool k (T.showAll z))).prod (Law.draw (T.rightPool k (T.showAll z))) :=
    pair_draw hl hr
  rw [Insertion.mismatch,he]
  let P := Law.draw (T.leftPool k (T.showAll z))
  let Q := Law.draw (T.rightPool k (T.showAll z))
  have hm := Law.tensor_pair (P.map T.leftSlot) (Q.map T.rightSlot)
  rw [← Law.map_prod] at hm
  have hf : (fun b : Bool => T.query ((T.pairRequest k).kind b) (T.showAll z)) =
      (fun b : Bool => if b then P.map T.leftSlot else Q.map T.rightSlot) := by
    funext b; cases b <;> rfl
  rw [queries,hf,← hm]
  exact Law.tv_self _

theorem pair_formula {x : T.Profile} (h : T.both x) (k : T.P.K) :
    (T.pairRequest k).Formula T.pairPrice (fun _ => 0) x := by
  constructor
  · rintro z rfl hv i
    rw [← pair_ratio hv i]
    exact draw_cap (pair_nonempty hv h i) (local_sub hv i)
  · rintro z rfl hv i w hw
    have H := pair_nonempty hv h i
    have hp := (Law.draw_pos (H.mono (local_sub hv i)) w).mp hw
    rw [← pair_ratio hv i,← local_iff hv i hp]
    exact draw_ratio H hp
  · rintro z rfl hv
    exact (pair_exact hv h k).le


end Template
end ThreeSat.Model
