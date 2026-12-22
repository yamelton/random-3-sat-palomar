module
public import ThreeSat.Model.Sample
import all ThreeSat.Model.Sample
@[expose] public section


/-! Public sockets, their owning vertices and their colours. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


namespace Face
variable {P : Palette} (L : Face P)

theorem width_le (a : L.A) : L.S.width a ≤ L.bound := by
  obtain ⟨x,rfl⟩ := L.onto a
  exact single_le_sum (f := fun i => L.S.width (L.S.classOf i)) (fun _ _ => Nat.zero_le _)
    (mem_univ x)

theorem fiber_size {n : Vec L.X} {s : Finset L.Port} (hs : s ⊆ L.sockets n)
    {A : Type} (f : L.V → A) (hf : Function.Injective f) (y : A) :
    (s.filter (fun x => f x.1 = y)).card ≤ L.bound := by
  rw [← card_range L.bound]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    have hu := (mem_filter.mp hp).1
    exact mem_range.mpr (((L.S.mem_slots Prod.fst).mp (hs hu)).2.trans_le (L.width_le _))
  · intro p hp q hq he
    exact Prod.ext (hf ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) he

end Face

namespace Template
variable (T : Template)

abbrev Slot := T.V × ℕ
abbrev Kind := Bool × T.P.K
abbrev Msg := Law T.P.I
abbrev Array := T.Kind → Law T.Msg

def leftSlot (p : T.L.Port) : T.Slot := (.inl p.1,p.2)
def rightSlot (p : T.R.Port) : T.Slot := (.inr p.1,p.2)
def paint (s : T.Slot) (x : T.X) : T.P.I :=
  Sum.elim (fun a => T.L.S.tag a s.2) (fun a => T.R.S.tag a s.2) x
def colour (s : T.Slot) (z : T.Record) := T.paint s (T.label s.1 z)

def leftPool (k : T.P.K) (g : T.Public) := cell T.L.name (freeL (T.vs g.1) g.2.2.1) k
def rightPool (k : T.P.K) (g : T.Public) := cell T.R.name (freeR (T.vt g.1) g.2.2.1) k
def query (u : T.Kind) (g : T.Public) : Law T.Slot :=
  if u.1 then (Law.draw (T.leftPool u.2 g)).map T.leftSlot
  else (Law.draw (T.rightPool u.2 g)).map T.rightSlot

def message (W : Window T.C) (b : ℕ) (g : T.Public) (s : T.Slot) : T.Msg :=
  (T.posterior W b g).map (T.colour s)

def empirical (W : Window T.C) (b : ℕ) (g : T.Public) : T.Array :=
  fun u => (T.query u g).map (T.message W b g)

def queries {J : Type} [Fintype J] (d : J → T.Kind) (g : T.Public) :=
  Law.tensor fun j => T.query (d j) g

def marksAt {J : Type} (s : J → T.Slot) (z : T.Record) := fun j => T.colour (s j) z

theorem colour_left (p : T.L.Port) (z : T.Record) :
    T.colour (T.leftSlot p) z = T.L.S.colour z.2.2.1.1 p := rfl
theorem colour_right (p : T.R.Port) (z : T.Record) :
    T.colour (T.rightSlot p) z = T.R.S.colour z.2.2.1.2 p := rfl

theorem freeL_sub {α β : Type} (s : Finset α) (e : Edges α β) : freeL s e ⊆ s := sdiff_subset
theorem freeR_sub {α β : Type} (s : Finset β) (e : Edges α β) : freeR s e ⊆ s := sdiff_subset

theorem open_left (k : T.P.K) (z : T.Record) :
    T.leftPool k (T.showAll z) ⊆ T.s z.1 :=
  (cell_sub _ _ _).trans (freeL_sub _ _)
theorem open_right (k : T.P.K) (z : T.Record) :
    T.rightPool k (T.showAll z) ⊆ T.t z.1 :=
  (cell_sub _ _ _).trans (freeR_sub _ _)

variable {T} {z : T.Record}

theorem left_count (h : T.Valid z.1 z.2.2) (k : T.P.K) :
    (T.leftPool k (T.showAll z)).card = collect T.P.f (T.openings z.1) k := by
  have hh := h.fills.feasible.1
  rw [h.tags.1] at hh
  have he := h.publicFills.free_left
  rw [h.visiblePools.1,← collect_sub _ hh] at he
  exact congrFun he k

theorem right_count (h : T.Valid z.1 z.2.2) (k : T.P.K) :
    (T.rightPool k (T.showAll z)).card = collect T.P.f (T.flip.openings z.1) k := by
  have hh := h.fills.feasible.2
  rw [h.tags.2] at hh
  have he := h.publicFills.free_right
  rw [h.visiblePools.2,← collect_sub _ hh] at he
  exact congrFun he k

theorem Scales.publicOpen {ε : ℝ} {α : Type*} {l : Filter α} {A S : α → ℝ} {s : α → T.Profile}
    (h : T.Scales ε l A S s) :
    Fast l A S (fun z => collect T.P.f (T.openings (s z))) (fun k => ε*T.P.mass k) := by
  simpa only [aggregate,Palette.mass,mul_sum] using! fast_collect h.openings T.P.f


end Template
end ThreeSat.Model
