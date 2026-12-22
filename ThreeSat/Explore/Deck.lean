module
public import ThreeSat.Model.Template
import all ThreeSat.Model.Template
public import ThreeSat.Encode.Multinomial
import all ThreeSat.Encode.Multinomial
public import ThreeSat.Explore.Pierce
import all ThreeSat.Explore.Pierce
@[expose] public section


/-! A partially exposed configuration. Each side has a pool of unmatched
ports and a subset of completely fresh vertices. The ports of a pending
query are in the pool and outside the fresh vertices. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}


def slots (L : Face P) (y : L.X) := range (L.S.width (L.S.classOf y))
def group (v : L.V) (s : Finset ℕ) : Finset L.Port := s.image (Prod.mk v)

theorem mem_group {v : L.V} {s : Finset ℕ} {p : L.Port} :
    p ∈ group (L := L) v s ↔ p.1 = v ∧ p.2 ∈ s := by
  rcases p with ⟨a,b⟩
  simp [group,eq_comm,and_comm]

structure Deck (L : Face P) where
  mark : L.V → L.X
  pool : Finset L.Port
  fresh : Finset L.V

namespace Deck
variable (d : Deck L)
def color := L.S.colour d.mark
def bins := hist d.color d.pool
def actors := hist d.mark d.fresh
def Meets := ∀ v ∈ d.fresh, ∀ j ∈ slots L (d.mark v), (v,j) ∈ d.pool
def Active (p : L.Port) := p ∈ d.pool ∧ p.1 ∉ d.fresh
def Available (s : Finset L.Port) := ∀ p ∈ s, d.Active p
def usePort (p : L.Port) : Deck L := ⟨d.mark,d.pool.erase p,d.fresh.erase p.1⟩
def reserve (v : L.V) : Deck L := ⟨d.mark,d.pool,d.fresh.erase v⟩

variable {d} {p q : L.Port} {s : Finset L.Port} {v : L.V} {i : ℕ}

theorem Meets.usePort (h : d.Meets) (p : L.Port) : (d.usePort p).Meets := by
  intro v hv j hj
  obtain ⟨hn,hv⟩ := mem_erase.mp hv
  exact mem_erase.mpr ⟨fun he => hn (congrArg Prod.fst he),h v hv j hj⟩

theorem Meets.reserve (h : d.Meets) (v : L.V) : (d.reserve v).Meets :=
  fun _ hv => h _ (mem_erase.mp hv).2

theorem Available.mono {u : Finset L.Port} (h : d.Available s) (hu : u ⊆ s) :
    d.Available u := fun _ hp => h _ (hu hp)

theorem Available.usePort (h : d.Available s) (hp : p ∉ s) : (d.usePort p).Available s := by
  intro q hq
  obtain ⟨h₁,h₂⟩ := h q hq
  exact ⟨mem_erase.mpr ⟨fun he => hp (he ▸ hq),h₁⟩,fun hn => h₂ (mem_erase.mp hn).2⟩

theorem Available.fresh (h : d.Available s) (hv : v ∈ d.fresh) (i : ℕ) : (v,i) ∉ s :=
  fun hn => (h _ hn).2 hv

theorem Available.disjoint (h : d.Available s) (hv : v ∈ d.fresh) (u : Finset ℕ) :
    Disjoint (group (L := L) v u) s := by
  apply disjoint_left.mpr
  intro p hp hq
  exact (h _ hq).2 ((mem_group.mp hp).1.symm ▸ hv)

theorem Meets.children (h : d.Meets) (hv : v ∈ d.fresh) (i : ℕ) :
    (d.usePort (v,i)).Available (group (L := L) v ((slots L (d.mark v)).erase i)) := by
  rintro ⟨w,j⟩ hp
  obtain ⟨he,hj⟩ := mem_group.mp hp
  change w = v at he
  subst w
  refine ⟨mem_erase.mpr ⟨?_,h v hv j (mem_erase.mp hj).2⟩,notMem_erase _ _⟩
  exact fun eq => (mem_erase.mp hj).1 (congrArg Prod.snd eq)

theorem Meets.all (h : d.Meets) (hv : v ∈ d.fresh) :
    (d.reserve v).Available (group (L := L) v (slots L (d.mark v))) := by
  rintro ⟨w,j⟩ hp
  obtain ⟨he,hj⟩ := mem_group.mp hp
  change w = v at he
  subst w
  exact ⟨h v hv _ hj,notMem_erase _ _⟩

theorem available_union {u : Finset L.Port} :
    d.Available (s ∪ u) ↔ d.Available s ∧ d.Available u :=
  ⟨fun h => ⟨h.mono subset_union_left,h.mono subset_union_right⟩, fun h p hp =>
    (mem_union.mp hp).elim (h.1 p) (h.2 p)⟩

theorem use_bins (d : Deck L) (hp : p ∈ d.pool) :
    (d.usePort p).bins + unitCount (d.color p) = d.bins := by
  exact funext (erase_hist d.color hp)

end Deck

end ThreeSat.Explore
