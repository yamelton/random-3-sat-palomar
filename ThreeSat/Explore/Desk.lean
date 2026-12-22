module
public import ThreeSat.Explore.Deck
import all ThreeSat.Explore.Deck
public import ThreeSat.Matching.Exchange
import all ThreeSat.Matching.Exchange
@[expose] public section


/-! Conditional matching space, including edges already revealed. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}


abbrev MarksAt (L R : Face P) := Marks L.V R.V L.X R.X
abbrev Wiring (L R : Face P) := Edges L.Port R.Port
abbrev Scene (L R : Face P) := MarksAt L R × Wiring L R
def turn (z : Scene L R) : Scene R L := (z.1.swap,exchange z.2)
@[simp] theorem turn_turn (z : Scene L R) : turn (turn z) = z := by simp [turn]

structure Desk (L R : Face P) where
  l : Deck L
  r : Deck R
  m : P.I → ℕ
  old : Wiring L R

namespace Desk
variable (d : Desk L R)

def space := batch d.l.color d.r.color d.l.pool d.r.pool d.m
def raw := Law.draw d.space
def marks : MarksAt L R := (d.l.mark,d.r.mark)
def scene (g : Wiring L R) : Scene L R := (d.marks,d.old ∪ g)
def law := d.raw.map d.scene
def sees (f : Scene L R → Prop) := d.law.mass f
def flip : Desk R L := ⟨d.r,d.l,d.m,exchange d.old⟩
def commit (p : L.Port) (q : R.Port) (i : P.I) : Desk L R :=
  ⟨d.l.usePort p,d.r.usePort q,d.m - unitCount i,insert (p,q) d.old⟩

structure OK : Prop where
  left : d.l.Meets
  right : d.r.Meets
  room : d.space.Nonempty
  skipL : ∀ p q, (p,q) ∈ d.old → p ∉ d.l.pool
  skipR : ∀ p q, (p,q) ∈ d.old → q ∉ d.r.pool

@[simp] theorem flip_flip : d.flip.flip = d := by simp [flip]
theorem flip_scene (g : Wiring L R) : d.flip.scene (exchange g) = turn (d.scene g) := by
  refine Prod.ext rfl ?_
  ext p
  simp [flip,scene,turn]

variable {d} {p : L.Port} {q : R.Port} {i : P.I}

theorem OK.flip (h : d.OK) : d.flip.OK := by
  obtain ⟨hl,hr⟩ := exists_batch.mp h.room
  exact ⟨h.right,h.left,exists_batch.mpr ⟨hr,hl⟩,
    fun _ _ he => h.skipR _ _ (mem_exchange.mp he),fun _ _ he => h.skipL _ _ (mem_exchange.mp he)⟩

theorem OK.flip_law (h : d.OK) : d.flip.law = d.law.map turn := by
  change (Law.draw (batch d.r.color d.l.color d.r.pool d.l.pool d.m)).map d.flip.scene = _
  rw [← exchange_draw (show (batch d.l.color d.r.color d.l.pool d.r.pool d.m).Nonempty from h.room)]
  exact Law.ext fun f => by simp [law,raw,space,flip_scene]

theorem OK.commit (h : d.OK) (hp : p ∈ d.l.pool) (hq : q ∈ d.r.pool)
    (ha : d.l.color p = i) (hb : d.r.color q = i) :
    (d.commit p q i).OK := by
  obtain ⟨hl,hr⟩ := exists_batch.mp h.room
  have he := d.l.use_bins hp
  have hf := d.r.use_bins hq
  rw [ha] at he
  rw [hb] at hf
  refine ⟨h.left.usePort _,h.right.usePort _,exists_batch.mpr ⟨?_,?_⟩,?_,?_⟩
  · exact tsub_le_iff_right.mpr (he.symm ▸ (show d.m ≤ d.l.bins from hl))
  · exact tsub_le_iff_right.mpr (hf.symm ▸ (show d.m ≤ d.r.bins from hr))
  · intro p' q' e hp'
    obtain ⟨hn,hp'⟩ := mem_erase.mp hp'
    rcases mem_insert.mp e with heq|ho
    · exact hn (congrArg Prod.fst heq)
    · exact h.skipL _ _ ho hp'
  · intro p' q' e hq'
    obtain ⟨hn,hq'⟩ := mem_erase.mp hq'
    rcases mem_insert.mp e with heq|ho
    · exact hn (congrArg Prod.snd heq)
    · exact h.skipR _ _ ho hq'

def price (d : Desk L R) (i : P.I) :=
  (d.m i:ℝ) / ((d.l.bins i:ℝ)*d.r.bins i)

theorem OK.pay (h : d.OK) (hp : p ∈ d.l.pool) (hq : q ∈ d.r.pool)
    (ha : d.l.color p = i) (hb : d.r.color q = i) (hi : 0 < d.m i)
    (f : Scene L R → Prop) :
    d.raw.E (fun g => ind ((p,q) ∈ g) * ind (f (d.scene g))) =
      d.price i * (d.commit p q i).sees f := by
  have ht := linked_at hp hq ha hb hi h.room (fun g => ind (f (d.scene g)))
  refine ht.trans (congrArg (d.price i * ·) ?_)
  refine Law.E_congr (P := (d.commit p q i).raw) ?_
  intro g
  simp only [Desk.commit,scene,marks,Deck.usePort,insert_union,union_insert]

end Desk
end ThreeSat.Explore
