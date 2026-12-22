module
public import ThreeSat.Explore.Root
import all ThreeSat.Explore.Root
public import ThreeSat.Encode.Growth
import all ThreeSat.Encode.Growth
@[expose] public section


/-! Initial pools given the hidden vertex labels of the planted matching. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

open ThreeSat.Encode
variable {T : Template} {x : T.Profile} {z : T.Mark}


def deal (L : Face P) (n : Vec L.X) (a : L.V → L.X) : Deck L :=
  ⟨a,L.sockets n,L.vertices n⟩
def start (T : Template) (x : T.Profile) (z : T.Mark) : Desk T.L T.R :=
  ⟨deal T.L (T.n x) z.1,deal T.R (T.k x) z.2,T.m x,∅⟩

theorem dealt {n : Vec L.X} {a : L.V → L.X}
    (h : Placed Prod.fst L.S.classOf (L.vertices n) n a) :
    (deal L n a).Meets ∧ (deal L n a).actors = n ∧ (deal L n a).bins = L.S.pools n := by
  refine ⟨?_,h.count,L.S.palette _ h⟩
  intro v hv j hj
  apply (L.S.mem_slots Prod.fst).mpr
  refine ⟨hv,?_⟩
  rw [← h.allowed v hv]
  exact mem_range.mp hj

theorem started (hr : T.room x) (hz : 0 < (T.marksLaw x).atom z) :
    (start T x z).OK ∧ (start T x z).l.actors = T.n x ∧ (start T x z).r.actors = T.k x ∧
    (start T x z).l.bins = T.L.S.pools (T.n x) ∧ (start T x z).r.bins = T.R.S.pools (T.k x) := by
  obtain ⟨ha,hb⟩ := (marks_pos (T.L.vertex_counts _) (T.R.vertex_counts _) _).mp hz
  obtain ⟨hl,hu,h₁⟩ := dealt ha
  obtain ⟨hr',hv,h₂⟩ := dealt hb
  refine ⟨⟨hl,hr',?_,fun _ _ h => (notMem_empty _ h).elim,fun _ _ h =>
    (notMem_empty _ h).elim⟩,hu,hv,h₁,h₂⟩
  apply exists_batch.mpr
  change T.m x ≤ (deal T.L (T.n x) z.1).bins ∧ T.m x ≤ (deal T.R (T.k x) z.2).bins
  rwa [h₁,h₂]

theorem start_law (T : Template) (x : T.Profile) :
    T.law x = (T.marksLaw x).bind (fun z => (start T x z).law) := by
  apply Law.ext
  intro F
  simp only [Law.E_bind,Desk.law,Law.E_map,start,Desk.scene,Desk.marks,deal,empty_union,Prod.mk.eta]
  rfl

variable {α : Type} {l : Filter α} {N : α → ℝ} {a : α → T.Profile}

theorem scaled_bins (L : Face P) {n : α → Vec L.X} (h : Scaled l N n L.d) :
    Scaled l N (fun z => L.S.pools (n z)) P.e := by
  intro i
  rw [← L.balance i]
  exact dot_nat h _

theorem regular_start (h : Growth T l N a) (hr : ∀ᶠ i in l, T.room (a i)) :
    Regular (across l (fun i z => 0 < (T.marksLaw (a i)).atom z)) (N ∘ Prod.fst)
      (fun z => start T (a z.1) z.2) := by
  let G := fun i z => 0 < (T.marksLaw (a i)).atom z
  have ha := across_left l G
  have hb := (ha.eventually hr).and (across_mem l G)
  refine ⟨h.top.comp ha,hb.mono (fun _ hz => (started hz.1 hz.2).1),?_,?_,?_,?_ ,
    fun i => (h.edge i).comp ha⟩
  · intro j
    refine ((h.left j).comp ha).congr' ?_
    filter_upwards [hb] with z hz
    rw [(started hz.1 hz.2).2.1]; rfl
  · intro j
    refine ((h.right j).comp ha).congr' ?_
    filter_upwards [hb] with z hz
    rw [(started hz.1 hz.2).2.2.1]; rfl
  · intro j
    refine ((scaled_bins _ h.left j).comp ha).congr' ?_
    filter_upwards [hb] with z hz
    rw [(started hz.1 hz.2).2.2.2.1]; rfl
  · intro j
    refine ((scaled_bins _ h.right j).comp ha).congr' ?_
    filter_upwards [hb] with z hz
    rw [(started hz.1 hz.2).2.2.2.2]; rfl

end ThreeSat.Explore

