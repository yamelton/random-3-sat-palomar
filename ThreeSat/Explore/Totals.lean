module
public import ThreeSat.Explore.Initial
import all ThreeSat.Explore.Initial
public import ThreeSat.Explore.Support
import all ThreeSat.Explore.Support
@[expose] public section


/-! Local weak convergence for arbitrary composable branch tests, with
the actual planted matching law on the left. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

open ThreeSat.Encode
variable {T : Template} {x : T.Profile} {z : T.Mark}


theorem socket_sum (L : Face P) (n : Vec L.X) (g : L.Port → ℝ) :
    ∑ p ∈ L.sockets n, g p =
      ∑ v ∈ L.vertices n, ∑ j ∈ range (L.S.width v.1), g (v,j) := by
  letI : DecidableEq L.V := fun v w => Classical.propDecidable (v = w)
  rw [Face.sockets,Side.slots,sum_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    rw [Side.block_image,sum_image (Prod.mk_right_injective v).injOn]
  intro v _ w _ h
  exact disjoint_left.mpr fun p hp h' =>
    h ((Side.mem_block.mp hp).1.symm.trans (Side.mem_block.mp h').1)

theorem actor_sum {n : Vec L.X} {a : L.V → L.X}
    (h : Placed Prod.fst L.S.classOf (L.vertices n) n a) (g : L.Port → ℝ) :
    ∑ p ∈ L.sockets n, g p =
      ∑ y, ∑ j ∈ slots L y, ∑ v ∈ cell a (L.vertices n) y, g (v,j) := by
  rw [socket_sum,← sum_fiberwise_of_maps_to (g := a) (fun v _ => mem_univ (a v))
    (fun v => ∑ j ∈ range (L.S.width v.1), g (v,j))]
  apply sum_congr rfl
  intro y _
  rw [sum_comm (s := slots L y)]
  refine sum_congr rfl fun v hv => ?_
  have hi := mem_cell.mp hv
  rw [← h.allowed v hi.1,hi.2]
  rfl

def count (T : Template) (F : Test T.L T.R) (x : T.Profile) (z : T.Config) :=
  ((T.s x).filter (fun p => F p z)).card

theorem count_sum (T : Template) (F : Test T.L T.R) (x : T.Profile) (z : T.Config) :
    (count T F x z:ℝ) = ∑ p ∈ T.s x, ind (F p z) := by
  simp [ind,count]

theorem total_count (T : Template) (F : Test T.L T.R) {x : T.Profile} {z : T.Mark}
    (hz : 0 < (T.marksLaw x).atom z) :
    (start T x z).law.E (fun u => (count T F x u:ℝ)) = total F (start T x z) := by
  have hh := ((marks_pos (T.L.vertex_counts _) (T.R.vertex_counts _) _).mp hz).1
  simp only [count_sum,Law.E_sum,Template.s]
  exact actor_sum hh (fun p => (start T x z).sees (F p))

theorem Branch.count_limit {F : Test T.L T.R} {f : T.L.X → ℕ → ℝ} (hf : Branch F f)
    {α : Type} {l : Filter α} {N : α → ℝ} {a : α → T.Profile}
    (h : Growth T l N a) (hr : ∀ᶠ i in l, T.room (a i)) :
    Tendsto (fun i => (T.law (a i)).E (fun z => (count T F (a i) z:ℝ))/N i)
      l (𝓝 (score T.L f)) := by
  have he := hf.sum (regular_start h hr)
  have hh := tendsto_mean (P := fun i => T.marksLaw (a i))
    (f := fun i z => total F (start T (a i) z)/N i) he
  refine hh.congr fun i => ?_
  rw [start_law,Law.E_bind,← Law.E_div]
  exact Law.E_congr_pos _ fun z hz => congrArg (· / N i) (total_count T F hz).symm

end ThreeSat.Explore
