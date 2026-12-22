module
public import ThreeSat.Degree.Double
import all ThreeSat.Degree.Double
@[expose] public section


/-! Generating functions of the siblings left after choosing a child. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Degree


def halves (z : Mark) (x y : ℝ) :=
  Limits.split (rest z) z.1.board (same z.1) x y

theorem marked_split (d : ℕ) (x y : ℝ) :
    (marked d).E (fun z => halves z x y) = ((x+y)/2)^d := by
  rw [← (marked d).E_const (((x+y)/2)^d)]
  apply marked_equal
  intro k i hk hi
  obtain ⟨hne,him⟩ := mem_erase.mp hi
  let s := (range (d+2)).erase i
  have hm : k ∈ s := mem_erase.mpr ⟨hne.symm,hk⟩
  have hh := signed_focus s hm (d+2) x y
  have he : (s.erase k).card = d := by rw [card_erase_of_mem hm,mark_count him]; rfl
  rw [he] at hh
  rw [Law.E_const,Network.iid,Law.E_isolate _ him,← hh]
  apply Law.E_congr
  intro a
  rw [← fair.E_const (Limits.split _ _ _ _ _)]
  apply Law.E_congr
  intro b
  simp only [halves,rest,node,Focus.rest,Board.ports,same,Function.update_of_ne hne.symm]
  rw [erase_right_comm]
  apply prod_congr rfl
  intro j hj
  simp only [Function.update_of_ne (mem_erase.mp (mem_erase.mp hj).2).1]

variable {t : ℝ} (h : 0 < t)

def neighbors (n : ℕ) (x y : ℝ) := (second h n).E (fun z => halves z x y)

theorem siblings : Limits.Poisson (neighbors h) (t/2) := by
  intro u v a b hu hv ha hb
  simp only [neighbors,second,Law.E_bind,marked_split]
  exact signs h hu hv ha hb tendsto_id

end ThreeSat.Degree
