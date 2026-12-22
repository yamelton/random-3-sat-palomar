module
public import ThreeSat.Network.Mass
import all ThreeSat.Network.Mass
@[expose] public section


/-! The size-biased star, before and after the hidden edge tag is known. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

abbrev Point := Label × ℕ
def focus (z : Point) : Focus := ⟨z.1.1.1,z.2⟩
def center (d : ℕ) (b : Bool) (z : Point) := tag d b z.1 z.2
def away (z : Point) := Law.trim (focus z).rest z.1.1.2

namespace Plant
variable (G : Plant)

def visit (b : Bool) : Law Point :=
  (G.tip b).bind fun v =>
    (iid v.board.ports (G.history (!b) G.depth)).bind fun t =>
      (G.colour b (v.board,t)).map (fun c => (((v.board,t),c),v.root))

theorem visit_E (b : Bool) (g : Point → ℝ) :
    (G.labels b).E (fun y => ∑ j ∈ y.1.1.ports, g (y,j)) =
      intensity G.beta b * (G.visit b).E g := by
  rw [labels,Law.E_joint]
  simp only [Law.E_sum]
  exact G.spoke b G.depth fun v t => (G.colour b (v.board,t)).E fun c =>
    g (((v.board,t),c),v.root)

theorem visit_pos {b : Bool} {z : Point} (h : 0 < (G.visit b).atom z) :
    0 < (G.labels b).atom z.1 ∧ (focus z).fits := by
  obtain ⟨v,hv,ht⟩ := (Law.atom_bind_pos _ _ _).mp h
  obtain ⟨t,h₁,hc⟩ := (Law.atom_bind_pos _ _ _).mp ht
  obtain ⟨c,h₂,rfl⟩ := (Law.atom_map_pos _ _ _).mp hc
  exact ⟨(Law.joint_pos _ _ _).mpr ⟨(Law.joint_pos _ _ _).mpr ⟨(G.tip_pos hv).1,h₁⟩,h₂⟩,
    (G.tip_pos hv).2⟩

theorem visit_map (b : Bool) : (G.visit b).map (center G.depth b) = G.tags := by
  apply Law.ext
  intro f
  apply mul_left_cancel₀ (G.intensity_pos b).ne'
  exact (G.visit_E b (f ∘ center G.depth b)).symm.trans (G.balance b f)

def move (b : Bool) := (G.visit b).fiber (center G.depth b)

theorem move_pos {b : Bool} {i : Tag} (hi : 0 < G.tags.atom i) {z : Point}
    (h : 0 < (G.move b i).atom z) :
    0 < (G.visit b).atom z ∧ center G.depth b z = i :=
  ((G.visit b).fiber_pos _ (by rwa [G.visit_map]) _).mp h

theorem move_E (b : Bool) (g : Tag → Point → ℝ) :
    G.tags.E (fun i => (G.move b i).E (g i)) =
      (G.visit b).E (fun z => g (center G.depth b z) z) := by
  rw [← G.visit_map b]
  exact Law.cond_E _ _ _

theorem reverse_visit (b : Bool) (g : Point → ℕ → ℝ) :
    (G.visit b).E (fun z => ∑ i ∈ (focus z).rest, g z i) =
      (G.visit b).E (fun z => ∑ i ∈ (focus z).rest, g (z.1,i) z.2) := by
  apply mul_left_cancel₀ (G.intensity_pos b).ne'
  rw [← G.visit_E,← G.visit_E]
  apply Law.E_congr
  intro y
  simp only [focus,Focus.rest,← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [ne_comm]

end Plant

end ThreeSat.Network
