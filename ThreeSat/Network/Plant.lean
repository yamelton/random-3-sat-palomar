module
public import ThreeSat.Network.Reversal
import all ThreeSat.Network.Reversal
public import ThreeSat.Law.Live
import all ThreeSat.Law.Live
@[expose] public section


/-! A finite coloured history process. Only the laws at a star and
at an edge are needed. Consistency means balance of their incidences. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

structure Plant extends Frame where
  depth : ℕ
  colour : Bool → Star → Law Configuration
  state : Key → Law State
  balance : ∀ b (f : Tag → ℝ),
    ((toFrame.classes b depth).joint (colour b)).E
        (fun x => ∑ j ∈ x.1.1.ports, f (tag depth b x j)) =
      intensity beta b * ((toFrame.pairs depth).joint state).E f

namespace Plant
variable (G : Plant)

def stars (b : Bool) := G.classes b G.depth
def keys := G.pairs G.depth
def labels (b : Bool) := (G.stars b).joint (G.colour b)
def tags := G.keys.joint G.state

abbrev X (b : Bool) := (G.labels b).Live
abbrev A (b : Bool) := (G.stars b).Live
abbrev I := G.tags.Live
abbrev K := G.keys.Live

theorem labels_pos {b : Bool} (x : G.X b) :
    0 < (G.stars b).atom x.val.1 ∧ 0 < (G.colour b x.val.1).atom x.val.2 :=
  (Law.joint_pos _ _ _).mp x.2

theorem tags_pos (i : G.I) :
    0 < G.keys.atom i.val.1 ∧ 0 < (G.state i.val.1).atom i.val.2 :=
  (Law.joint_pos _ _ _).mp i.2

def visible {b : Bool} (x : G.X b) : G.A b := ⟨x.val.1,(G.labels_pos x).1⟩
def visibleKey (i : G.I) : G.K := ⟨i.val.1,(G.tags_pos i).1⟩
def port {b : Bool} (x : G.X b) (j : ℕ) : G.I := G.tags.live (tag G.depth b x j)
def exposed {b : Bool} (a : G.A b) (j : ℕ) : G.K := G.keys.live (key G.depth b a j)

theorem port_pos {b : Bool} (x : G.X b) {j : ℕ} (hj : j ∈ x.val.1.1.ports) :
    0 < G.tags.atom (tag G.depth b x j) := by
  let i := tag G.depth b x j
  have he := G.balance b (fun t => ind (t = i))
  change (G.labels b).E _ = _ * G.tags.atom i at he
  apply pos_of_mul_pos_right _ (G.intensity_pos b).le
  rw [← he,Law.E_eq]
  exact sum_pos' (fun y _ => mul_nonneg (Law.atom_nn _ _) (sum_nonneg fun _ _ => ind_nonneg _))
    ⟨x.val,(Law.mem _ _).mpr x.2,mul_pos x.2 (sum_pos' (fun _ _ => ind_nonneg _)
      ⟨j,hj,by simp [i]⟩)⟩

theorem val_port {b : Bool} (x : G.X b) {j : ℕ} (hj : j ∈ x.val.1.1.ports) :
    (G.port x j).val = tag G.depth b x j := G.tags.val_live (G.port_pos x hj)

theorem val_exposed {b : Bool} (a : G.A b) {j : ℕ} (hj : j ∈ a.val.1.ports) :
    (G.exposed a j).val = key G.depth b a j :=
  G.keys.val_live (G.key_pos a.2 hj)

theorem relabel {b : Bool} (x : G.X b) {j : ℕ} (hj : j ∈ x.val.1.1.ports) :
    G.visibleKey (G.port x j) = G.exposed (G.visible x) j :=
  Subtype.ext ((congrArg Prod.fst (G.val_port x hj)).trans
    (G.val_exposed (G.visible x) hj).symm)

end Plant

end ThreeSat.Network
