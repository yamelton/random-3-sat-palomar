module
public import ThreeSat.Network.Heads
import all ThreeSat.Network.Heads
@[expose] public section


/-! An observation retains the new public information on its own
side. Copies of the parent history are omitted and can be restored
using the public edge key. All depths have a common output alphabet. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

inductive Signal (M : Type) where
  | blank
  | leaf (m : M)
  | node (v : Focus) (t : Row Hist) (sons : ℕ → Signal M)

instance : Inhabited (Signal M) := ⟨Signal.blank⟩

abbrev Kernel (M : Type) := Tag → Law (Signal M)

def stream (d : ℕ) (b : Bool) (L : Kernel M) (z : Point) :=
  Law.batch (focus z).rest (fun i => L (tag d b z.1 i))

def record (d : ℕ) (b : Bool) (L : Kernel M) (z : Point) :=
  (stream d b L z).map (Signal.node (focus z) (away z))

def info {Y Ω : Type} (P : Law Y) (K : Y → Law Ω) :=
  (P.joint K).MI Prod.fst Prod.snd

theorem info_eq {Y Ω : Type} (P : Law Y) (K : Y → Law Ω) :
    info P K = (P.bind K).H - P.E (fun y => (K y).H) :=
  Law.MI_kernel _ _

theorem info_congr {Y Ω : Type} {P : Law Y} {K L : Y → Law Ω}
    (h : ∀ i, 0 < P.atom i → K i = L i) : info P K = info P L := by
  have he : P.joint K = P.joint L :=
    Law.ext fun f => P.E_congr_pos (fun i hi => by
      change (K i).E (fun y => f (i,y)) = (L i).E _
      rw [h i hi])
  rw [info,info,he]

theorem info_restrict {Y Z Ω : Type} (P : Law Y) (f : Y → Z) (K : Z → Law Ω) :
    info (P.map f) K = info P (fun y => K (f y)) := by rw [info_eq,info_eq]; rfl

theorem info_map {Y Ω Γ : Type} (P : Law Y) (K : Y → Law Ω) (f : Ω → Γ)
    (h : ∀ i j x y, 0 < (K i).atom x → 0 < (K j).atom y → f x = f y → x = y) :
    info P (fun i => (K i).map f) = info P K := by
  have ht : (P.bind K).map f = P.bind (fun i => (K i).map f) := rfl
  rw [info_eq,info_eq,← ht,Law.map_injective _ _ (by
    intro x y hx hy
    obtain ⟨i,_,h₁⟩ := (Law.atom_bind_pos _ _ _).mp hx
    obtain ⟨j,_,h₂⟩ := (Law.atom_bind_pos _ _ _).mp hy
    exact h i j x y h₁ h₂)]
  exact congrArg (_ - ·) (P.E_congr fun i => Law.map_injective _ _ (h i i))

namespace Plant
variable (G : Plant)

def fire (b : Bool) (L : Kernel M) : Kernel M :=
  fun i => (G.move b i).bind (record G.depth b L)

def grow (L : Bool → Kernel M) : ℕ → Bool → Kernel M
  | 0, b => L b
  | n+1, b => G.fire b (grow L n (!b))

def starRead (b : Bool) (L : Kernel M) (a : Star) (c : Configuration) :=
  Law.batch a.1.ports (fun i => L (key G.depth b a i,c i))

def edgeRead (L R : Kernel M) (k : Key) (s : State) := (L (k,s)).prod (R (k,s))

def starMI (b : Bool) (L : Kernel M) :=
  (G.stars b).E fun a => info (G.colour b a) (G.starRead b L a)
def edgeMI (L R : Kernel M) := G.keys.E fun k => info (G.state k) (edgeRead L R k)

def totalMI (L R : Kernel M) :=
  G.beta * G.edgeMI L R - G.starMI true R - G.ratio * G.starMI false L

end Plant

end ThreeSat.Network

