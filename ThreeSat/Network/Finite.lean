module
public import ThreeSat.Network.Plant
import all ThreeSat.Network.Plant
@[expose] public section


/-! Scale by a common unit so that even an edge mass is strictly
less than one, and pass to the supports. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

namespace Plant
variable (G : Plant)

def unit := 1 / (2+G.beta)
def stock (b : Bool) := G.unit * G.mass b
def volume := G.unit * G.beta

theorem unit_pos : 0 < G.unit := one_div_pos.mpr (by linarith only [G.pos])

theorem volume_range : G.volume ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨mul_pos G.unit_pos G.pos,by
    rw [volume,unit,one_div,inv_mul_lt_iff₀ (by linarith only [G.pos] : 0 < 2+G.beta)]
    linarith⟩

theorem stock_range (b : Bool) : G.stock b ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨mul_pos G.unit_pos (G.mass_pos b),by
    rw [stock,unit,one_div,inv_mul_lt_iff₀ (by linarith only [G.pos] : 0 < 2+G.beta)]
    cases b <;> simp only [Frame.mass,Frame.ratio,Bool.false_eq_true,if_false,if_true] <;>
      linarith only [G.pos]⟩

theorem stock_intensity (b : Bool) : G.stock b * intensity G.beta b = G.volume := by
  rw [stock,mul_assoc,G.socket_mass]
  rfl

theorem ontoKey : Function.Surjective G.visibleKey := by
  intro k
  obtain ⟨s,hs⟩ := Classical.arbitrary (G.state k).Live
  exact ⟨⟨(k,s),(Law.joint_pos _ _ _).mpr ⟨k.2,hs⟩⟩,rfl⟩

theorem ontoClass (b : Bool) : Function.Surjective (G.visible (b := b)) := by
  intro a
  obtain ⟨c,hc⟩ := Classical.arbitrary (G.colour b a).Live
  exact ⟨⟨(a,c),(Law.joint_pos _ _ _).mpr ⟨a.2,hc⟩⟩,rfl⟩

def paint : Palette where
  I := G.I
  K := G.K
  f := G.visibleKey
  onto := G.ontoKey
  e i := G.volume * G.tags.atom i
  active := G.tags.open_range _ G.volume_range

def side (b : Bool) : Side (G.A b) (G.X b) G.I where
  classOf := G.visible
  width a := a.val.1.n
  tag := G.port

theorem row (b : Bool) (x : G.X b) (i : G.I) :
    ((G.side b).row x i : ℝ) = ∑ j ∈ x.val.1.1.ports, ind (tag G.depth b x j = i.val) := by
  have he : ((G.side b).row x i : ℝ) =
      ∑ j ∈ x.val.1.1.ports, ind (G.port x j = i) := by
    change ((cell (G.port x) x.val.1.1.ports i).card:ℝ) = _
    rw [show ∀ s : Finset ℕ, (s.card:ℝ) = ∑ _i ∈ s, (1:ℝ) from fun s => by simp,cell,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : G.port x j = i <;> simp [h]
  exact he.trans (sum_congr rfl fun j hj => by rw [Subtype.ext_iff,G.val_port x hj])

theorem counts (b : Bool) (i : G.I) :
    ∑ x : G.X b, G.stock b * (G.labels b).atom x * (G.side b).row x i = G.paint.e i := by
  have he := G.balance b (fun t => ind (t = i.val))
  change (G.labels b).E _ = _ * G.tags.atom i.val at he
  rw [Law.E_live] at he
  have hh := congrArg (G.stock b * ·) he
  dsimp only at hh
  rw [← mul_assoc,G.stock_intensity,mul_sum] at hh
  simp only [G.row,mul_assoc]
  exact hh

def face (b : Bool) : Face G.paint where
  A := G.A b
  X := G.X b
  S := G.side b
  publicTag := G.exposed
  onto := G.ontoClass b
  visible x _ h := G.relabel x (mem_range.mpr h)
  d x := G.stock b * (G.labels b).atom x
  active := (G.labels b).open_range _ (G.stock_range b)
  balance := G.counts b

def model : Template where
  P := G.paint
  L := G.face true
  R := G.face false
  C := G.X true ⊕ G.X false ⊕ G.I
  coord := Equiv.refl _

def turn (b : Bool) : Template := if b then G.model else G.model.flip

theorem three_at (a : G.A false) : a.val.1.n = 3 :=
  G.three _ (G.class_pos a.2).1

def format : Encode.Format G.model where
  three := G.three_at
  sign a := a.val.1.sign
  terminal _ := False

end Plant

end ThreeSat.Network
