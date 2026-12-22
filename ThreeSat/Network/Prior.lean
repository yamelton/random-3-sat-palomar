module
public import ThreeSat.Network.Mass
import all ThreeSat.Network.Mass
@[expose] public section


/-! Conditional colour laws can be read in their original alphabets.
No bound has to depend on the number of histories. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

namespace Plant
variable (G : Plant)


def readTuple {b : Bool} {a : G.A b} (y : (G.face b).Tuple a) := y.val.val.2
def readColour {k : G.K} (i : G.paint.Colour k) := i.val.val.2

theorem tuple_inj {b : Bool} {a : G.A b} :
    Function.Injective (G.readTuple (a := a)) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun t : G.A b => t.val) (x.property.trans y.property.symm)) he

theorem colour_inj {k : G.K} :
    Function.Injective (G.readColour (k := k)) := by
  intro i j he
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun t : G.K => t.val) (i.property.trans j.property.symm)) he

theorem tuple_val {b : Bool} {a : G.A b} (y : (G.face b).Tuple a) :
    y.val.val = (a.val,G.readTuple y) :=
  Prod.ext (congrArg (fun t : G.A b => t.val) y.property) rfl

theorem colour_val {k : G.K} (i : G.paint.Colour k) :
    i.val.val = (k.val,G.readColour i) :=
  Prod.ext (congrArg (fun t : G.K => t.val) i.property) rfl

theorem star_prior {b : Bool} (a : G.A b) :
    ((G.face b).prior a).map G.readTuple = G.colour b a := by
  apply Law.atom_rigid
  intro c hc
  obtain ⟨y,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hc
  erw [Law.atom_inj _ G.tuple_inj,Face.weight,G.face_mass]
  change G.stock b * (G.labels b).atom y.val.val / _ ≤ _
  rw [G.tuple_val,labels,Law.joint_atom,← mul_assoc,mul_div_cancel_left₀ _
    (mul_pos (G.stock_range b).1 a.2).ne']

theorem edge_prior (k : G.K) :
    (G.paint.prior k).map G.readColour = G.state k := by
  apply Law.atom_rigid
  intro c hc
  obtain ⟨i,_,rfl⟩ := (Law.atom_map_pos _ _ _).mp hc
  erw [Law.atom_inj _ G.colour_inj,Palette.weight,G.paint_mass]
  change G.volume * G.tags.atom i.val.val / _ ≤ _
  rw [G.colour_val,tags,Law.joint_atom,← mul_assoc,mul_div_cancel_left₀ _
    (mul_pos G.volume_range.1 k.2).ne']

end Plant

end ThreeSat.Network

