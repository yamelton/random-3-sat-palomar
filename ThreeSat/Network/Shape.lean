module
public import ThreeSat.Network.Readable
import all ThreeSat.Network.Readable
public import ThreeSat.Network.Mass
import all ThreeSat.Network.Mass
@[expose] public section


/-! The entropy of the two collections of entering histories cancels
the entropy of the edge types. Only the original board law remains. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

open ThreeSat.Encode

def Frame.order (F : Frame) := (F.vertex true).E fun a => log (a.n.factorial:ℝ)
def Frame.penalty (F : Frame) :=
  F.beta * (1 + log 2 - log F.beta) + F.order - (F.vertex true).H

namespace Plant
variable (G : Plant)

theorem order : Format.orderMass G.model = G.unit * G.order := by
  refine (G.face_sum true (fun a => log (a.1.n.factorial:ℝ))).trans ?_
  simp only [stock,Frame.mass,if_true,mul_one,stars,Frame.classes,Law.E_joint,Law.E_const]
  rfl

theorem star_entropy (b : Bool) :
    massH (G.face b).mass = G.stock b * (G.vertex b).H +
      G.volume * (G.history (!b) G.depth).H := by
  rw [G.face_H,stars,Frame.classes,Law.joint_H]
  simp only [iid,Law.H_iid,Board.ports,card_range,Law.E_mul]
  rw [G.width,mul_add,← mul_assoc,G.stock_intensity]

theorem shape (h : Canonical G.toFrame) :
    Format.shape G.model = G.unit * (G.vertex true).H := by
  change massH (G.face true).mass + massH (G.face false).mass - massH G.paint.mass = _
  have he : (G.vertex false).H = 0 := by simp [h.fixed,Law.H,Law.atom,Law.mass]
  rw [G.star_entropy,G.star_entropy,G.paint_H,keys,Frame.pairs,Law.prod_H,he]
  simp only [stock,Frame.mass,if_true,Bool.not_true,Bool.not_false,mul_one,mul_zero]
  ring

theorem surplus (h : Canonical G.toFrame) : Format.surplus G.model = G.unit * G.penalty := by
  rw [Format.surplus,G.e_mass,G.v_mass,G.order,G.shape h,volume,
    log_mul G.unit_pos.ne' (by norm_num : (2:ℝ) ≠ 0),log_mul G.unit_pos.ne' G.pos.ne',
    Frame.penalty]
  ring

theorem cost (h : Canonical G.toFrame) (u : ℝ) :
    G.format.cost u = G.unit * (G.penalty + blank u) := by
  have he : G.format.endMass = 0 := by
    unfold Format.endMass
    exact sum_eq_zero fun _ _ => by simp [format]
  rw [Format.cost,G.surplus h,G.v_mass,he,zero_mul,add_zero,mul_add G.unit]

end Plant

end ThreeSat.Network

