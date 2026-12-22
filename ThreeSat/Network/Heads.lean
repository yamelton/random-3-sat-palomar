module
public import ThreeSat.Network.Point
import all ThreeSat.Network.Point
@[expose] public section


/-! The distinguished-socket sampling used by the abstract template
has exactly the conditional law of the oriented star. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

namespace Plant
variable (G : Plant)

open ThreeSat.Explore

def readHead {b : Bool} (x : Head (G.face b)) : Point := (x.1.val,x.2)

theorem read_center {b : Bool} {i : G.I} (x : Head (G.face b))
    (h : x ∈ heads (G.face b) i) : center G.depth b (G.readHead x) = i.val := by
  obtain ⟨hj,hi⟩ := mem_heads.mp h
  exact (G.val_port x.1 hj).symm.trans (congrArg Subtype.val hi)

theorem draw_pos {b : Bool} {i : G.I} {x : Head (G.face b)}
    (h : 0 < (drawHead (G.face b) i).atom x) :
    x.2 ∈ x.1.val.1.1.ports ∧ G.port x.1 x.2 = i := by
  have he : x ∈ heads (G.face b) i := by
    by_contra hn
    simp [drawHead,Law.weighted,Law.atom,Law.mass,ind,hn] at h
  exact mem_heads.mp he

theorem read_E (b : Bool) (g : Tag → Point → ℝ) :
    ∑ i : G.I, G.paint.e i * (drawHead (G.face b) i).E
        (fun z => g i.val (G.readHead z)) =
      G.volume * (G.visit b).E (fun z => g (center G.depth b z) z) := by
  refine (Channel.across (G.face b) (fun i y j => g i.val (y.val,j))).trans ?_
  rw [← G.stock_intensity b,mul_assoc,← G.visit_E,Law.E_live,mul_sum]
  refine sum_congr rfl fun (x : G.X b) _ => ?_
  change G.stock b * (G.labels b).atom x * _ = _
  rw [mul_assoc]
  refine congrArg (G.stock b * ·) (congrArg ((G.labels b).atom x * ·)
    (sum_congr rfl fun j hj => ?_))
  exact congrArg (fun t => g t (x.val,j)) (G.val_port x hj)

theorem drawn (b : Bool) (i : G.I) :
    (drawHead (G.face b) i).map G.readHead = G.move b i := by
  apply Law.ext
  intro f
  have he := G.read_E b (fun t z => ind (t = i.val)*f z)
  rw [← G.move_E b (fun t z => ind (t = i.val)*f z)] at he
  simp only [Law.E_scale] at he
  rw [Law.indicator] at he
  have hh (t : G.I) :
      G.paint.e t * (drawHead (G.face b) t).E
        (fun z => ind (t.val = i.val) * f (G.readHead z)) =
      if t = i then G.paint.e i * (drawHead (G.face b) i).E (fun z => f (G.readHead z)) else 0 := by
    by_cases h : t = i
    · simp [h]
    · simp [h,ind_false (show t.val ≠ i.val from fun he => h (Subtype.ext he))]
  simp only [Law.E_scale] at hh
  simp only [hh,sum_ite_eq',mem_univ,if_true] at he
  rw [← mul_assoc] at he
  exact mul_left_cancel₀ (G.paint.active i).1.ne' he

end Plant

end ThreeSat.Network
