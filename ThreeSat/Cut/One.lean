module
public import ThreeSat.Cut.Joint
import all ThreeSat.Cut.Joint
public import ThreeSat.Network.Loss
import all ThreeSat.Network.Loss
@[expose] public section


/-! Any bounded one-step error can be propagated a fixed number of
times. Large degrees are charged to a second moment of the pointed
vertex law. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}


abbrev Message (M : Type) := Hist → State → Law (Signal M)
abbrev Response := Hist → State → ℝ

def arrival (z : Point) (j : ℕ) := (z.1.1.2 j,z.1.2 j)
def inbox (L : Message M) (z : Point) : Law (Signal M) :=
  (Law.batch (focus z).rest (fun j => L (z.1.1.2 j) (z.1.2 j))).map
    (Signal.node (focus z) (away z))

theorem inbox_record (n : ℕ) (b : Bool) (L : Message M) (z : Point) :
    record n b (Plant.inward (!b) L) z = inbox L (mask z) := by
  rw [record,inbox,mask,away_restore]
  apply congrArg (fun p => Law.map p (Signal.node (focus z) (away z)))
  unfold stream
  apply Law.batch_congr
  intro i hi
  simp only [Plant.inward,tag,key,outside,restore,
    Function.update_of_ne (show i ≠ z.2 from Focus.other hi)]

namespace Plant
variable (G : Plant)

def advance (b : Bool) (H : Advice) (L : Message M) : Message M :=
  fun x s => (H b x s).bind (inbox L)

theorem max_loss {M : ℝ} (hm : G.Children M) (b : Bool) (g : Tag → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    (G.visit b).E (fun z => ∑ j ∈ (focus z).rest, g (tag G.depth b z.1 j)) ≤
      t * G.tags.E g + M/t := by
  rw [G.reverse_visit b (fun z j => g (tag G.depth b z.1 j))]
  have he : (G.visit b).E (fun z => ((focus z).rest.card:ℝ)^2) ≤ M := by
    simpa only [visit,Law.E_bind,Law.E_map,focus,Law.E_const] using hm.2 b
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right he ht.le))
  rw [← G.visit_map b,Law.E_map,← Law.E_scale,← Law.E_div,← Law.E_add]
  apply Law.E_mono
  intro z
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  let a := g (center G.depth b z)
  let c : ℝ := (focus z).rest.card
  have ha : a ∈ Set.Icc (0:ℝ) 1 := hg _
  have hc : 0 ≤ c := by unfold c; positivity
  change c*a ≤ t*a + c^2/t
  rcases le_total c t with h|h
  · exact (mul_le_mul_of_nonneg_right h ha.1).trans (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_of_le_one_right hc ha.2).trans (le_add_of_nonneg_of_le
      (mul_nonneg ht.le ha.1) ((le_div_iff₀ ht).mpr (by nlinarith only [h,hc])))

theorem propagate_cost {B : ℝ} (hm : G.Children B) (b : Bool) (K J : Kernel M)
    {t : ℝ} (ht : 0 < t) :
    G.deviation (G.fire b K) (G.fire b J) ≤ t * G.deviation K J + B/t := by
  refine le_trans ?_ (G.max_loss hm b (fun i => (K i).tv (J i))
    (fun i => Law.tv_range _ _) ht)
  let g (z : Point) := ∑ j ∈ (focus z).rest, (K (tag G.depth b z.1 j)).tv (J (tag G.depth b z.1 j))
  refine le_trans ?_ (G.move_E b (fun _ z => g z)).le
  apply Law.E_mono
  intro i
  exact ((G.move b i).tv_kernel _ _).trans (Law.E_mono _ fun _ =>
    (Law.tv_map _ _ _).trans (Law.batch_tv _ _))

theorem fire_cost (H : Advice) (b : Bool) (L : Message M) :
    G.deviation (G.fire b (inward (!b) L)) (inward b (advance b H L)) ≤ G.localError H b := by
  apply Law.E_mono
  intro i
  have he : G.fire b (inward (!b) L) i = (G.silent b i).bind (inbox L) := by
    apply Law.ext
    intro f
    simp only [fire,silent,Law.E_map,Law.E_bind,inbox_record]
  rw [he]
  exact Law.tv_bind _ _ _

theorem advance_cost {B : ℝ} (hm : G.Children B) (H : Advice) (b : Bool) (K : Kernel M)
    (L : Message M) {t : ℝ} (ht : 0 < t) :
    G.deviation (G.fire b K) (inward b (advance b H L)) ≤
      t * G.deviation K (inward (!b) L) + B/t + G.localError H b := by
  refine le_trans ?_ (add_le_add (G.propagate_cost hm b K _ ht) (G.fire_cost H b L))
  rw [deviation,deviation,deviation,← Law.E_add]
  exact Law.E_mono _ fun _ => Law.tv_triangle _ _ _

end Plant

end ThreeSat.Network
