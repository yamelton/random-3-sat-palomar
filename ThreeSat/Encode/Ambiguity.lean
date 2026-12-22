module
public import ThreeSat.Encode.Recover
import all ThreeSat.Encode.Recover
public import ThreeSat.Encode.Complete
import all ThreeSat.Encode.Complete
@[expose] public section


/-! The loss of entropy after forgetting the classes and orders is bounded by
the sum of the log degree factorials and the cost of the sparse records. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {A B K : Type} {n m : ℕ}

abbrev Copy (A B : Type) (n m : ℕ) := Page A B n m × Text n m
def visible (D : Plan A B K) (z : Copy A B n m) := (z.2,z.1.extras D)
def ticket (z : Copy A B n m) := z.1.order

variable (P : Law (Page A B n m)) (D : Plan A B K) [NeZero n]

def writeOut := P.joint fun x => x.completion D
def paper := P.bind fun x => x.completion D

structure Bound (w e t : ℕ) (tax : ℝ) : Prop where
  good : ∀ x, 0 < P.atom x → x.Fits D
  links : ∀ x, 0 < P.atom x → x.order.card = w
  spare : ∀ x, 0 < P.atom x → (x.missingL D).card ≤ e
  flags : ∀ x, 0 < P.atom x → (marked (x.flags D)).card ≤ t
  order : ∀ x, 0 < P.atom x → log (fact (x.deg D)) ≤ tax

variable {P D} {w e t : ℕ} {tax : ℝ}
namespace Bound
variable (h : Bound P D w e t tax)
include h

theorem valid {z : Copy A B n m} (hz : 0 < (writeOut P D).atom z) :
    0 < P.atom z.1 ∧ z.1.Fits D ∧ z.1.Extends D z.2 := by
  rcases z with ⟨x,f⟩
  rw [writeOut,Law.joint_atom] at hz
  have hx := pos_of_mul_pos_left hz ((x.completion D).atom_nn f)
  exact ⟨hx,h.good x hx,(h.good x hx).complete (pos_of_mul_pos_right hz (P.atom_nn x))⟩

theorem ambiguity (hd : D.Readable) :
    (writeOut P D).H ≤ (writeOut P D).entropy (visible D) + tax := by
  have hi := (writeOut P D).map_injective (fun z => (visible D z,ticket z)) (by
    intro z z' hz hz' he
    obtain ⟨⟨hf,he⟩,ho⟩ := (show (z.2 = z'.2 ∧ z.1.extras D = z'.1.extras D) ∧
        z.1.order = z'.1.order by simpa only [visible,ticket,Prod.mk.injEq] using he)
    exact Prod.ext (Page.recover hd (h.valid hz).2.1 (h.valid hz').2.1
      (h.valid hz).2.2 (by rw [hf]; exact (h.valid hz').2.2) he ho) hf)
  rw [← hi,← Law.entropy,Law.chain]
  apply add_le_add le_rfl
  apply Law.E_le
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (Law.atom_map_pos _ _ _).mp hy
  obtain ⟨hp,hx,hf⟩ := h.valid hz
  refine (Law.H_le_log _ (s := z.1.options D z.2) ?_).trans ?_
  · intro r hr
    obtain ⟨z',hz',rfl⟩ := (Law.atom_map_pos _ _ _).mp ((Law.mem _ r).mp hr)
    obtain ⟨hz',he⟩ := (Law.fiber_pos _ _ hy _).mp hz'
    obtain ⟨hg,he⟩ := Prod.mk.inj he
    exact Page.options_mem hx (h.valid hz').2.1 hf (by rw [← hg]; exact (h.valid hz').2.2) he.symm
  · have hn := card_pos.mpr (show (z.1.options D z.2).Nonempty from
      ⟨_,Page.options_mem hx hx hf hf rfl⟩)
    exact (log_le_log (by positivity) (Nat.cast_le.mpr (Page.options_le hx hf))).trans
      (h.order _ hp)

theorem writeOut_H :
    (writeOut P D).H = P.H + (Fintype.card (Place m) * log (n * 2 : ℝ) -
        w * log (n * 2 : ℝ)) := by
  rw [writeOut,Law.joint_H]
  apply congrArg (P.H + ·)
  conv_rhs => rw [← P.E_const (Fintype.card (Place m) * log (n * 2 : ℝ) -
        w * log (n * 2 : ℝ))]
  apply P.E_congr_pos
  intro x hx
  rw [Page.completion_H,(h.good x hx).left_card,h.links x hx]

end Bound

end ThreeSat.Encode
