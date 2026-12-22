module
public import ThreeSat.Matching.Rename
import all ThreeSat.Matching.Rename
@[expose] public section

open Finset ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α β A B X Y ι : Type*}

def liftPort (p : α → α) (s : α × ℕ) := (p s.1,s.2)
def renameWorld (p : α → α) (z : World α β X Y) : World α β X Y :=
  ((z.1.1 ∘ p,z.1.2),rename (liftPort p) z.2)

variable {p : α → α}
theorem port_inv (h : Function.Involutive p) : Function.Involutive (liftPort p) :=
  fun _ => Prod.ext (h _) rfl

theorem world_inv (h : Function.Involutive p) :
    Function.Involutive (renameWorld (β := β) (X := X) (Y := Y) p) :=
  fun _ => Prod.ext (Prod.ext (funext fun _ => congrArg _ (h _)) rfl) (rename_inv (port_inv h) _)

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype ι]
  [Fintype A] [Fintype B] {L : Side A X ι} {R : Side B Y ι}
  {a : α → A} {b : β → B} {s : Finset α} {t : Finset β}
  {n : X → ℕ} {k : Y → ℕ} {m : ι → ℕ}

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype ι]
  [Fintype A] [Fintype B] in
theorem lift_slots (L : Side A X ι) (hs : ∀ v ∈ s, p v ∈ s) (ha : ∀ v, a (p v) = a v)
    (x : α × ℕ) (hx : x ∈ L.slots a s) : liftPort p x ∈ L.slots a s := by
  obtain ⟨hv,hi⟩ := (L.mem_slots _).mp hx
  exact (L.mem_slots _).mpr ⟨hs _ hv,by simp [liftPort,ha,hi]⟩

theorem Fits.rename_world (hf : Fits L R a b s t n k m)
    (h : Function.Involutive p) (hs : ∀ v ∈ s, p v ∈ s) (ha : ∀ v, a (p v) = a v) :
    (planted L R a b s t n k m).map (renameWorld p) = planted L R a b s t n k m := by
  let P := Law.draw (labels a L.classOf s n)
  let Q := Law.draw (labels b R.classOf t k)
  have he : P.map (fun x => x ∘ p) = P := rename_labels (labels_exist.mpr hf.left) h hs ha
  apply Law.ext
  intro f
  simp only [planted,graph,marks,Law.E_map,Law.E_joint,Law.E_prod,firstTags,secondTags,renameWorld]
  conv_rhs => rw [← show _ = Law.draw (labels a L.classOf s n) from he,Law.E_map]
  apply Law.E_congr_pos
  intro x hx
  apply Law.E_congr_pos
  intro y hy
  have hb : (batch (L.colour x) (R.colour y) (L.slots a s) (R.slots b t) m).Nonempty :=
    exists_batch.mpr (hf.feasible (x,y) ((P.prod_pos Q _).mpr ⟨hx,hy⟩))
  have hw (u : α × ℕ) : L.colour (x ∘ p) (liftPort p u) = L.colour x u := by
    simp [Side.colour,liftPort,h u.1]
  rw [← rename_draw hb (port_inv h) (lift_slots L hs ha) hw]
  rfl

end ThreeSat.Matching
