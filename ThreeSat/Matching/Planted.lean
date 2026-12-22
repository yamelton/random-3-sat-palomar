module
public import ThreeSat.Matching.Sockets
import all ThreeSat.Matching.Sockets
@[expose] public section


/-! The planted graph law for fixed labelled public classes. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β A B X Y ι κ : Type*}

abbrev Marks (α β X Y : Type*) := (α → X) × (β → Y)
abbrev Wires (α β : Type*) := Edges (α × ℕ) (β × ℕ)
abbrev World (α β X Y : Type*) := Marks α β X Y × Wires α β

def firstTags (L : Side A X ι) (x : Marks α β X Y) := L.colour x.1
def secondTags (R : Side B Y ι) (x : Marks α β X Y) := R.colour x.2

structure Fits [Fintype X] [Fintype Y] (L : Side A X ι) (R : Side B Y ι)
    (a : α → A) (b : β → B) (s : Finset α) (t : Finset β)
    (n : X → ℕ) (k : Y → ℕ) (m : ι → ℕ) : Prop where
  left : hist a s = collect L.classOf n
  right : hist b t = collect R.classOf k
  leftRoom : m ≤ L.pools n
  rightRoom : m ≤ R.pools k

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def marks (L : Side A X ι) (R : Side B Y ι) (a : α → A) (b : β → B)
    (s : Finset α) (t : Finset β) (n : X → ℕ) (k : Y → ℕ) :=
  (Law.draw (labels a L.classOf s n)).prod (Law.draw (labels b R.classOf t k))

def planted (L : Side A X ι) (R : Side B Y ι) (a : α → A) (b : β → B)
    (s : Finset α) (t : Finset β) (n : X → ℕ) (k : Y → ℕ) (m : ι → ℕ) :=
  graph (marks L R a b s t n k) (firstTags L) (secondTags R) (L.slots a s) (R.slots b t) m

variable [Fintype A] [Fintype B] {L : Side A X ι} {R : Side B Y ι}
    {a : α → A} {b : β → B} {s : Finset α} {t : Finset β}
    {n : X → ℕ} {k : Y → ℕ} {m : ι → ℕ} {v : α} {y : X}

theorem marks_pos (hl : hist a s = collect L.classOf n) (hr : hist b t = collect R.classOf k)
    (x : Marks α β X Y) :
    0 < (marks L R a b s t n k).atom x ↔ Placed a L.classOf s n x.1 ∧ Placed b R.classOf t k x.2 := by
  rcases x with ⟨x,y⟩
  rw [marks,Law.prod_atom,mul_pos_iff,Law.draw_pos (labels_exist.mpr hl),
    Law.draw_pos (labels_exist.mpr hr),mem_labels,mem_labels,or_iff_left]
  exact fun H => (Law.atom_nn _ _).not_gt H.1

theorem Fits.feasible (h : Fits L R a b s t n k m) :
    Feasible (marks L R a b s t n k) (firstTags L) (secondTags R) (L.slots a s) (R.slots b t) m := by
  intro x hx
  obtain ⟨hl,hr⟩ := (marks_pos h.left h.right x).mp hx
  rw [firstTags,secondTags,L.palette _ hl,R.palette _ hr]
  exact ⟨h.leftRoom,h.rightRoom⟩

theorem Fits.support [Fintype ι] (h : Fits L R a b s t n k m) (x : World α β X Y) :
    0 < (planted L R a b s t n k m).atom x ↔
      (Placed a L.classOf s n x.1.1 ∧ Placed b R.classOf t k x.1.2) ∧
      Fills (L.colour x.1.1) (R.colour x.1.2) (L.slots a s) (R.slots b t) m x.2 := by
  rcases x with ⟨x,r⟩
  rw [planted,graph_pos h.feasible,marks_pos h.left h.right]
  rfl

def clearLeft (v : α) (x : Marks α β X Y) : Marks α β X Y :=
  (setAt v (Classical.arbitrary X) x.1,x.2)

omit [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem slots_step' (L : Side A X ι) (a : α → A) (s : Finset α) (v : α) :
    L.slots a (insert v s) =
      @Union.union _ (@Finset.instUnion _ (fun x y => Classical.propDecidable (x = y)))
        (L.slots a s) (Side.block v (L.width (a v))) := by
  rw [L.slots_step]
  congr 2
  funext x y
  exact Subsingleton.elim _ _

theorem Fits.unmark (h : Fits L R a b (insert v s) t (n + unitCount y) k m)
    (hv : v ∉ s) (hy : L.classOf y = a v) :
    Removes (marks L R a b (insert v s) t (n + unitCount y) k)
      (marks L R a b s t n k) (firstTags L) (secondTags R)
      (L.slots a s) (Side.block v (L.width (a v))) (R.slots b t)
      (fun x => x.1 v = y) (clearLeft v)
      ((n y + 1:ℝ) / (hist a s (a v) + 1:ℝ)) (fun e => L.tag y e.2)
      (L.pools (n + unitCount y)) := by
  have he := h.left
  rw [hist_succ _ hv,collect_add,collect_unit,hy] at he
  refine ⟨(label_slice (add_right_cancel he) hv hy).prod_right _,?_,?_,?_,?_⟩
  · intro x _ _ p hp
    exact L.colour_old _ hv _ _ hp
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ he _ hp => L.colour_new _ he _ hp
  · intro x hx
    rw [← slots_step' L a s v]
    exact L.palette a ((marks_pos h.left h.right _).mp hx).1

end ThreeSat.Matching
