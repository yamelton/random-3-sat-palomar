module
public import ThreeSat.Matching.Graph
import all ThreeSat.Matching.Graph
@[expose] public section


/-! Ordered socket lists, with colours determined by a hidden vertex label. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

structure Side (A X ι : Type*) where
  classOf : X → A
  width : A → ℕ
  tag : X → ℕ → ι

namespace Side

variable {α A X ι : Type*}

def block (v : α) (k : ℕ) := ({v} : Finset α) ×ˢ range k

theorem mem_block {v : α} {k : ℕ} {e : α × ℕ} :
    e ∈ block v k ↔ e.1 = v ∧ e.2 < k := by
  rw [block,mem_product,mem_singleton,mem_range]

theorem block_size (v : α) (k : ℕ) : (block v k).card = k := by
  simp [block]

theorem block_image (v : α) (k : ℕ) : block v k = (range k).image (Prod.mk v) := by
  ext e
  cases e
  simp [mem_block,eq_comm,and_comm]

variable (S : Side A X ι) (a : α → A)
def slots (s : Finset α) := s.biUnion fun v => block v (S.width (a v))
def colour (x : α → X) (p : α × ℕ) := S.tag (x p.1) p.2
def row (x : X) := hist (S.tag x) (range (S.width (S.classOf x)))
def pools [Fintype X] (n : X → ℕ) (i : ι) := ∑ x, n x * S.row x i

variable {s : Finset α} {x : α → X} {v : α} {p : α × ℕ} {n : X → ℕ}
@[simp] theorem mem_slots :
    p ∈ S.slots a s ↔ p.1 ∈ s ∧ p.2 < S.width (a p.1) := by
  rw [slots,mem_biUnion]
  simp [mem_block]

theorem slots_step (s : Finset α) (v : α) :
    S.slots a (insert v s) = S.slots a s ∪ block v (S.width (a v)) := by
  ext e
  simp only [mem_slots,mem_union,mem_block,mem_insert]
  constructor
  · rintro ⟨h,hh⟩
    rcases h with h|h
    · exact .inr ⟨h,h ▸ hh⟩
    · exact .inl ⟨h,hh⟩
  · rintro (⟨h,hh⟩|⟨h,hh⟩)
    · exact ⟨.inr h,hh⟩
    · exact ⟨.inl h,h.symm ▸ hh⟩

theorem detached (hv : v ∉ s) : Disjoint (S.slots a s) (block v (S.width (a v))) := by
  intro t ht hv' e he
  have he₁ := ((S.mem_slots a).mp (ht he)).1
  have he₂ := (mem_block.mp (hv' he)).1
  exact False.elim (hv (he₂ ▸ he₁))

theorem block_hist (v : α) (k : ℕ) (x : α → X) :
    hist (S.colour x) (block v k) = hist (S.tag (x v)) (range k) := by
  rw [block_image,hist_image _ (Prod.mk_right_injective v).injOn]
  rfl

theorem counts (s : Finset α) (x : α → X) (h : ∀ v ∈ s, S.classOf (x v) = a v) (i : ι) :
    hist (S.colour x) (S.slots a s) i = ∑ v ∈ s, S.row (x v) i := by
  induction s using Finset.induction_on with
  | empty => simp [hist,cell,slots]
  | @insert v s hv ih =>
    rw [S.slots_step,hist_union _ (S.detached a hv),Pi.add_apply,ih
      (fun u hu => h _ (mem_insert_of_mem hu)),sum_insert hv,S.block_hist,add_comm]
    simp [row,h v (mem_insert_self _ _)]

theorem palette [Nonempty X] [Fintype X] (h : Placed a S.classOf s n x) :
    hist (S.colour x) (S.slots a s) = S.pools n := by
  funext i
  rw [S.counts a _ _ h.allowed,pools,← h.count,
    ← sum_fiberwise_of_maps_to (g := x) (fun v _ => mem_univ (x v)) (fun v => S.row (x v) i)]
  apply sum_congr rfl
  intro y _
  have he : (∑ v ∈ cell x s y, S.row (x v) i) = ∑ _v ∈ cell x s y, S.row y i :=
    sum_congr rfl fun v hv => by rw [(mem_cell.mp hv).2]
  rw [sum_const,smul_eq_mul] at he
  exact he

theorem pools_add [Fintype X] (n m : X → ℕ) : S.pools (n+m) = S.pools n + S.pools m := by
  funext i
  simp [pools,add_mul,sum_add_distrib]

theorem pools_single [Fintype X] (y : X) : S.pools (unitCount y) = S.row y := by
  funext i
  simp [pools,unitCount]

theorem colour_old [Nonempty X] (hv : v ∉ s) (x : α → X) (p : α × ℕ) (hp : p ∈ S.slots a s) :
    S.colour x p = S.colour (setAt v (Classical.arbitrary X) x) p := by
  rw [colour,colour,unchanged _ hv x _ ((S.mem_slots _).mp hp).1]

theorem colour_new {y : X} (hx : x v = y) (p : α × ℕ) (hp : p ∈ block v (S.width (a v))) :
    S.colour x p = S.tag y p.2 := by rw [colour,(mem_block.mp hp).1,hx]

end Side
end ThreeSat.Matching
