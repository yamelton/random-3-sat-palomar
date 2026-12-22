module
public import ThreeSat.Matching.Exchange
import all ThreeSat.Matching.Exchange
@[expose] public section


/-! Equivariance of a uniform matching under a relabeling on one side. -/
open Finset ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α β A B X Y ι : Type*}

def renameWire (p : α → α) (e : α × β) := (p e.1,e.2)
def rename (p : α → α) (r : Edges α β) := r.image (renameWire p)

variable {p : α → α} {r : Edges α β} {s : Finset α} {t : Finset β}

theorem wire_inv (h : Function.Involutive p) :
    Function.Involutive (renameWire (β := β) p) :=
  fun _ => Prod.ext (h _) rfl

theorem rename_inv (h : Function.Involutive p) :
    Function.Involutive (rename (β := β) p) := by
  intro r
  rw [rename,rename,image_image,(wire_inv h).comp_self,image_id]

theorem left_rename (p : α → α) (r : Edges α β) :
    left (rename p r) = (left r).image p := by
  rw [left,left,rename,image_image,image_image]
  rfl

theorem right_rename (p : α → α) (r : Edges α β) :
    right (rename p r) = right r := by
  rw [right,right,rename,image_image]
  rfl

theorem mem_left_rename (h : Function.Involutive p) (x : α) (r : Edges α β) :
    p x ∈ left (rename p r) ↔ x ∈ left r := by
  rw [left_rename,mem_image]
  exact ⟨fun ⟨y,hy,he⟩ => h.injective he ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

theorem Valid.rename (hr : Valid s t r) (h : Function.Involutive p)
    (hs : ∀ x ∈ s, p x ∈ s) : Valid s t (Matching.rename p r) := by
  constructor
  · intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp (hr.inside hw)
    exact mem_product.mpr ⟨hs _ ha,hb⟩
  · intro e he f hf heq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact congrArg (renameWire p) (hr.first hw hv (h.injective heq))
  · intro e he f hf heq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact congrArg (renameWire p) (hr.second hw hv heq)

variable {a a' : α → ι} {b : β → ι} {m : ι → ℕ}
theorem Fills.rename (hr : Fills a b s t m r) (h : Function.Involutive p)
    (hs : ∀ x ∈ s, p x ∈ s) (ha : ∀ x, a' (p x) = a x) :
    Fills a' b s t m (Matching.rename p r) := by
  refine ⟨hr.toValid.rename h hs,?_,?_⟩
  · intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact (ha _).trans (hr.agree _ hw)
  · rw [Matching.rename,hist_image _ (wire_inv h).injective.injOn]
    exact (hist_congr (fun _ _ => ha _)).trans hr.count

theorem rename_draw (hr : (batch a b s t m).Nonempty) (h : Function.Involutive p)
    (hs : ∀ x ∈ s, p x ∈ s) (ha : ∀ x, a' (p x) = a x) :
    (Law.draw (batch a b s t m)).map (rename p) = Law.draw (batch a' b s t m) :=
  Law.draw_bij hr _ (rename p) (fun _ he => mem_batch.mpr ((mem_batch.mp he).rename h hs ha))
    (fun _ he => mem_batch.mpr ((mem_batch.mp he).rename h hs fun x => by rw [← ha (p x),h x]))
    (fun _ _ => rename_inv h _) (fun _ _ => rename_inv h _)

variable [Nonempty X] {u : α → A} {c : X → A} {x : α → X} {n : X → ℕ}

theorem Placed.rename (hx : Placed u c s n x) (h : Function.Involutive p)
    (hs : ∀ v ∈ s, p v ∈ s) (hu : ∀ v, u (p v) = u v) :
    Placed u c s n (x ∘ p) := by
  constructor
  · exact fun v hv => (hx.allowed _ (hs _ hv)).trans (hu _)
  · have he : s.image p = s := by
      ext v
      rw [mem_image]
      exact ⟨by rintro ⟨w,hw,rfl⟩; exact hs _ hw,fun hv => ⟨p v,hs v hv,h v⟩⟩
    rw [← hist_image x h.injective.injOn,he,hx.count]
  · exact fun v hv => hx.outside _ (fun h' => hv ((h v) ▸ hs _ h'))

theorem rename_labels [Fintype X] (hr : (labels u c s n).Nonempty) (h : Function.Involutive p)
    (hs : ∀ v ∈ s, p v ∈ s) (hu : ∀ v, u (p v) = u v) :
    (Law.draw (labels u c s n)).map (fun x => x ∘ p) = Law.draw (labels u c s n) := by
  have he (x : α → X) (_ : x ∈ labels u c s n) : x ∘ p ∘ p = x :=
    funext fun v => congrArg x (h v)
  have he' (x : α → X) (hx : x ∈ labels u c s n) : x ∘ p ∈ labels u c s n :=
    mem_labels.mpr ((mem_labels.mp hx).rename h hs hu)
  exact Law.draw_bij hr _ (fun x => x ∘ p) he' he' he he

end ThreeSat.Matching
