module
public import ThreeSat.Matching.Planted
import all ThreeSat.Matching.Planted
@[expose] public section


open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β A B X Y ι κ : Type*}

def bunch (v : α) (j : Finset ℕ) := j.image (Prod.mk v)
def stub (L : Side A X ι) (y : X) (p : α × ℕ) := L.tag y p.2

theorem bunch_hist (L : Side A X ι) (y : X) (v : α) (j : Finset ℕ) :
    hist (stub L y) (bunch v j) = hist (L.tag y) j := by
  rw [bunch,hist_image _ (Prod.mk_right_injective v).injOn]
  rfl

theorem in_block {v : α} {j : Finset ℕ} {k : ℕ} (hj : j ⊆ range k) :
    bunch v j ⊆ Side.block v k := by
  rw [Side.block_image]
  exact Finset.image_mono (f := Prod.mk v) hj

def wiresAt (v : α) (d : ℕ) (g : World α β X Y) :=
  pattern (Side.block v d) g.2

def cutLeft [Nonempty X] (v : α) (d : ℕ) (g : World α β X Y) : World α β X Y × Wires α β :=
  ((clearLeft v g.1,far (Side.block v d) g.2),near (Side.block v d) g.2)

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype A] [Fintype B] [Fintype ι] {L : Side A X ι} {R : Side B Y ι}
    {a : α → A} {b : β → B} {s : Finset α} {t : Finset β}
    {n : X → ℕ} {k : Y → ℕ} {m : ι → ℕ} {v : α} {y : X} {j : Finset ℕ}

theorem Fits.vertex (h : Fits L R a b (insert v s) t (n + unitCount y) k m)
    (hv : v ∉ s) (hy : L.classOf y = a v) (hj : j ⊆ range (L.width (a v)))
    (hm : hist (L.tag y) j ≤ m) :
    (planted L R a b (insert v s) t (n + unitCount y) k m).Slice
      (fun z => z.1.1 v = y ∧ wiresAt v (L.width (a v)) z = bunch v j)
      (cutLeft v (L.width (a v)))
      (((n y + 1:ℝ) / (hist a s (a v) + 1:ℝ)) *
        chance (L.pools (n + unitCount y)) m (L.row y) (hist (L.tag y) j))
      ((planted L R a b s t n k (m - hist (L.tag y) j)).joint (fun g =>
        Law.draw (partners (stub L y) (R.colour g.1.2) (bunch v j) (R.slots b t) g.2))) := by
  have H := h.feasible
  rw [slots_step'] at H
  have h₀ : hist (stub L y) (bunch v j) ≤ m := (bunch_hist L y v j).trans_le hm
  have h₁ : hist (stub L y) (Side.block v (L.width (a v))) = L.row y := by
    rw [Side.block_image]
    change hist (stub L y) (bunch v _) = _
    rw [bunch_hist,Side.row,hy]
  have hc := graph_cut (h.unmark hv hy) H (L.detached a hv) (in_block hj) h₀
  unfold stub at h₁
  have hb := bunch_hist L y v j
  unfold stub at hb
  rw [h₁,hb,← slots_step'] at hc
  exact hc

def snip (r : Edges α β) (e : α × β) := r.erase e

theorem Fits.edge [Nonempty α] [Nonempty β] {i : ι} (f : ι → κ)
    (h : Fits L R a b s t n k (m + unitCount i)) :
    ((planted L R a b s t n k (m + unitCount i)).joint
      (fun z => Law.draw (part (f ∘ L.colour z.1.1) z.2 (f i)))).Slice
      (fun z => L.colour z.1.1.1 z.2.1 = i) (fun z => ((z.1.1,snip z.1.2 z.2),z.2))
      (((m + unitCount i) i:ℝ)/(collect f (m + unitCount i) (f i)))
      ((planted L R a b s t n k m).joint (fun z =>
        Law.draw (choices (L.colour z.1.1) (R.colour z.1.2) (L.slots a s) (R.slots b t) i z.2))) :=
  graph_edge f h.feasible

end ThreeSat.Matching
