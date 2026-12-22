module
public import ThreeSat.Matching.Pinned
import all ThreeSat.Matching.Pinned
public import ThreeSat.Law.Pinned
import all ThreeSat.Law.Pinned
@[expose] public section


/-! Interchange of the two ends of the bipartite graph. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι : Type*}

def exchange (r : Edges α β) := r.image Prod.swap

@[simp] theorem mem_exchange {r : Edges α β} {e : β × α} :
    e ∈ exchange r ↔ e.swap ∈ r := by
  rw [exchange,mem_image]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx, fun h => ⟨_,h,rfl⟩⟩

@[simp] theorem reexchange (r : Edges α β) : exchange (exchange r) = r := by
  ext; rw [mem_exchange,mem_exchange]; rfl

theorem exchange_left (r : Edges α β) : left (exchange r) = right r := by
  rw [left,right,exchange,image_image]
  rfl

theorem exchange_right (r : Edges α β) : right (exchange r) = left r := by
  rw [right,left,exchange,image_image]
  rfl

theorem exchangeFree (t : Finset β) (r : Edges α β) : freeL t (exchange r) = freeR t r := by
  rw [freeL,freeR,exchange_left]

theorem Fills.exchange {a : α → ι} {b : β → ι} {s : Finset α} {t : Finset β}
    {m : ι → ℕ} {r : Edges α β} (h : Fills a b s t m r) :
    Fills b a t s m (Matching.exchange r) := by
  have H : Valid t s (Matching.exchange r) := by
    refine ⟨?_,?_,?_⟩
    · intro e he
      exact mem_product.mpr (mem_product.mp (h.inside (mem_exchange.mp he))).symm
    · intro x hx y hy he
      exact Prod.swap_injective (h.second (mem_exchange.mp hx) (mem_exchange.mp hy) he)
    · intro x hx y hy he
      exact Prod.swap_injective (h.first (mem_exchange.mp hx) (mem_exchange.mp hy) he)
  refine ⟨H,fun e he => (h.agree _ (mem_exchange.mp he)).symm,?_⟩
  rw [← hist_image b H.first]
  change hist b (left (Matching.exchange r)) = _
  rw [exchange_left,h.hist_right]

theorem exchange_code [Fintype ι] (a : α → ι) (b : β → ι) (s : Finset α) (t : Finset β)
    (m : ι → ℕ) : code b a t s m = code a b s t m := by
  have he : (batch b a t s m).card = (batch a b s t m).card :=
    card_nbij' exchange exchange (fun _ hx => mem_batch.mpr (mem_batch.mp hx).exchange)
      (fun _ hx => mem_batch.mpr (mem_batch.mp hx).exchange) (fun _ _ => reexchange _)
      (fun _ _ => reexchange _)
  rw [code,code,he]

theorem exchange_draw {a : α → ι} {b : β → ι} {s : Finset α} {t : Finset β} {m : ι → ℕ}
    (h : (batch a b s t m).Nonempty) :
    (Law.draw (batch a b s t m)).map exchange = Law.draw (batch b a t s m) :=
  Law.draw_bij h exchange exchange (fun _ hx => mem_batch.mpr (mem_batch.mp hx).exchange)
    (fun _ hx => mem_batch.mpr (mem_batch.mp hx).exchange) (fun _ _ => reexchange _)
    (fun _ _ => reexchange _)

theorem exchange_graph {Ω Γ : Type*} [Fintype ι] {P : Law Ω} {Q : Law Γ}
    {a : Ω → α → ι} {b : Γ → β → ι} {s : Finset α} {t : Finset β} {m : ι → ℕ}
    (h : Feasible (P.prod Q) (a ∘ Prod.fst) (b ∘ Prod.snd) s t m) :
    (graph (P.prod Q) (a ∘ Prod.fst) (b ∘ Prod.snd) s t m).map
      (fun z => (z.1.swap,exchange z.2)) =
    graph (Q.prod P) (b ∘ Prod.fst) (a ∘ Prod.snd) t s m := by
  apply Law.ext
  intro f
  simp only [graph,Law.E_map,Law.E_joint,Law.E_prod,Function.comp_apply]
  rw [Q.E_comm]
  apply P.E_congr_pos
  intro x hx
  apply Q.E_congr_pos
  intro y hy
  have hb : (batch (a x) (b y) s t m).Nonempty :=
    exists_batch.mpr (h (x,y) ((P.prod_pos Q _).mpr ⟨hx,hy⟩))
  rw [← exchange_draw hb]
  rfl

end ThreeSat.Matching
