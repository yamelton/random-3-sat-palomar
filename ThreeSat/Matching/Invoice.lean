module
public import ThreeSat.Matching.Pinned
import all ThreeSat.Matching.Pinned
@[expose] public section


/-! Exact log-count differences for one insertion. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι : Type*} [Fintype ι] {a : α → ι} {b : β → ι}
    {s u j : Finset α} {t : Finset β} {m : ι → ℕ} {i : ι}
    {r : Edges α β} {e : α × β}

theorem Fills.edge_price [Nonempty α] [Nonempty β]
    (h : Fills a b s t (m + unitCount i) r) (he : e ∈ part a r i) :
    0 < (Law.draw (choices a b s t i (r.erase e))).atom e ∧
    code a b s t (m+unitCount i) + log ((m+unitCount i) i) - code a b s t m =
      -log ((Law.draw (choices a b s t i (r.erase e))).atom e) := by
  obtain ⟨hg,hc⟩ := h.remove he
  refine ⟨(Law.draw_pos ⟨_,hc⟩ _).mpr hc,?_⟩
  have H := batch_unit a b s t m i
  rw [← hg.options] at H
  have H' := congrArg (fun x : ℕ => log x) H
  have ha := card_pos.mpr (show (batch a b s t (m + unitCount i)).Nonempty from
    ⟨_,mem_batch.mpr h⟩)
  have hb := card_pos.mpr (show (batch a b s t m).Nonempty from ⟨_,mem_batch.mpr hg⟩)
  have hd := card_pos.mpr (show (choices a b s t i (r.erase e)).Nonempty from ⟨_,hc⟩)
  simp only [Nat.cast_mul] at H'
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at H'
  rw [Law.draw_weight hc,one_div,log_inv,neg_neg,code,code,Pi.add_apply,unitCount,if_pos rfl]
  linarith only [H']

theorem Fills.vertex_price (h : Fills a b (s ∪ u) t m r) (hd : Disjoint s u)
    (hj : pattern u r = j) :
    0 < (Law.draw (partners a b j t (far u r))).atom (near u r) ∧
    code a b (s ∪ u) t m - code a b s t (m - hist a j) =
      -log ((Law.draw (partners a b j t (far u r))).atom (near u r)) -
      log (chance (hist a (s∪u)) m (hist a u) (hist a j)) := by
  have hp : r ∈ withPattern a b s u t m j := mem_filter.mpr ⟨mem_batch.mpr h,hj⟩
  have he := pattern_public hd (show (withPattern a b s u t m j).Nonempty from ⟨r,hp⟩)
  have ht := h.split
  rw [hj] at ht
  have hc := partners_card ht.1 j
  have hx : near u r ∈ partners a b j t (far u r) := mem_batch.mpr ht.2
  refine ⟨(Law.draw_pos ⟨_,hx⟩ _).mpr hx,?_⟩
  rw [Law.draw_weight hx,one_div,log_inv,neg_neg,hc]
  exact he

end ThreeSat.Matching
