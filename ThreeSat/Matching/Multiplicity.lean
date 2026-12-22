module
public import ThreeSat.Matching.Labels
import all ThreeSat.Matching.Labels
@[expose] public section


open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {a : α → κ} {f : ι → κ} {s : Finset α} {m : ι → ℕ} {x : α → ι}

omit [Nonempty ι] in
theorem allocation_card (h : hist a s = collect f m) :
    (allocations a f s m).card = fact (hist a s) := by
  rw [allocations,full_card,← collect_hist,hist_bank,← h]
  simp only [Nat.descFactorial_self,fact]

theorem paint_card (h : Placed a f s m x) :
    ((allocations a f s m).filter (fun p => paint s p = x)).card = fact m := by
  have hc := full_card x Prod.fst s (bank m)
  rw [hist_bank,h.count] at hc
  rw [paint_fibre h,hc]
  simp only [Nat.descFactorial_self,fact]

theorem labels_count (h : hist a s = collect f m) :
    (labels a f s m).card * fact m = fact (hist a s) := by
  have H : Set.MapsTo (paint (ι := ι) s) (↑(allocations a f s m) : Set (Edges α (ι × ℕ)))
      (↑(labels a f s m) : Set (α → ι)) := by
    intro p hp
    change p ∈ allocations a f s m at hp
    exact mem_labels.mpr (paint_placed h hp)
  rw [← allocation_card h,card_eq_sum_card_fiberwise H]
  have he (x : α → ι) (hx : x ∈ labels a f s m) := paint_card (mem_labels.mp hx)
  rw [sum_congr rfl he,sum_const,smul_eq_mul]

theorem labels_exist : (labels a f s m).Nonempty ↔ hist a s = collect f m := by
  refine ⟨fun ⟨_,hx⟩ => (mem_labels.mp hx).coarse,fun h => ?_⟩
  have hp := fact_pos (hist a s)
  rw [← labels_count h] at hp
  exact card_pos.mp (Nat.pos_of_mul_pos_right hp)

theorem labels_entropy (h : hist a s = collect f m) :
    (Law.draw (labels a f s m)).H = log (fact (hist a s)) - log (fact m) := by
  have hn := labels_exist.mpr h
  have ht := hn.card_pos
  have hp := fact_pos m
  rw [Law.draw_H hn,← labels_count h,Nat.cast_mul,log_mul (by positivity) (by positivity),
    add_sub_cancel_right]

end ThreeSat.Matching
