module
public import ThreeSat.Matching.Pop
import all ThreeSat.Matching.Pop
@[expose] public section


open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α ι κ : Type*} [Nonempty ι] [Fintype ι] [Fintype κ]
    {a : α → κ} {f : ι → κ} {s : Finset α}
    {v : α} {i : ι} {m : ι → ℕ}

omit [Nonempty ι] [Fintype κ] in
theorem pushed_balance (hs : hist a s = collect f m) (hv : v ∉ s) (hi : f i = a v) :
    hist a (insert v s) = collect f (m + unitCount i) := by
  rw [hist_succ _ hv,hs,collect_add,collect_unit,hi]

theorem fixed_exists (hs : hist a s = collect f m) (hv : v ∉ s) (hi : f i = a v) :
    (fixedLabel a f s m v i).Nonempty := by
  rw [← card_pos,(fix_inv hv hi).1]
  exact (labels_exist.mpr hs).card_pos

theorem label_deletion (hs : hist a s = collect f m) (hv : v ∉ s) (hi : f i = a v) :
    ((Law.draw (labels a f (insert v s) (m + unitCount i))).fiber (fun x => x v) i).map
      (setAt v (Classical.arbitrary ι)) = Law.draw (labels a f s m) := by
  have hn := labels_exist.mpr (pushed_balance hs hv hi)
  have he := fixed_exists hs hv hi
  rw [Law.fiber,Law.draw_condition hn (A := fun x => x v = i) he]
  exact (fix_inv hv hi).2 he

theorem label_probability (hs : hist a s = collect f m) (hv : v ∉ s) (hi : f i = a v) :
    ((Law.draw (labels a f (insert v s) (m + unitCount i))).map (fun x => x v)).atom i =
      (m i + 1:ℝ) / (hist a s (a v) + 1:ℝ) := by
  have H := pushed_balance hs hv hi
  have hn := labels_exist.mpr H
  have hp := hn.card_pos
  have he := labels_count H
  rw [hist_succ _ hv,fact_succ,fact_succ,← labels_count hs] at he
  rw [Law.map_atom,Law.draw_mass hn,div_eq_div_iff (by positivity) (by positivity)]
  change ((fixedLabel a f s m v i).card:ℝ) * _ = _
  rw [(fix_inv hv hi).1]
  norm_cast
  apply Nat.eq_of_mul_eq_mul_right (fact_pos m)
  rw [mul_right_comm _ _ (fact m),← he]
  ring

end ThreeSat.Matching
