module
public import ThreeSat.Matching.Ways
import all ThreeSat.Matching.Ways
@[expose] public section


/-! Multivariate hypergeometric probability for an exact matched subset. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι : Type*} [Fintype ι]

def chance (t m k j : ι → ℕ) : ℝ := ((ways m j:ℝ) * ways (t - m) (k - j)) / ways t k

variable {a : α → ι} {b : β → ι} {s u j : Finset α} {t : Finset β} {m : ι → ℕ}

theorem pattern_count (hd : Disjoint s u) (hj : j ⊆ u) (hm : hist a j ≤ m) :
    (withPattern a b s u t m j).card * ways (hist a (s∪u)) (hist a u) =
    (batch a b (s∪u) t m).card * (ways m (hist a j) *
      ways (hist a (s∪u) - m) (hist a u - hist a j)) := by
  apply Nat.eq_of_mul_eq_mul_right (fact_pos (m - hist a j))
  rw [vertex_count hd hj hm]
  let K := batch a b s t (m - hist a j)
  let L := batch a b (s ∪ u) t m
  let l := hist a j
  let k := hist a u
  let A := hist a (s ∪ u)
  let B := hist b t
  change K.card * ways (B - (m-l)) l * ways A k * fact (m-l) =
    L.card * (ways m l * ways (A-m) (k-l)) * fact (m-l)
  have he : ways (B - (m-l)) l * ways B (m-l) = ways B m := by
    rw [ways_extend,tsub_add_cancel_of_le hm]
  have hw : ways (hist a s) (m-l) * ways A k = ways (A-m) (k-l) * ways A m := by
    unfold A
    rw [hist_union _ hd]
    exact ways_cut _ (hist_mono _ hj) hm
  calc
    _ = K.card * fact (m-l) * ways A k * ways (B-(m-l)) l := by ring
    _ = (ways (hist a s) (m-l) * ways A k) * (ways (B-(m-l)) l * ways B (m-l)) := by
      rw [show K.card * fact (m-l) = ways (hist a s) (m-l) * ways B (m-l)
        from batch_count _ _ _ _ _]
      ring
    _ = ways (A-m) (k-l) * (L.card * fact m) := by
      rw [he,hw,show L.card * fact m = ways A m * ways B m from batch_count _ _ _ _ _]
      ring
    _ = _ := by
      have hh : fact (m-l) * ways m l = fact m := ways_fact hm
      rw [← hh]
      ring

theorem pattern_probability (hs : (batch a b (s ∪ u) t m).Nonempty)
    (hd : Disjoint s u) (hj : j ⊆ u) (hm : hist a j ≤ m) :
    ((Law.draw (batch a b (s ∪ u) t m)).map (pattern u)).atom j =
      chance (hist a (s ∪ u)) m (hist a u) (hist a j) := by
  have hc : 0 < (batch a b (s∪u) t m).card := hs.card_pos
  have hw : 0 < ways (hist a (s∪u)) (hist a u) := ways_pos (hist_mono _ subset_union_right)
  rw [Law.map_atom,Law.draw_mass hs,chance,div_eq_div_iff (by positivity) (by positivity)]
  have he := pattern_count (b := b) (t := t) hd hj hm
  change ((withPattern a b s u t m j).card:ℝ) * _ = _
  rw [mul_comm _ ((batch a b (s∪u) t m).card:ℝ)]
  exact_mod_cast he

theorem pattern_public (hd : Disjoint s u) (hu : (withPattern a b s u t m j).Nonempty) :
    log (batch a b (s ∪ u) t m).card - log (batch a b s t (m - hist a j)).card =
      log (ways (hist b t - (m - hist a j)) (hist a j)) -
      log (chance (hist a (s ∪ u)) m (hist a u) (hist a j)) := by
  obtain ⟨hj,hm⟩ := subset_of_pattern hu
  have hs : (batch a b (s ∪ u) t m).Nonempty := hu.mono (filter_subset _ _)
  rw [← pattern_probability hs hd hj hm,Law.map_atom,Law.draw_mass hs]
  change _ = _ - log (((withPattern a b s u t m j).card:ℝ) / _)
  have hp := hu.card_pos
  rw [vertex_count hd hj hm] at hp ⊢
  have hc := Nat.pos_of_mul_pos_right hp
  have hw := Nat.pos_of_mul_pos_left hp
  have hr := hs.card_pos
  rw [Nat.cast_mul,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

end ThreeSat.Matching
