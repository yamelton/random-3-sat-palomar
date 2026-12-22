module
public import ThreeSat.Encode.Plans
import all ThreeSat.Encode.Plans
public import ThreeSat.Matching.Sampling
import all ThreeSat.Matching.Sampling
@[expose] public section


/-! Give each unwired clause position a fresh uniform literal. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

namespace Page
variable {A B K : Type} {n m : ℕ} {D : Plan A B K}
    {x y : Page A B n m} {f : Text n m}


variable (x D) [NeZero n]

def choices (q : Place m) : Finset (Lit n) :=
  if q ∈ left x.order then {x.literal D (mate x.order q)} else univ

def completion : Law (Text n m) := Law.draw (Fintype.piFinset (x.choices D))

theorem choices_pos (q : Place m) : (x.choices D q).Nonempty := by
  unfold choices
  split
  · exact singleton_nonempty _
  · exact univ_nonempty

theorem space_pos : (Fintype.piFinset (x.choices D)).Nonempty :=
  ⟨fun q => (x.choices_pos D q).choose,Fintype.mem_piFinset.mpr fun q =>
    (x.choices_pos D q).choose_spec⟩

theorem completion_H :
    (x.completion D).H = (↑(Fintype.card (Place m)):ℝ) * log (n * 2 : ℝ) -
      (left x.order).card * log (n * 2 : ℝ) := by
  rw [completion,Law.draw_H (x.space_pos D),Fintype.card_piFinset,Nat.cast_prod,
    log_prod _ _ (fun q _ => Nat.cast_ne_zero.mpr (x.choices_pos D q).card_pos.ne')]
  have he (q : Place m) : log (x.choices D q).card =
      log (n * 2:ℝ) - (if q ∈ left x.order then 1 else 0)*log (n * 2:ℝ) := by
    by_cases h : q ∈ left x.order <;> simp [choices,h,Lit]
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_boole,
    filter_mem_eq_inter,univ_inter]

variable {x D}
theorem Fits.complete (hx : x.Fits D) (hf : 0 < (x.completion D).atom f) :
    x.Extends D f := by
  intro q p hp
  have he := Fintype.mem_piFinset.mp ((Law.draw_pos (x.space_pos D) _).mp hf) q
  rw [choices,if_pos (in_left hp),mate_eq hx.toValid hp] at he
  exact mem_singleton.mp he

end Page
end ThreeSat.Encode
