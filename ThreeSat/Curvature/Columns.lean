module
public import ThreeSat.Curvature.Bounds
import all ThreeSat.Curvature.Bounds
public import ThreeSat.Bands.Allowance
import all ThreeSat.Bands.Allowance
@[expose] public section


/-! No matrix entry outside the chosen support needs a positive
correction. This statement ranges over all nonnegative indices. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Blind ThreeSat.Split ThreeSat.Binomial


def design : Design where
  S := support.toFinset
  u m := up (U m.1 m.2)
  τ := 282/1000
  pos := by norm_num
  lt := by norm_num

theorem mem (i l : ℕ) :
    (i,l) ∈ design.S ↔ i ≤ 70 ∧ l ≤ 24 ∧ 0 < U i l := by
  change _ ∈ support.toFinset ↔ _
  simp [support]
  omega

theorem size : Bands.Size design := by
  refine ⟨show (282:ℝ)/1000 ≤ 1/2 by norm_num,?_,?_⟩
  · change support.toFinset.card ≤ 600
    rw [List.toFinset_card_of_nodup nodup,length_ok]
    decide
  rintro ⟨i,l⟩ h
  obtain ⟨hi,hl,_⟩ := (mem i l).mp h
  exact ⟨by dsimp; omega,by dsimp; omega⟩

theorem scale_min (i l : ℕ) :
    282/1000 + Info.weight (min i 70) * up (U (min i 70) (min l 24))^2 ≤
      design.levelD (i,l) := by
  rw [Design.levelD,Design.scale]
  change _ ≤ 282/1000 + Info.weight i * (if (i,l) ∈ design.S then up (U i l) else 0)^2
  by_cases hh : i ≤ 70 ∧ l ≤ 24
  · rw [min_eq_left hh.1,min_eq_left hh.2]
    by_cases hz : 0 < U i l
    · rw [if_pos ((mem i l).mpr ⟨hh.1,hh.2,hz⟩)]
    simp [mem,up,Nat.eq_zero_of_not_pos hz]
  have hw : U (min i 70) (min l 24) = 0 :=
    edge_ok ⟨min i 70,by omega⟩ ⟨min l 24,by omega⟩ (by simp only; omega)
  simp only [hw,up,Nat.cast_zero,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Info.weight_pos _).le (sq_nonneg _))

theorem covers {E : Experiment} {r : ℝ≥0} (hr : 2*(r:ℝ) ≤ 12800353/10^6)
    (h : E.Calibrated) (hp : Prior E) (hs : shortfall E.warning ≤ 4/10000) :
    design.Covers E (diag E) r := by
  rintro ⟨i,l⟩
  have hi := min_le_right i 70
  have hl := min_le_right l 24
  have hu := Nat.add_le_add_right (min_le_left i 70) 2
  refine (fee hi hl).mono (by positivity) hr (scale_min i l)
    ((diag E).c_range _ _).1 (E.c_range _ _).1 ?_ ?_
  · apply (c_mono (diag E) hu (min_le_left l 24)).trans
    rw [diag_c]
    exact hp _ (by omega)
  exact (c_mono E hu (min_le_left l 24)).trans (major h hp hs hi hl)

end ThreeSat.Curvature

