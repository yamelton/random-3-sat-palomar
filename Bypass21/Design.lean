module
public import Bypass21.Data
import all Bypass21.Data
public import Bypass21.Moment
import all Bypass21.Moment
@[expose] public section


/-!
The endpoint 0.19810000. The integer tests majorize the diagonal terms
at this endpoint, using extra interpolated witnesses. Outside
the support, the level is the constant 282 / 1000.
-/

open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace Bypass21
open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Polarized ThreeSat.Coordinate ThreeSat.Analytic
open ThreeSat.Blind ThreeSat.Split ThreeSat.Binomial
open ThreeSat.Curvature (B R L cover up shortfall Prior ratio tail c_mono moment_bound)
open Table

set_option maxHeartbeats 1500000
private theorem square_major {E : Experiment} (h : E.Calibrated) (hg : Grid.Passed)
    (hs : shortfall E.warning ≤ 98512/10^8) {j l : ℕ} (hj : j ≤ 70) (hl : l ≤ 24) :
    E.c (j+2) l ^ 2 ≤ E.b (j+2+l)^2 + (Table.factor j l:ℝ)/10^18*(98512/10^8) := by
  by_cases hh : Grid.improved j l = 0
  · have hr := ratio j hj
    have ht := tail l hl
    have he := (moment_bound (E:=E.warning) (h.power 1) hr ht).trans
      (mul_le_mul_of_nonneg_left hs (mul_nonneg hr.1 ht.1))
    rw [Experiment.warning_c,Experiment.warning,Experiment.power_b] at he
    rw [Table.factor,if_pos hh]
    push_cast
    unfold up at he
    linarith only [he]
  have he := Grid.square h hs (Grid.improved_ok hg hj hl hh)
  rw [Table.factor,if_neg hh]
  push_cast
  norm_num [Grid.scale] at he
  linarith only [he]

private theorem major' {E : Experiment} (h : E.Calibrated) (hp : Prior E) (hg : Grid.Passed)
    (hs : shortfall E.warning ≤ 98512/10^8) {j l v : ℕ} (hj : j ≤ 70) (hl : l ≤ 24)
    (hd : budget j l ≤ v^2*10^8) : E.c (j+2) l ≤ up v := by
  have hx : 0 ≤ E.b (j+2+l) := (E.b_mean _).nonneg fun p => pow_nonneg (xr p).1 _
  have hx' := pow_le_pow_left₀ hx (hp (j+2+l) (by omega)) 2
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by unfold up; positivity)
  have hw := Nat.cast_le (α:=ℝ) |>.mpr hd
  rw [budget] at hw
  push_cast at hw
  unfold up at *
  linarith only [square_major h hg hs hj hl,hx',hw]

theorem major {E : Experiment} (h : E.Calibrated) (hp : Prior E) (hg : Grid.Passed)
    (hs : shortfall E.warning ≤ 98512/10^8) {i l : ℕ} (hi : i ≤ 70) (hl : l ≤ 24) :
    E.c (i+2) l ≤ up (V i l) := by
  rcases witnessed ⟨i,by omega⟩ ⟨l,by omega⟩ with hv|⟨hj,hd⟩
  · have he := E.c_upper (i+1) l
    rw [h] at he
    exact (he.trans (hp (l+1) (by omega))).trans (by unfold up; gcongr)
  exact (c_mono E (Nat.add_le_add_right hj 2) (le_refl l)).trans
    (major' h hp hg hs (hj.trans hi) hl hd)

theorem fee {i l : ℕ} (hi : i ≤ 70) (hl : l ≤ 24) :
    cover (12800353/10^6) (282/1000 + Info.weight i * up (U i l)^2)
      (up (B (i+2+l))) (up (V i l)) := by
  have he := Nat.cast_le (α:=ℝ) |>.mpr (cost_ok ⟨i,by omega⟩ ⟨l,by omega⟩)
  dsimp only at he
  push_cast at he
  unfold cover up Info.weight
  field_simp
  linarith only [he]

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
    (h : E.Calibrated) (hp : Prior E) (hg : Grid.Passed) (hs : shortfall E.warning ≤ 98512/10^8) :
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
  exact (c_mono E hu (min_le_left l 24)).trans (major h hp hg hs hi hl)

#print axioms covers
end Bypass21
