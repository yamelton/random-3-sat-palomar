module
public import ThreeSat.Curvature.Check
import all ThreeSat.Curvature.Check
@[expose] public section


/-! Interpretation of the integer tests as inequalities over the reals. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Blind ThreeSat.Split ThreeSat.Binomial


def up (k : ℕ) := (k:ℝ)/10^9
def Prior (E : Experiment) := ∀ j ≤ 96, E.b j ≤ up (B j)

theorem ratio (i : ℕ) (hi : i ≤ 70) : Ratio i (up (R i)) := by
  refine ⟨by unfold up; positivity,?_⟩
  have he := Nat.cast_le (α:=ℝ) |>.mpr (ratio_ok ⟨i,by omega⟩)
  dsimp only at he
  push_cast at he
  rw [mul_comm (i:ℝ) 3] at he
  unfold peak factor up
  push_cast
  field_simp
  linarith only [he]

theorem tail (l : ℕ) (hl : l ≤ 24) : Tail l (up (L l)) := by
  refine ⟨by unfold up; positivity,?_⟩
  have he := Nat.cast_le (α:=ℝ) |>.mpr (tail_ok ⟨l,by omega⟩)
  dsimp only at he
  push_cast at he
  unfold peak up
  push_cast
  field_simp
  linarith only [he]

theorem major {E : Experiment} (h : E.Calibrated) (hp : Prior E)
    (hs : shortfall E.warning ≤ 4/10000) {i l : ℕ} (hi : i ≤ 70) (hl : l ≤ 24) :
    E.c (i+2) l ≤ up (V i l) := by
  rcases sq_ok ⟨i,by omega⟩ ⟨l,by omega⟩ with hv|⟨j,hj⟩
  · have he := E.c_upper (i+1) l
    rw [h] at he
    exact (he.trans (hp (l+1) (by omega))).trans (by unfold up; gcongr)
  have hji : j.val < i+1 := j.isLt
  have he := moment_sq h (ratio j.val (by omega)) (tail l hl) hs
  have hx : 0 ≤ E.b (j.val+2+l) := (E.b_mean _).nonneg fun p => pow_nonneg (xr p).1 _
  apply (c_mono E (Nat.add_le_add_right (show j.val ≤ i by omega) 2) (le_refl l)).trans
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by unfold up; positivity)
  refine he.trans ((add_le_add_right (pow_le_pow_left₀ hx
    (hp (j.val+2+l) (by omega)) 2) _).trans ?_)
  have hw := Nat.cast_le (α:=ℝ) |>.mpr hj
  dsimp only at hw
  push_cast at hw
  unfold up
  linarith only [hw]

theorem fee {i l : ℕ} (hi : i ≤ 70) (hl : l ≤ 24) :
    cover (12800353/10^6) (282/1000 + Info.weight i * up (U i l)^2)
      (up (B (i+2+l))) (up (V i l)) := by
  have he := Nat.cast_le (α:=ℝ) |>.mpr (cost_ok ⟨i,by omega⟩ ⟨l,by omega⟩)
  dsimp only at he
  push_cast at he
  unfold cover up Info.weight
  field_simp
  linarith only [he]

end ThreeSat.Curvature
