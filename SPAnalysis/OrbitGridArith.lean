module
public import SPAnalysis.OrbitExp
import all SPAnalysis.OrbitExp
public import SPAnalysis.OrbitTaylor
import all SPAnalysis.OrbitTaylor
@[expose] public section


namespace SPA.Global.Grid
open Real
noncomputable section

@[simp] theorem value_add (u v : ℤ) : value (u+v)=value u+value v := by simp [value,add_div]
@[simp] theorem value_sub (u v : ℤ) : value (u-v)=value u-value v := by simp [value,sub_div]
@[simp] theorem value_zero : value 0=0 := by simp [value]
@[simp] theorem value_one : value gridOne=1 := div_self grid_pos.ne'
@[simp] theorem value_neg (u : ℤ) : value (-u)= -value u := by simp [value,neg_div]
theorem value_mono {u v : ℤ} (h : u≤v) : value u≤value v := div_le_div_of_nonneg_right (by exact_mod_cast h) grid_pos.le
theorem value_nonneg {u : ℤ} (h : 0≤u) : 0≤value u := value_zero ▸ value_mono h
theorem value_min (u v : ℤ) : value (min u v)=min (value u) (value v) := by
  rcases le_total u v with h|h
  · simp only [min_eq_left h,min_eq_left (value_mono h)]
  · simp only [min_eq_right h,min_eq_right (value_mono h)]
theorem value_max (u v : ℤ) : value (max u v)=max (value u) (value v) := by
  rcases le_total u v with h|h
  · simp only [max_eq_right h,max_eq_right (value_mono h)]
  · simp only [max_eq_left h,max_eq_left (value_mono h)]

theorem abs_le_grid {g : Grid} {x : ℝ} (h : g.Contains x) : |x|≤value (grAbs g) := by
  rw [grAbs,value_max,value_neg,abs_le]
  change value g.lo≤x ∧ x≤value g.hi at h
  exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using h.1),h.2.trans (le_max_right _ _)⟩

theorem scale_contains {g : Grid} {x : ℝ} (h : g.Contains x) {q : ℤ} (hq : 0≤q) :
    (grTimesNonneg g q).Contains (x*value q) :=
  ⟨(down_le _ _).trans (mul_le_mul_of_nonneg_right h.1 (value_nonneg hq)),
    (mul_le_mul_of_nonneg_right h.2 (value_nonneg hq)).trans (le_up _ _)⟩

theorem up_nonneg {x y : ℤ} (hx : 0≤x) (hy : 0≤y) : 0≤upProduct x y := by
  have z := (mul_nonneg (value_nonneg hx) (value_nonneg hy)).trans (le_up x y)
  exact_mod_cast (by simpa only [zero_mul] using (le_div_iff₀ grid_pos).mp z : (0:ℝ)≤(upProduct x y:ℝ))

theorem damp_clipped {g : Grid} {x : ℝ} (h : g.Contains x) :
    (gridDamp g).Contains (Real.exp (min x 0)) :=
  ⟨(gridExp_contains g.lo).1.trans (Real.exp_le_exp.mpr (min_le_min_right _ h.1)),
    (Real.exp_le_exp.mpr (min_le_min_right _ h.2)).trans (gridExp_contains g.hi).2⟩

theorem exp_lo_nonneg (u : ℤ) : 0≤(gridExpPoint u).lo := by
  rw [exp_repr]; dsimp only; split
  · rfl
  · exact le_max_left _ _

theorem mid_nonneg {g : Grid} {x : ℝ} (h : g.Contains x) (low : 0≤g.lo) : 0≤grMid g := by
  have H : (g.lo:ℝ)≤(g.hi:ℝ) := (div_le_div_iff_of_pos_right grid_pos).mp (h.1.trans h.2)
  have hi : 0≤g.hi := low.trans (by exact_mod_cast H)
  rw [grMid,floorShift,Int.shiftRight_eq_div_pow]
  exact Int.ediv_nonneg (add_nonneg low hi) (by decide)

theorem radius_nonneg {g : Grid} {x : ℝ} (h : g.Contains x) : 0≤grRadius g := by
  have z := (abs_nonneg _).trans (midpoint_error h)
  exact_mod_cast (by simpa only [zero_mul] using (le_div_iff₀ grid_pos).mp z : (0:ℝ)≤(grRadius g:ℝ))

theorem half_up (x : ℤ) : value x/2≤value (ceilShift x 1) := by
  have h := div_le_div_of_nonneg_right (ceil_bound x 1) grid_pos.le
  unfold value
  convert h using 1 <;> ring

end
end SPA.Global.Grid
