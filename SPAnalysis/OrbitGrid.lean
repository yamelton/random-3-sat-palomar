module
public import GlobalAudit.Packed
import all GlobalAudit.Packed
public import SPAnalysis.Intervals
import all SPAnalysis.Intervals
@[expose] public section


noncomputable section
namespace SPA.Global
namespace Grid
set_option maxRecDepth 8000

def Contains (g : Grid) (x : ℝ) : Prop :=
  (g.lo:ℝ)/(gridOne:ℝ)≤x ∧ x≤(g.hi:ℝ)/(gridOne:ℝ)

theorem floor_bound (x : ℤ) (n : ℕ) : ((floorShift x n:ℤ):ℝ)≤(x:ℝ)/(2:ℝ)^n := by
  simpa only [floorShift,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,Int.cast_pow,Int.cast_ofNat] using
    I.ediv_real_le x ((2:ℤ)^n) (by positivity)

theorem ceil_bound (x : ℤ) (n : ℕ) : (x:ℝ)/(2:ℝ)^n≤((ceilShift x n:ℤ):ℝ) := by
  simpa only [ceilShift,Int.cast_neg,neg_div,neg_neg] using! neg_le_neg (floor_bound (-x) n)

theorem grid_pos : 0<(gridOne:ℝ) := by exact_mod_cast (show (0:ℤ)<gridOne by decide)
private theorem relation : (2:ℝ)^(bits-gridBits)*(gridOne:ℝ)=(unit:ℝ) := by
  exact_mod_cast (show (2:ℤ)^(bits-gridBits)*gridOne=unit by decide)

theorem coarse_contains {v : I} {x : ℝ} (h : v.Contains x) : (toGrid v).Contains x := by
  change _≤x ∧ x≤_
  simp only [toGrid,I.valid_of_contains h,if_true]
  have low := div_le_div_of_nonneg_right (floor_bound v.lo (bits-gridBits)) grid_pos.le
  have high := div_le_div_of_nonneg_right (ceil_bound v.hi (bits-gridBits)) grid_pos.le
  rw [div_div,relation] at low high
  exact ⟨low.trans h.1,h.2.trans high⟩

theorem fine_contains {g : Grid} {x : ℝ} (h : g.Contains x) : (toFine g).Contains x := by
  have eqn (u : ℤ) : (((u <<< (bits-gridBits)):ℤ):ℝ)/(unit:ℝ)=(u:ℝ)/(gridOne:ℝ) := by
    rw [Int.shiftLeft_eq,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,←relation]
    field_simp
  simpa only [I.Contains,I.lower,I.upper,toFine,eqn] using! h

/-- Integer midpoint and radius bound every real value in either endpoint ordering
allowed by a nonempty grid interval. -/
theorem midpoint_error {g : Grid} {x : ℝ} (h : g.Contains x) :
    |x-(grMid g:ℝ)/gridOne|≤(grRadius g:ℝ)/gridOne := by
  have mid : 2*grMid g≤g.lo+g.hi := by
    simp only [grMid,floorShift,Int.shiftRight_eq_div_pow,pow_one]
    omega
  have mid' : 2*(grMid g:ℝ)≤(g.lo:ℝ)+(g.hi:ℝ) := by exact_mod_cast mid
  obtain ⟨lo,hi⟩ := h
  rw [div_le_iff₀ grid_pos] at lo
  rw [le_div_iff₀ grid_pos] at hi
  rw [abs_le,grRadius,Int.cast_sub,←neg_div]
  constructor
  · rw [div_le_iff₀ grid_pos,sub_mul,div_mul_cancel₀ _ grid_pos.ne']; linarith only [mid',lo]
  · rw [le_div_iff₀ grid_pos,sub_mul,div_mul_cancel₀ _ grid_pos.ne']; linarith only [hi]

end Grid
end SPA.Global
