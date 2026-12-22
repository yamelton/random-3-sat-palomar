module
public import SPAnalysis.Intervals
import all SPAnalysis.Intervals
@[expose] public section


noncomputable section
namespace SPA.I

private def corners (a b : I) : ℤ × ℤ :=
  if a.lo ≥ 0 then
    if b.lo ≥ 0 then (a.lo*b.lo,a.hi*b.hi)
    else if b.hi ≤ 0 then (a.hi*b.lo,a.lo*b.hi)
    else (a.hi*b.lo,a.hi*b.hi)
  else if a.hi ≤ 0 then
    if b.lo ≥ 0 then (a.lo*b.hi,a.hi*b.lo)
    else if b.hi ≤ 0 then (a.hi*b.hi,a.lo*b.lo)
    else (a.lo*b.hi,a.lo*b.lo)
  else if b.lo ≥ 0 then (a.lo*b.hi,a.hi*b.hi)
  else if b.hi ≤ 0 then (a.hi*b.lo,a.lo*b.lo)
  else (min (a.lo*b.hi) (a.hi*b.lo),max (a.lo*b.lo) (a.hi*b.hi))

private theorem between_by_corners {l u x₀ x₁ y₀ y₁ x y : ℝ} (hx : x₀ ≤ x ∧ x ≤ x₁)
    (hy : y₀ ≤ y ∧ y ≤ y₁) (h₀₀ : l ≤ x₀*y₀ ∧ x₀*y₀ ≤ u)
    (h₀₁ : l ≤ x₀*y₁ ∧ x₀*y₁ ≤ u) (h₁₀ : l ≤ x₁*y₀ ∧ x₁*y₀ ≤ u)
    (h₁₁ : l ≤ x₁*y₁ ∧ x₁*y₁ ≤ u) : l ≤ x*y ∧ x*y ≤ u := by
  have along {m v v₀ v₁ : ℝ} (hc : v₀ ≤ v ∧ v ≤ v₁) (hl : l ≤ m*v₀ ∧ m*v₀ ≤ u)
      (hu : l ≤ m*v₁ ∧ m*v₁ ≤ u) : l ≤ m*v ∧ m*v ≤ u := by
    by_cases hm : 0 ≤ m
    · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hc.1 hm),(mul_le_mul_of_nonneg_left hc.2 hm).trans hu.2⟩
    · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_left hc.2 (le_of_not_ge hm)),
             (mul_le_mul_of_nonpos_left hc.1 (le_of_not_ge hm)).trans hl.2⟩
  have left := along hy h₀₀ h₀₁
  have right := along hy h₁₀ h₁₁
  simpa only [mul_comm y] using along (m := y) hx (by simpa only [mul_comm y] using left) (by simpa only [mul_comm y] using right)

private theorem corners_valid (a b : I) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    let ends := corners a b
    (ends.1 ≤ a.lo*b.lo ∧ a.lo*b.lo ≤ ends.2) ∧ (ends.1 ≤ a.lo*b.hi ∧ a.lo*b.hi ≤ ends.2) ∧
    (ends.1 ≤ a.hi*b.lo ∧ a.hi*b.lo ≤ ends.2) ∧ (ends.1 ≤ a.hi*b.hi ∧ a.hi*b.hi ≤ ends.2) := by
  have row (v : ℤ) : (0 ≤ v → v*b.lo ≤ v*b.hi) ∧ (v ≤ 0 → v*b.hi ≤ v*b.lo) :=
    ⟨mul_le_mul_of_nonneg_left hb,mul_le_mul_of_nonpos_left hb⟩
  have col (v : ℤ) : (0 ≤ v → a.lo*v ≤ a.hi*v) ∧ (v ≤ 0 → a.hi*v ≤ a.lo*v) :=
    ⟨mul_le_mul_of_nonneg_right ha,mul_le_mul_of_nonpos_right ha⟩
  obtain ⟨h₁,h₂⟩ := row a.lo
  obtain ⟨h₃,h₄⟩ := row a.hi
  obtain ⟨h₅,h₆⟩ := col b.lo
  obtain ⟨h₇,h₈⟩ := col b.hi
  unfold corners
  split_ifs <;> dsimp only <;> omega

/-- The signed interval product in the numerical verifier encloses real
multiplication, including the case in which both factors cross zero. -/
theorem contains_mul {a b : I} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (mul a b).Contains (x*y) := by
  let S := (unit:ℝ)
  have hs := unit_pos
  obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := corners_valid a b (of_decide_eq_true (valid_of_contains hx)) (of_decide_eq_true (valid_of_contains hy))
  have raw (v : I) (z : ℝ) (hz : v.Contains z) : (v.lo:ℝ) ≤ z*S ∧ z*S ≤ v.hi :=
    ⟨(div_le_iff₀ hs).mp hz.1,(le_div_iff₀ hs).mp hz.2⟩
  have corner {l r u v : ℤ} (h : l ≤ u*v ∧ u*v ≤ r) :
      (l:ℝ) ≤ (u:ℝ)*(v:ℝ) ∧ (u:ℝ)*(v:ℝ) ≤ (r:ℝ) := by exact_mod_cast h
  have prod := between_by_corners (raw _ _ hx) (raw _ _ hy) (corner h₀₀) (corner h₀₁) (corner h₁₀) (corner h₁₁)
  have repr : mul a b = ⟨(corners a b).1/unit,ceilDiv (corners a b).2 unit⟩ := by
    simp only [mul,valid_of_contains hx,valid_of_contains hy,Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false,corners]
  rw [repr]
  have unitInt : (0:ℤ) < unit := by exact_mod_cast unit_pos
  have low := ediv_real_le (corners a b).1 unit unitInt
  have high := real_le_ceilDiv (corners a b).2 unit unitInt
  constructor
  · apply (div_le_iff₀ hs).2
    apply low.trans
    apply (div_le_iff₀ hs).2
    convert prod.1 using 1; ring
  · apply (le_div_iff₀ hs).2
    apply le_trans _ high
    apply (le_div_iff₀ hs).2
    convert prod.2 using 1; ring

end SPA.I
