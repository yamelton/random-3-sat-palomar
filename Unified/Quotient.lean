module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section


/-!
Section 2. The degree parameter is d = k - 1. A series index n denotes moment n+1.
The pointwise calculation includes the boundary at zero.
-/
noncomputable section
namespace Unified.Quotient

def gamma (d : ℕ) : ℝ := ((d : ℝ) + 1) / d
def cost (d : ℕ) (r w c : ℝ) := r * c^(d+1) - 2 * w * c
def best (d : ℕ) (r w : ℝ) := (2 * w / (((d : ℝ) + 1) * r)) ^ (d : ℝ)⁻¹
def mass (d : ℕ) (r c : ℝ) := ((d : ℝ) + 1) * r / 2 * c^d
def scale (d : ℕ) : ℝ := d * (2 / ((d : ℝ) + 1)) ^ gamma d
def coeff (d : ℕ) (r : ℝ) : ℝ := scale d * r ^ (-(d : ℝ)⁻¹)

private def gap (d : ℕ) (x b : ℝ) :=
  x^(d+1) - ((d : ℝ)+1) * b^d * x + d * b^(d+1)

private lemma gap_succ (n : ℕ) (x b : ℝ) :
    gap (n+1) x b = b * gap n x b + (x - b) * (x^(n+1) - b^(n+1)) := by
  unfold gap
  push_cast
  simp only [pow_succ]
  ring

lemma monotone_product {n : ℕ} (hn : 0 < n) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hne : x ≠ b) : 0 < (x - b) * (x^n - b^n) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (pow_lt_pow_left₀ h hx hn.ne'))
  · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (pow_lt_pow_left₀ h hb hn.ne'))

private lemma gap_nonneg (d : ℕ) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    0 ≤ gap d x b := by
  induction d with
  | zero => simp [gap]
  | succ n ih =>
    rw [gap_succ]
    refine add_nonneg (mul_nonneg hb ih) ?_
    by_cases h : x = b
    · simp [h]
    · exact (monotone_product (Nat.succ_pos n) hx hb h).le

variable {d : ℕ} {r w x b : ℝ}

lemma cost_strict (hd : 0 < d) (hr : 0 < r) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hne : x ≠ b) : cost d r (mass d r b) b < cost d r (mass d r b) x := by
  rw [← sub_pos, show cost d r (mass d r b) x - cost d r (mass d r b) b =
      r * gap d x b by unfold cost mass gap; simp only [pow_succ]; ring]
  apply mul_pos hr
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl _ hd)
  | succ n =>
    rw [gap_succ]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb (gap_nonneg n hx hb))
      (monotone_product hd hx hb hne)

lemma best_nonneg (d : ℕ) (hr : 0 < r) (hw : 0 ≤ w) : 0 ≤ best d r w := by
  unfold best
  positivity

lemma mass_best (hd : 0 < d) (hr : 0 < r) (hw : 0 ≤ w) :
    mass d r (best d r w) = w := by
  unfold mass best
  rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne']
  field_simp

lemma best_mass (hd : 0 < d) (hr : 0 < r) (hx : 0 ≤ x) :
    best d r (mass d r x) = x := by
  have hw : 0 ≤ mass d r x := by unfold mass; positivity
  have e := mass_best hd hr hw
  change (((d : ℝ)+1)*r/2) * (best d r (mass d r x))^d =
      (((d : ℝ)+1)*r/2) * x^d at e
  have f := mul_left_cancel₀ (by positivity : ((d : ℝ)+1)*r/2 ≠ 0) e
  have h := best_nonneg d hr hw
  exact le_antisymm ((pow_le_pow_iff_left₀ h hx hd.ne').mp f.le)
    ((pow_le_pow_iff_left₀ hx h hd.ne').mp f.ge)

lemma cost_mass (d : ℕ) (r x : ℝ) : cost d r (mass d r x) x = -(d : ℝ)*r*x^(d+1) := by
  unfold cost mass
  simp only [pow_succ]
  ring

lemma gamma_eq (hd : 0 < d) : gamma d = 1 + (d : ℝ)⁻¹ := by
  unfold gamma
  field_simp

lemma cost_best (hd : 0 < d) (hr : 0 < r) (hw : 0 ≤ w) :
    cost d r w (best d r w) = -coeff d r * w ^ gamma d := by
  have e : cost d r w (best d r w) = -(d : ℝ)*r*(best d r w)^(d+1) := by
    simpa only [mass_best hd hr hw] using cost_mass d r (best d r w)
  rw [e]
  unfold best
  rw [← Real.rpow_mul_natCast (by positivity)]
  have he : (d : ℝ)⁻¹ * ((↑(d+1 : ℕ)) : ℝ) = gamma d := by
    push_cast
    rw [gamma, div_eq_mul_inv, mul_comm]
  rw [he, show 2*w / (((d : ℝ)+1)*r) = (2 / ((d : ℝ)+1))*w / r by field_simp,
      Real.div_rpow (by positivity) hr.le, Real.mul_rpow (by positivity) hw]
  unfold coeff scale
  rw [Real.rpow_neg hr.le, gamma_eq hd, Real.rpow_add hr, Real.rpow_one]
  have hp := Real.rpow_pos_of_pos hr (d : ℝ)⁻¹
  field_simp

/-- The nonnegative coordinate has a unique minimizer, without a moment constraint. -/
theorem coordinate (hd : 0 < d) (hr : 0 < r) (hw : 0 ≤ w) (hx : 0 ≤ x) :
    -coeff d r * w ^ gamma d ≤ cost d r w x ∧
    (-coeff d r * w ^ gamma d = cost d r w x ↔ x = best d r w) := by
  rw [← cost_best hd hr hw]
  by_cases h : x = best d r w
  · simp [h]
  · have l := cost_strict hd hr hx (best_nonneg d hr hw) h
    rw [mass_best hd hr hw] at l
    exact ⟨l.le, iff_of_false l.ne h⟩

def score (d : ℕ) (r S B : ℝ) := S - coeff d r * B
def ratio (d : ℕ) (S B : ℝ) := (scale d * B / S)^d

lemma scale_pos (hd : 0 < d) : 0 < scale d := by unfold scale; positivity

/-- Two-sided sign test at every positive density, hence uniqueness of the crossing. -/
theorem crossing (hd : 0 < d) (hr : 0 < r) {S B : ℝ} (hS : 0 < S) (hB : 0 ≤ B) :
    (0 ≤ score d r S B ↔ ratio d S B ≤ r) ∧
    (score d r S B ≤ 0 ↔ r ≤ ratio d S B) ∧
    (score d r S B = 0 ↔ r = ratio d S B) := by
  have ht := Real.rpow_pos_of_pos hr (d : ℝ)⁻¹
  have hs := scale_pos hd
  have hv : 0 ≤ scale d * B / S := by positivity
  have he : coeff d r * B = (scale d * B) / r ^ (d : ℝ)⁻¹ := by
    rw [coeff, Real.rpow_neg hr.le, div_eq_mul_inv]
    ring
  have h₁ : 0 ≤ score d r S B ↔ ratio d S B ≤ r := by
    unfold score ratio
    rw [sub_nonneg, he, div_le_iff₀ ht, ← Real.rpow_inv_natCast_pow hr.le hd.ne',
        pow_le_pow_iff_left₀ hv ht.le hd.ne', div_le_iff₀ hS, mul_comm S, Real.rpow_inv_natCast_pow hr.le hd.ne']
  have h₂ : score d r S B ≤ 0 ↔ r ≤ ratio d S B := by
    unfold score ratio
    rw [sub_nonpos, he, le_div_iff₀ ht, ← Real.rpow_inv_natCast_pow hr.le hd.ne',
        pow_le_pow_iff_left₀ ht.le hv hd.ne', le_div_iff₀ hS, mul_comm S, Real.rpow_inv_natCast_pow hr.le hd.ne']
  exact ⟨h₁, h₂, ⟨fun h => le_antisymm (h₂.mp h.le) (h₁.mp h.ge),
    fun h => le_antisymm (h₂.mpr h.le) (h₁.mpr h.ge)⟩⟩

end Unified.Quotient
