module
public import Stationarity.Total
import all Stationarity.Total
public import Stationarity.Silent
import all Stationarity.Silent
public import Stationarity.MomentTail
import all Stationarity.MomentTail
@[expose] public section


/-!
The density argument, the geometric decay of test-vector quadratic
forms and the resulting strict bound for Proposition B.4, in weighted
moment coordinates. Indices (n,l) stand for (n+2,l) throughout.
-/

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Stationarity

/-- Coordinate formula for the calibrated two-point test multiplied by
v-u, in ordinary ℓ² with all weights absorbed into w. -/
theorem twoPoint_coordinate (w : ℕ × ℕ → ℝ) (hw : ∀ i, w i ∈ Ioc (0 : ℝ) 1)
    {t u v : ℝ} (hu : 0 < u) (hut : u < t) (htv : t < v) (hv : v < 1)
    (i : ℕ × ℕ) :
    (twoPointVector w hw hu hut htv hv) i =
      ((v-t)*u^(i.1+2) + (t-u)*v^(i.1+2) - (v-u)*t^(i.1+2)) * (w i * t^i.2) := by
  simp only [twoPointVector, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, geometricVector, pow_add]
  ring

theorem twoPoint_coordinate_bound (w : ℕ × ℕ → ℝ)
    (hw : ∀ i, w i ∈ Ioc (0 : ℝ) 1) {t u v : ℝ} (hu : 0 < u)
    (hut : u < t) (htv : t < v) (hv : v < 1) (i : ℕ × ℕ) :
    |(twoPointVector w hw hu hut htv hv) i| ≤ w i * t^i.2 := by
  rw [twoPoint_coordinate, abs_mul, abs_of_nonneg
    (mul_nonneg (hw i).1.le (pow_nonneg (hu.trans hut).le i.2))]
  apply mul_le_of_le_one_left (mul_nonneg (hw i).1.le (pow_nonneg (hu.trans hut).le i.2))
  have ht := hu.trans hut
  have huv := hut.trans htv
  have h₁ := mul_le_of_le_one_right (sub_pos.mpr htv).le
    (pow_le_one₀ hu.le (huv.trans hv).le (n := i.1+2))
  have h₂ := mul_le_of_le_one_right (sub_pos.mpr hut).le
    (pow_le_one₀ (ht.trans htv).le hv.le (n := i.1+2))
  have h₃ := mul_le_of_le_one_right (sub_pos.mpr huv).le
    (pow_le_one₀ ht.le (htv.trans hv).le (n := i.1+2))
  have h₄ := mul_nonneg (sub_pos.mpr huv).le (pow_nonneg ht.le (i.1+2))
  have h₅ := mul_nonneg (sub_pos.mpr htv).le (pow_nonneg hu.le (i.1+2))
  have h₆ := mul_nonneg (sub_pos.mpr hut).le (pow_nonneg (ht.trans htv).le (i.1+2))
  rw [abs_sub_le_iff]
  constructor <;> linarith

def testWeight (a : ℕ × ℕ → ℝ) (i : ℕ × ℕ) := Real.sqrt (momentWeight i * a i)

theorem testWeight_mem {a : ℕ × ℕ → ℝ} (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1) (i : ℕ × ℕ) :
    testWeight a i ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_pos.mpr (mul_pos (momentWeight_pos i) (ha i).1),
    Real.sqrt_le_one.mpr ?_⟩
  apply (mul_le_of_le_one_right (momentWeight_pos i).le (ha i).2).trans
  unfold momentWeight
  exact one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) i.1])
      (by linarith [Nat.cast_nonneg (α := ℝ) i.1])) |>.trans_eq (one_div_one)

/-- The factor 1/2 in the Taylor estimate may be absorbed into C.
In particular no uniform estimate in the two-point report is required. -/
def TestDecay (T : MomentSpace →L[ℝ] MomentSpace) (q : ℝ)
    {a : ℕ × ℕ → ℝ} (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1) : Prop :=
  ∀ y ∈ twoPointFamily (testWeight a) (testWeight_mem ha),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (i : ℕ × ℕ),
      |((T.toLinearMap ^ j) y) i| ≤
        C * q ^ j * (testWeight a i * (((i.1 : ℝ) + 2) * ((i.1 : ℝ) + 1)))

/-- The factor growing quadratically in n cancels the moment weight.
For prior t, only the summable envelope b_n times t^l remains. -/
theorem test_quadratic_decay {a : ℕ × ℕ → ℝ} (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1)
    (b : ℕ → ℝ) (hb : Summable b) (henv : ∀ i : ℕ × ℕ, a i ≤ b i.1)
    (T : MomentSpace →L[ℝ] MomentSpace) {q : ℝ} (hq : 0 < q)
    (hdec : TestDecay T q ha) (y : MomentSpace)
    (hy : y ∈ twoPointFamily (testWeight a) (testWeight_mem ha)) :
    ∃ C : ℝ, ∀ j : ℕ, ⟪y,(T.toLinearMap ^ j) y⟫ ≤ C * q ^ j := by
  obtain ⟨C,hC,hC'⟩ := hdec y hy
  obtain ⟨t,u,v,hu,hut,htv,hv,rfl⟩ := hy
  let z := twoPointVector (testWeight a) (testWeight_mem ha) hu hut htv hv
  have ht := hu.trans hut
  have hb' : 0 ≤ b := fun n => (ha (n,0)).1.le.trans (henv (n,0))
  let m (i : ℕ × ℕ) := b i.1 * t ^ i.2
  have hm : Summable m := hb.mul_of_nonneg
    (summable_geometric_of_lt_one ht.le (htv.trans hv)) hb' (fun l => pow_nonneg ht.le l)
  refine ⟨(∑' i, m i) * C, fun j => ?_⟩
  let z' := (T.toLinearMap ^ j) z
  have h₀ := lp.hasSum_inner (𝕜 := ℝ) z z'
  have h₁ := (hm.hasSum.mul_right C).mul_right (q^j)
  rw [← h₁.tsum_eq]
  change ⟪z,z'⟫ ≤ _
  rw [← h₀.tsum_eq]
  apply Summable.tsum_le_tsum _ h₀.summable h₁.summable
  intro i
  have hw := (testWeight_mem ha i).1
  have hw' : testWeight a i ^ 2 * (((i.1 : ℝ)+2) * ((i.1 : ℝ)+1)) = a i := by
    rw [testWeight, Real.sq_sqrt (mul_pos (momentWeight_pos i) (ha i).1).le,
      momentWeight]
    field_simp
  calc
    ⟪z i,z' i⟫ ≤ ‖z i‖ * ‖z' i‖ := real_inner_le_norm _ _
    _ ≤ testWeight a i * t^i.2 *
        (C * q ^ j * (testWeight a i * (((i.1 : ℝ)+2) * ((i.1 : ℝ)+1)))) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (twoPoint_coordinate_bound _ _ hu hut htv hv i)
        (hC' j i) (abs_nonneg _) (mul_nonneg hw.le (pow_nonneg ht.le _))
    _ = a i * t^i.2 * C * q^j := by rw [← hw']; ring
    _ ≤ m i * C * q^j := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (henv i) (pow_nonneg ht.le _)) hC) (pow_nonneg hq.le j)

theorem diagonal_symmetric (a : ℕ × ℕ → ℝ)
    (R : MomentSpace →L[ℝ] MomentSpace)
    (hR : ∀ (x : MomentSpace) i, (R x) i = Real.sqrt (a i) * x i) :
    R.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪R x,y⟫ = ⟪x,R y⟫
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [RCLike.inner_apply, conj_trivial, hR]
  ring

/-- Solve the diagonal equation in the actual ℓ² space. -/
theorem inverse_vector {a : ℕ × ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {δ : ℝ} (hδ : 0 < δ) (x : MomentSpace) :
    ∃ v : MomentSpace, ∀ i, v i = x i / (a i + δ) := by
  refine ⟨⟨fun i => x i / (a i + δ), ?_⟩, fun i => rfl⟩
  apply memℓp_gen
  have h := (lp.memℓp x).summable (by simp)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h ⊢
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (h.mul_right ((δ^2)⁻¹))
  intro i
  rw [norm_div, Real.norm_eq_abs (a i + δ), abs_of_pos (add_pos_of_nonneg_of_pos (ha i) hδ),
    div_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ)
    (pow_le_pow_left₀ hδ.le (le_add_of_nonneg_left (ha i)) 2)

/-- The small-information strict comparison with no abstract dense-family,
inverse, diagonal-sum or operator-norm assumptions. Inputs include the
coordinate decay of the marked update and the identification of the
silent second derivative. -/
theorem silent_strict_of_test_decay {a c : ℕ × ℕ → ℝ} {r Δ δ q : ℝ}
    (P : Comparison 2 r momentWeight a c a Δ) (hf : FinalSlope P)
    (D : SpectralData P.site) (hr : 0 < r)
    (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1) (b : ℕ → ℝ) (hb : Summable b)
    (henv : ∀ i : ℕ × ℕ, a i ≤ b i.1)
    (hδ : 0 < δ) (hcap : ∀ i, (c i-a i)^2 < 4*δ*c i)
    (K R : MomentSpace →L[ℝ] MomentSpace)
    (hK : K.toLinearMap.IsSymmetric)
    (hR : ∀ (x : MomentSpace) i, (R x) i = Real.sqrt (a i) * x i)
    (hpos : ∀ x, 0 ≤ ⟪x,K x⟫) (hq : 0 < q) (hbudget : q + δ * (3*r) ≤ 1)
    (hbound : ∀ y, ⟪y,K y⟫ ≤ (3*r) * ‖y‖ ^ 2)
    (hdec : TestDecay (R * K * R) q ha)
    (x : MomentSpace) (hx : ∀ i, x i = Real.sqrt (momentWeight i) * (c i^2-a i^2))
    (hV : P.site.V 0 = (3*r/2) * ⟪x,K x⟫)
    (hne : c ≠ a) : Δ < 0 := by
  have ha' (i) := (ha i).1.le
  obtain ⟨v,hv⟩ := inverse_vector ha' hδ x
  refine silent_strict_of_total_decay P hf D hr momentWeight_pos ha' hδ hcap K R hK
    (diagonal_symmetric a R hR) hpos hq hbudget hbound _
    (twoPointFamily_dense _ (testWeight_mem ha)) ?_ x v ?_ ?_ hV hne
  · intro y hy
    obtain ⟨C,hC⟩ := test_quadratic_decay ha b hb henv _ hq hdec y hy
    exact ⟨C, fun n => hC (2*n)⟩
  · apply lp.ext
    funext i
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR]
    rw [← mul_assoc, ← sq, Real.sq_sqrt (ha' i), ← add_mul, hv i,
      mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos (ha' i) hδ).ne']
  · apply (lp.hasSum_inner (𝕜 := ℝ) x v).congr_fun
    intro i
    simp only [RCLike.inner_apply, conj_trivial, hv, div_mul_eq_mul_div, ← sq, hx i,
      mul_pow, Real.sq_sqrt (momentWeight_pos i).le]

end Stationarity
