module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section


/-!
Density of the two-point tests in Proposition B.4.
Index (n,l) here corresponds to the manuscript's (n+2,l).
The two moment orders discarded by calibration are never needed.
-/

namespace Stationarity
open scoped RealInnerProductSpace Topology
open Filter Set
noncomputable section

/-- A one-sided proof of uniqueness of power series. Only convergence
on an open interval to the right of zero is required. -/
private theorem right_limit (a : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hs : ∀ x ∈ Ioo 0 R, Summable (fun n => a n * x ^ n)) :
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[>] 0) (𝓝 (a 0)) := by
  obtain ⟨r,hr,hrr⟩ := exists_between hR
  have hh : (∑' n, a n * (0 : ℝ) ^ n) = a 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  rw [← hh]
  apply tendsto_tsum_of_dominated_convergence (f := fun x n => a n * x ^ n)
    (g := fun n => a n * (0 : ℝ) ^ n) (hs r ⟨hr,hrr⟩).norm
  · intro n
    exact tendsto_const_nhds.mul ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ)))).pow n)
  · filter_upwards [Ioo_mem_nhdsGT hr] with x hx n
    rw [norm_mul, norm_mul, Real.norm_eq_abs (x ^ n), Real.norm_eq_abs (r ^ n),
      abs_of_nonneg (pow_nonneg hx.1.le _), abs_of_nonneg (pow_nonneg hr.le _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le n) (norm_nonneg _)

theorem powerSeries_zero_right (a : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    (hs : ∀ x ∈ Ioo 0 R, Summable (fun n => a n * x ^ n))
    (hz : ∀ x ∈ Ioo 0 R, (∑' n, a n * x ^ n) = 0) :
    ∀ n, a n = 0 := by
  have h0 (b : ℕ → ℝ) (hb : ∀ x ∈ Ioo 0 R, Summable (fun n => b n * x ^ n))
      (hzero : ∀ x ∈ Ioo 0 R, (∑' n, b n * x ^ n) = 0) : b 0 = 0 := by
    apply tendsto_nhds_unique (right_limit b hR hb)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with x hx
    exact (hzero x hx).symm
  intro n
  induction n generalizing a with
  | zero => exact h0 a hs hz
  | succ n ih =>
    refine ih (fun j => a (j + 1)) ?_ ?_
    · intro x hx
      have hh := ((summable_nat_add_iff 1).2 (hs x hx)).mul_right x⁻¹
      simpa only [pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hx.1.ne'] using hh
    · intro x hx
      have hh := hz x hx
      rw [(hs x hx).tsum_eq_zero_add, h0 a hs hz, zero_mul, zero_add] at hh
      simp_rw [pow_succ, ← mul_assoc, tsum_mul_right] at hh
      exact (mul_eq_zero.mp hh).resolve_right hx.1.ne'

/-- The order-two zero enforces both the zero intercept and the zero
slope of the affine relation induced by a two-point report. -/
theorem report_series_zero (a : ℕ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1, Summable (fun n => a n * x ^ n))
    (hreport : ∀ u v : ℝ, 0 < u → u < t → t < v → v < 1 →
      (v - t) * (u^2 * ∑' n, a n * u ^ n) +
      (t - u) * (v^2 * ∑' n, a n * v ^ n) =
      (v - u) * (t^2 * ∑' n, a n * t ^ n)) :
    ∀ n, a n = 0 := by
  obtain ⟨v,hv,hv1⟩ := exists_between ht.2
  let f (x : ℝ) := ∑' n, a n * x ^ n
  let B := v * (t^2 * f t) - t * (v^2 * f v)
  let C := v^2 * f v - t^2 * f t
  have hh (u : ℝ) (hu : u ∈ Ioo 0 t) :
      u * (u * ((v - t) * f u) - C) = B := by
    dsimp [B,C,f]
    linarith only [hreport u v hu.1 hu.2 hv hv1]
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hf : Tendsto (fun x : ℝ => (v-t) * f x) (𝓝[>] 0) (𝓝 ((v-t) * a 0)) :=
    tendsto_const_nhds.mul (right_limit a zero_lt_one hs)
  have he {g : ℝ → ℝ} {w c : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 w))
      (hgc : ∀ u ∈ Ioo 0 t, u * g u = c) : c = 0 := by
    have hh' : Tendsto (fun u : ℝ => u * g u) (𝓝[>] 0) (𝓝 0) := by
      simpa using hi.mul hg
    apply tendsto_nhds_unique _ hh'
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
    exact (hgc u hu).symm
  have hb : B = 0 := he ((hi.mul hf).sub_const C) hh
  have huc (u : ℝ) (hu : u ∈ Ioo 0 t) : u * ((v - t) * f u) = C :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((hh u hu).trans hb)).resolve_left hu.1.ne')
  have hc : C = 0 := he hf huc
  refine powerSeries_zero_right a ht.1 (fun x hx => hs x ⟨hx.1,hx.2.trans ht.2⟩) ?_
  intro x hx
  have hh' := (mul_eq_zero.mp ((huc x hx).trans hc)).resolve_left hx.1.ne'
  exact (mul_eq_zero.mp hh').resolve_left (sub_pos.mpr hv).ne'

/-- Coefficients start at order two in the report y. -/
def reportSeries (a : ℕ × ℕ → ℝ) (t y : ℝ) : ℝ :=
  y^2 * ∑' i : ℕ × ℕ, a i * t^i.2 * y^i.1

/-- Bivariate power-series uniqueness for the calibrated two-point tests.
Clearing the denominator v-u makes the two-point weights v-t and t-u. -/
theorem reportSeries_coefficients_zero (a : ℕ × ℕ → ℝ)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      Summable (fun i : ℕ × ℕ => a i * t^i.2 * y^i.1))
    (hreport : ∀ t u v : ℝ, 0 < u → u < t → t < v → v < 1 →
      (v - t) * reportSeries a t u + (t - u) * reportSeries a t v =
      (v - u) * reportSeries a t t) :
    ∀ i, a i = 0 := by
  let b (t : ℝ) (n : ℕ) := ∑' l, a (n,l) * t^l
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      y^2 * (∑' n, b t n * y ^ n) = reportSeries a t y := by
    unfold reportSeries
    rw [(hs t ht y hy).tsum_prod]
    simp only [b, tsum_mul_right]
  have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ n, b t n = 0 := by
    apply report_series_zero _ ht
    · intro y hy
      simpa only [b, tsum_mul_right] using (hs t ht y hy).prod
    · intro u v hu hut htv hv
      rw [he t ht u ⟨hu,hut.trans ht.2⟩, he t ht v ⟨ht.1.trans htv,hv⟩, he t ht t ht]
      exact hreport t u v hu hut htv hv
  rintro ⟨n,l⟩
  refine powerSeries_zero_right (fun j => a (n,j)) zero_lt_one ?_ (fun t ht => hb t ht n) l
  intro t ht
  have h := ((hs t ht t ht).prod_factor n).mul_right (t^n)⁻¹
  simpa only [mul_inv_cancel_right₀ (pow_pos ht.1 n).ne'] using h

/-- Coordinates are in the unweighted ℓ² space after absorbing the
square root of the weight into each coordinate. -/
abbrev MomentSpace := lp (fun _ : ℕ × ℕ => ℝ) 2

def geometricVector (w : ℕ × ℕ → ℝ) (hw : ∀ i, w i ∈ Ioc (0 : ℝ) 1)
    {t y : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : MomentSpace :=
  ⟨fun i => w i * t^i.2 * y^i.1, by
    apply Memℓp.of_exponent_ge (q := 1) _ one_le_two
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one]
    rw [summable_norm_iff]
    have hy' := summable_geometric_of_lt_one hy.1.le hy.2
    have ht' := summable_geometric_of_lt_one ht.1.le ht.2
    refine Summable.of_nonneg_of_le ?_ ?_ (hy'.mul_of_nonneg ht'
      (fun i => pow_nonneg hy.1.le i) (fun i => pow_nonneg ht.1.le i))
    · intro i
      exact mul_nonneg (mul_nonneg (hw i).1.le (pow_nonneg ht.1.le _)) (pow_nonneg hy.1.le _)
    · intro i
      rw [mul_comm (y ^ i.1)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (pow_nonneg ht.1.le _) (hw i).2) (pow_nonneg hy.1.le _)⟩

/-- The synthetic input vectors for a two-point report on u and v of
mean t, multiplied by v-u to avoid a denominator. The diagonal weight
w can be √(w_n a_nl) or just √w_n. -/
def twoPointVector (w : ℕ × ℕ → ℝ) (hw : ∀ i, w i ∈ Ioc (0 : ℝ) 1)
    {t u v : ℝ} (hu : 0 < u) (hut : u < t) (htv : t < v) (hv : v < 1) :
    MomentSpace :=
  let ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans hut,htv.trans hv⟩
  ((v - t) * u^2) • geometricVector w hw ht (y := u) ⟨hu,hut.trans ht.2⟩ +
  ((t - u) * v^2) • geometricVector w hw ht (y := v) ⟨ht.1.trans htv,hv⟩ -
  ((v - u) * t^2) • geometricVector w hw ht ht

def twoPointFamily (w : ℕ × ℕ → ℝ) (hw : ∀ i, w i ∈ Ioc (0 : ℝ) 1) :
    Set MomentSpace :=
  {z | ∃ (t u v : ℝ) (hu : 0 < u) (hut : u < t) (htv : t < v) (hv : v < 1),
    z = twoPointVector w hw hu hut htv hv}

theorem twoPointFamily_dense (w : ℕ × ℕ → ℝ) (hw : ∀ i, w i ∈ Ioc (0 : ℝ) 1) :
    Dense (Submodule.span ℝ (twoPointFamily w hw) : Set MomentSpace) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices hh : (Submodule.span ℝ (twoPointFamily w hw)).topologicalClosure = ⊤ by
    rw [hh]
    rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  let a (i : ℕ × ℕ) := z i * w i
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasSum (fun i : ℕ × ℕ => a i * t^i.2 * y^i.1)
        ⟪geometricVector w hw ht hy,z⟫ := by
    apply (lp.hasSum_inner (𝕜 := ℝ) (geometricVector w hw ht hy) z).congr_fun
    intro i
    change a i * t ^ i.2 * y ^ i.1 = ⟪w i * t ^ i.2 * y ^ i.1,z i⟫
    simp only [RCLike.inner_apply, conj_trivial, a, mul_assoc]
  have ha : ∀ i, a i = 0 := by
    apply reportSeries_coefficients_zero _ (fun t ht y hy => (he t ht y hy).summable)
    intro t u v hu hut htv hv
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans hut,htv.trans hv⟩
    have hp := (Submodule.mem_orthogonal _ _).mp hz (twoPointVector w hw hu hut htv hv)
      (Submodule.subset_span ⟨t,u,v,hu,hut,htv,hv,rfl⟩)
    simp only [twoPointVector, inner_sub_left, inner_add_left, real_inner_smul_left] at hp
    unfold reportSeries
    rw [(he t ht u ⟨hu,hut.trans ht.2⟩).tsum_eq, (he t ht v ⟨ht.1.trans htv,hv⟩).tsum_eq,
      (he t ht t ht).tsum_eq]
    simpa only [mul_assoc] using sub_eq_zero.mp hp
  apply lp.ext
  funext i
  change z i = 0
  exact (mul_eq_zero.mp (ha i)).resolve_right (hw i).1.ne'

end
end Stationarity
