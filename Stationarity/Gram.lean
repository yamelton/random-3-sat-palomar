module
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section


/-!
The operator step of Proposition B.4. The decay constant may depend on the
test vector. No uniformity over a dense set or compactness is assumed.
The proof uses log-convexity of the norms along each orbit in place of
the spectral theorem. The inverse bound is a completion of squares.
-/

namespace Stationarity

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the norms along an orbit of a symmetric operator are bounded by
a constant times q^n, then the first step expands its vector by at most q. -/
theorem norm_le_of_orbit_decay (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    {q : ℝ} (hq : 0 < q) (x : E) (C : ℝ)
    (hC : ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C * q ^ n) :
    ‖T x‖ ≤ q * ‖x‖ := by
  by_contra! h
  have hx : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr ?_
    intro h0
    simp [h0] at h
  let t := ‖T x‖ / ‖x‖
  have ht : q < t := (lt_div_iff₀ hx).mpr h
  have ht0 := lt_trans hq ht
  have step (y : E) (hy : 0 < ‖y‖) (hnext : t * ‖y‖ ≤ ‖T y‖) :
      t * ‖T y‖ ≤ ‖T (T y)‖ := by
    apply le_of_mul_le_mul_left _ hy
    calc
      ‖y‖ * (t * ‖T y‖) = (t * ‖y‖) * ‖T y‖ := by ring
      _ ≤ ‖T y‖ * ‖T y‖ := mul_le_mul_of_nonneg_right hnext (norm_nonneg _)
      _ = ⟪y,T (T y)⟫ := by rw [← hT y (T y), real_inner_self_eq_norm_mul_norm]
      _ ≤ ‖y‖ * ‖T (T y)‖ := real_inner_le_norm _ _
  have horbit (n : ℕ) :
      t ^ n * ‖x‖ ≤ ‖(T ^ n) x‖ ∧ t * ‖(T ^ n) x‖ ≤ ‖T ((T ^ n) x)‖ := by
    induction n with
    | zero => simp [t, div_mul_cancel₀ _ hx.ne']
    | succ n ih =>
      rw [pow_succ' T, Module.End.mul_apply, pow_succ' t, mul_assoc]
      exact ⟨le_trans (mul_le_mul_of_nonneg_left ih.1 ht0.le) ih.2,
        step _ (lt_of_lt_of_le (by positivity) ih.1) ih.2⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖x‖) ((one_lt_div hq).mpr ht)
  rw [div_pow, div_lt_div_iff₀ hx (pow_pos hq n)] at hn
  exact (not_lt_of_ge ((horbit n).1.trans (hC n))) hn

/-- A nonuniform geometric estimate on the even quadratic moments of a
total family implies a uniform norm bound on the whole Hilbert space. -/
theorem opNorm_le_of_total_decay (T : E →L[ℝ] E) (hT : T.toLinearMap.IsSymmetric)
    {q : ℝ} (hq : 0 < q) (S : Set E)
    (hdense : Dense (Submodule.span ℝ S : Set E))
    (hdecay : ∀ x ∈ S, ∃ C : ℝ, ∀ n : ℕ,
      ⟪x,(T.toLinearMap ^ (2*n)) x⟫ ≤ C * q ^ (2*n)) :
    ‖T‖ ≤ q := by
  have hspan (x : E) (hx : x ∈ Submodule.span ℝ S) :
      ∃ C : ℝ, ∀ n : ℕ, ‖(T.toLinearMap ^ n) x‖ ≤ C * q ^ n := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C,hC⟩ := hdecay x hx
      have hC0 := hC 0
      simp only [mul_zero, pow_zero, Module.End.one_apply, mul_one,
        real_inner_self_eq_norm_sq] at hC0
      refine ⟨Real.sqrt C, fun n => ?_⟩
      have h := hC n
      rw [two_mul, pow_add, Module.End.mul_apply, ← (hT.pow n) x,
        real_inner_self_eq_norm_sq, ← two_mul, mul_comm 2 n, pow_mul] at h
      have ht := Real.le_sqrt_of_sq_le h
      rwa [Real.sqrt_mul ((sq_nonneg _).trans hC0), Real.sqrt_sq (pow_pos hq n).le] at ht
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨C,hC⟩ := hx
      obtain ⟨D,hD⟩ := hy
      refine ⟨C + D, fun n => ?_⟩
      rw [map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
    | smul a x _ hx =>
      obtain ⟨C,hC⟩ := hx
      refine ⟨‖a‖ * C, fun n => ?_⟩
      rw [map_smul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
  have hc : IsClosed {x | ‖T x‖ ≤ q * ‖x‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hs : (Submodule.span ℝ S : Set E) ⊆ {x | ‖T x‖ ≤ q * ‖x‖} := by
    intro x hx
    obtain ⟨C,hC⟩ := hspan x hx
    exact norm_le_of_orbit_decay _ hT hq x C hC
  exact T.opNorm_le_bound hq.le fun x => closure_minimal hs hc (hdense x)

/-- If the positive quadratic form of K on the image of R is bounded by
q, then ‖R K x‖² ≤ q ⟪x,Kx⟫. This avoids square roots of K entirely. -/
theorem norm_sq_of_compression (K R : E →L[ℝ] E)
    (hK : K.toLinearMap.IsSymmetric) (hR : R.toLinearMap.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,K x⟫) {q : ℝ} (hq : 0 < q)
    (hcomp : ∀ y, ⟪R y,K (R y)⟫ ≤ q * ‖y‖ ^ 2)
    (x : E) : ‖R (K x)‖ ^ 2 ≤ q * ⟪x,K x⟫ := by
  let y := R (K x)
  have heq : ⟪K x, R y⟫ = ‖y‖ ^ 2 := by
    rw [← hR.apply_clm, show R (K x) = y from rfl, real_inner_self_eq_norm_sq]
  have h := hpos (q • x - R y)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, ← hK.apply_clm x (R y), real_inner_comm (K x) (R y),
    heq] at h
  change ‖y‖ ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ hq
  linarith only [h, hcomp y]

/-- With A = R², this says K ≤ (A + δ I)⁻¹ in quadratic form order.
The right side is evaluated on any solution v to (A + δ I)v = x.
The proof needs neither invertibility nor a square root of K. -/
theorem inverse_bound (K R : E →L[ℝ] E)
    (hK : K.toLinearMap.IsSymmetric) (hR : R.toLinearMap.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,K x⟫) {M q δ : ℝ}
    (hM : 0 < M) (hq : 0 < q) (hδ : 0 ≤ δ) (hbudget : q + δ * M ≤ 1)
    (hbound : ∀ y, ⟪y,K y⟫ ≤ M * ‖y‖ ^ 2)
    (hcomp : ∀ y, ⟪R y,K (R y)⟫ ≤ q * ‖y‖ ^ 2)
    (x v : E) (hv : R (R v) + δ • v = x) :
    ⟪x,K x⟫ ≤ ⟪x,v⟫ := by
  have h1 := norm_sq_of_compression K R hK hR hpos hq hcomp x
  have h2 : ‖K x‖ ^ 2 ≤ M * ⟪x,K x⟫ :=
    norm_sq_of_compression K (ContinuousLinearMap.id ℝ E) hK
      (fun _ _ => rfl) hpos hM hbound x
  have h3 : ‖R (K x)‖ ^ 2 + δ * ‖K x‖ ^ 2 ≤ ⟪x,K x⟫ := by
    calc
      _ ≤ q * ⟪x,K x⟫ + δ * (M * ⟪x,K x⟫) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hδ)
      _ = (q + δ * M) * ⟪x,K x⟫ := by ring
      _ ≤ ⟪x,K x⟫ := mul_le_of_le_one_left (hpos x) hbudget
  have he (y : E) : ⟪x,y⟫ = ⟪R v,R y⟫ + δ * ⟪v,y⟫ := by
    rw [← hv, inner_add_left, real_inner_smul_left, hR.apply_clm (R v)]
  have hs (a b : E) : 2 * ⟪a,b⟫ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    linarith only [real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]
  have hvv := he v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hvv
  linarith only [h3, he (K x), hvv, hs (R v) (R (K x)),
    mul_le_mul_of_nonneg_left (hs v (K x)) hδ]

/-- Proposition B.4, from the even test moments of RKR through the
inverse comparison on each vector. -/
theorem inverse_bound_of_total_decay (K R : E →L[ℝ] E)
    (hK : K.toLinearMap.IsSymmetric) (hR : R.toLinearMap.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,K x⟫) {M q δ : ℝ}
    (hM : 0 < M) (hq : 0 < q) (hδ : 0 ≤ δ) (hbudget : q + δ * M ≤ 1)
    (hbound : ∀ y, ⟪y,K y⟫ ≤ M * ‖y‖ ^ 2)
    (S : Set E) (hdense : Dense (Submodule.span ℝ S : Set E))
    (hdecay : ∀ y ∈ S, ∃ C : ℝ, ∀ n : ℕ,
      ⟪y,((R * K * R).toLinearMap ^ (2*n)) y⟫ ≤ C * q ^ (2*n))
    (x v : E) (hv : R (R v) + δ • v = x) :
    ⟪x,K x⟫ ≤ ⟪x,v⟫ := by
  have hT : (R * K * R).toLinearMap.IsSymmetric := by
    intro a b
    change ⟪R (K (R a)),b⟫ = ⟪a,R (K (R b))⟫
    rw [hR.apply_clm, hK.apply_clm, hR.apply_clm]
  have hnorm := opNorm_le_of_total_decay (R * K * R) hT hq S hdense hdecay
  refine inverse_bound K R hK hR hpos hM hq hδ hbudget hbound ?_ x v hv
  intro y
  rw [hR.apply_clm y]
  calc
    _ ≤ ‖y‖ * ‖(R * K * R) y‖ := real_inner_le_norm _ _
    _ ≤ ‖y‖ * (q * ‖y‖) :=
      mul_le_mul_of_nonneg_left (((R * K * R).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg y))) (norm_nonneg _)
    _ = _ := by ring

end Stationarity
