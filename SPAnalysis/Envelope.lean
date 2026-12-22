module
public import SPAnalysis.Caps
import all SPAnalysis.Caps
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.PSeries
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace SurveyPropagation

def clauseSlope (k : ℕ) (hk : 0 < k) (x : Law) : ℝ :=
  ∫ r, logCost r ∂(productLaw k hk x : Measure Message)

/-- Antitonicity compares the nth moment to the first n moments. -/
theorem order_mul_moment_le_inverse (x : Law) (hi : finiteInverse x) (n : ℕ) :
    (n:ℝ)*moment x n ≤ inverseMoment x := by
  calc _ = ∑ i ∈ Finset.range n, moment x n := by simp
       _ ≤ ∑ i ∈ Finset.range n, moment x i :=
         Finset.sum_le_sum fun i mem => moment_antitone x (Finset.mem_range.mp mem).le
       _ ≤ _ := moment_head_le_inverse x hi n

/-- Continuity of the actual expected clause cost under weak convergence
within any common inverse cap. -/
theorem clauseSlope_continuousOn (k : ℕ) (hk : 0 < k) (M : ℝ) :
    ContinuousOn (clauseSlope k hk) {x : Law | finiteInverse x ∧ inverseMoment x ≤ M} := by
  let S := {x : Law | finiteInverse x ∧ inverseMoment x ≤ M}
  rw [continuousOn_iff_continuous_restrict]
  let F (j : ℕ) (x : S) := slopeTerm k x.val j
  have ident (x : S) : (∑' j, F j x) = clauseSlope k hk x.val := (clause_series k hk x.val x.property.1).tsum_eq
  have cont (j : ℕ) : Continuous (F j) :=
    (((moment_continuous (j+1)).comp continuous_subtype_val).pow k).div_const _
  let d (j : ℕ) : ℝ := (j+1:ℕ)
  have hs : Summable (fun j => M*(1/d j^2)) := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have maj (j : ℕ) (x : S) : ‖F j x‖ ≤ M*(1/d j^2) := by
    let m := moment x.val (j+1)
    have hm : 0 ≤ m := moment_nonneg _ _
    have hu : m ≤ 1 := by
      apply (moment_antitone x.val (Nat.zero_le _)).trans
      simp [moment]
    have hd : 0 < d j := by
      dsimp [d]
      positivity
    have hp : m^k ≤ m := by simpa only [pow_one] using pow_le_pow_of_le_one hm hu hk
    have hmM : m ≤ M/d j := (le_div_iff₀ hd).mpr (by
      rw [mul_comm]; exact (order_mul_moment_le_inverse x.val x.property.1 (j+1)).trans x.property.2)
    change ‖m^k / d j‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg hm _) hd.le)]
    calc m^k / d j ≤ (M/d j)/d j := div_le_div_of_nonneg_right (hp.trans hmM) hd.le
         _ = _ := by ring
  change Continuous (fun x : S => clauseSlope k hk x.val)
  rw [← funext ident]
  exact continuous_tsum cont hs maj

/-- A supporting slope that is continuous along a set is its derivative,
including the corresponding one-sided derivative at a closed endpoint. -/
theorem derivative_of_support {S : Set ℝ} {g m : ℝ → ℝ} (t : ℝ) (ht : t ∈ S)
    (hc : ContinuousWithinAt m S t)
    (support : ∀ a ∈ S, ∀ b ∈ S, m a*(b-a) ≤ g b-g a) : HasDerivWithinAt g (m t) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hh : Tendsto m (𝓝[S \ {t}] t) (𝓝 (m t)) := hc.mono diff_subset
  have hconst : Tendsto (fun _ : ℝ => m t) (𝓝[S \ {t}] t) (𝓝 (m t)) := tendsto_const_nhds
  have hb : ∀ᶠ v in 𝓝[S \ {t}] t, min (m t) (m v) ≤ slope g t v ∧ slope g t v ≤ max (m t) (m v) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have h₁ := support t ht v hv.1
    have h₂ := support v hv.1 t ht
    have hne : v ≠ t := hv.2
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hl|hr
    · have hd := sub_neg.mpr hl
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hd).mpr (by linarith only [h₂])),
        ((div_le_iff_of_neg hd).mpr h₁).trans (le_max_left _ _)⟩
    · have hd := sub_pos.mpr hr
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hd).mpr h₁),
        ((div_le_iff₀ hd).mpr (by linarith only [h₂])).trans (le_max_right _ _)⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (hb.mono fun _ => And.left) (hb.mono fun _ => And.right)
  · simpa only [min_self] using hconst.min hh
  · simpa only [max_self] using hconst.max hh

/-- Strict ascent on an invariant compact class makes its unique fixed
law maximize its true SP score. -/
theorem selected_maximizes_of_ascent (k : ℕ) (hk : 2 < k) (α : NNReal) (K : Set Law)
    (hK : IsCompact K) (η : Law) (hη : η ∈ K) (invariant : MapsTo (update k hk α) K K)
    (unique : ∀ x ∈ K, update k hk α x = x → x = η)
    (cont : ContinuousOn (score k hk α) K)
    (ascent : ∀ x ∈ K, update k hk α x ≠ x → score k hk α x < score k hk α (update k hk α x)) :
    ∀ x ∈ K, score k hk α x ≤ score k hk α η := by
  obtain ⟨v,hv,hmax⟩ := hK.exists_isMaxOn ⟨η,hη⟩ cont
  have fix : update k hk α v = v := by
    by_contra hn
    exact (not_lt_of_ge (hmax (invariant hv))) (ascent v hv hn)
  exact unique v hv fix ▸ hmax

/-- The envelope step for a single density panel. Supporting tangents
here are for the score of a fixed input law, evaluated at its own density.
They and maximality imply the derivative of the composed selected score. -/
theorem selected_derivative_on_panel (k : ℕ) (hk : 2 < k) (S : Set ℝ) (η : ℝ → Law) (M : ℝ)
    (cont : ContinuousOn η S) (cap : ∀ u ∈ S, finiteInverse (η u) ∧ inverseMoment (η u) ≤ M)
    (maximum : ∀ u ∈ S, ∀ v ∈ S, score k hk v.toNNReal (η u) ≤ selectedScore k hk η v)
    (tangent : ∀ u ∈ S, ∀ v ∈ S, clauseSlope k (by omega) (η u)*(v-u) ≤
      score k hk v.toNNReal (η u) - score k hk u.toNNReal (η u)) :
    ∀ t ∈ S, HasDerivWithinAt (selectedScore k hk η) (clauseSlope k (by omega) (η t)) S t := by
  have hs := (clauseSlope_continuousOn k (by omega) M).comp cont cap
  intro t ht
  apply derivative_of_support (m := fun u => clauseSlope k (by omega) (η u)) t ht (hs t ht)
  intro u hu v hv
  exact (tangent u hu v hv).trans (sub_le_sub_right (maximum u hu v hv) _)

theorem tangent_of_convex {S : Set ℝ} {f : ℝ → ℝ} (cf : ConvexOn ℝ S f)
    {u v m : ℝ} (hu : u ∈ S) (hv : v ∈ S) (dm : HasDerivWithinAt f m S u) :
    m*(v-u) ≤ f v-f u := by
  rcases lt_trichotomy u v with lt|eq|gt
  · have h := cf.le_slope_of_hasDerivWithinAt hu hv lt dm
    rw [slope_def_field] at h
    exact (le_div_iff₀ (sub_pos.mpr lt)).mp h
  · simp [eq]
  · have h := cf.slope_le_of_hasDerivWithinAt hv hu gt dm
    rw [slope_def_field] at h
    have b := (div_le_iff₀ (sub_pos.mpr gt)).mp h
    linarith only [b]

/-- On a common maximizing class, strict convexity of each fixed-input
score gives strict convexity of the selected score on that panel. -/
theorem selected_strictConvexOn (k : ℕ) (hk : 2 < k) (S : Set ℝ) (cS : Convex ℝ S) (η : ℝ → Law)
    (fixed : ∀ u ∈ S, StrictConvexOn ℝ S (fun v : ℝ => score k hk v.toNNReal (η u)))
    (maximum : ∀ u ∈ S, ∀ v ∈ S, score k hk v.toNNReal (η u) ≤ selectedScore k hk η v) :
    StrictConvexOn ℝ S (selectedScore k hk η) := by
  refine ⟨cS,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let u := a • x + b • y
  have hu : u ∈ S := cS hx hy ha.le hb.le hab
  have strict := (fixed u hu).2 hx hy hxy ha hb hab
  exact strict.trans_le (add_le_add (mul_le_mul_of_nonneg_left (maximum u hu x hx) ha.le)
    (mul_le_mul_of_nonneg_left (maximum u hu y hy) hb.le))

end SurveyPropagation
