module
public import SPAnalysis.DensityDerivative
import all SPAnalysis.DensityDerivative
public import SPAnalysis.Selection
import all SPAnalysis.Selection
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal Topology

namespace SurveyPropagation

theorem inverse_productLaw_le (n : ℕ) (hn : 0 < n) (x : Law) (hi : finiteInverse x) :
    inverseMoment (productLaw n hn x) ≤ inverseMoment x := by
  have l := hasSum_moments _ (finiteInverse_productLaw n hn x hi)
  have r := hasSum_moments x hi
  rw [← l.tsum_eq,← r.tsum_eq]
  apply l.summable.tsum_le_tsum _ r.summable
  intro j
  rw [productLaw_moment]
  have hu : moment x j ≤ 1 := by apply (moment_antitone x (Nat.zero_le j)).trans; simp [moment]
  simpa only [pow_one] using pow_le_pow_of_le_one (moment_nonneg x j) hu hn

/-- For fixed density, the genuine SP score is weakly continuous throughout
any inverse cap. Its site term is a uniformly convergent moment series. -/
theorem score_continuous_on_cap (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (M : ℝ) :
    ContinuousOn (score k hk α) {x : Law | finiteInverse x ∧ inverseMoment x ≤ M} := by
  let rate := countRate k α
  let w (x : Law) := productLaw (k-1) (by omega) x
  let ν (x : Law) := complementLaw rate (w x)
  let S := {x : Law | finiteInverse x ∧ inverseMoment x ≤ M}
  let C := Real.exp ((rate:ℝ)*(M-1))
  let d (j : ℕ) : ℝ := (j+1:ℕ)
  let F (j : ℕ) (x : Law) := (moment (ν x) (j+1))^2/d j
  have comp : Continuous signComplement := by unfold signComplement; fun_prop
  have sw := (signLaw_continuous rate).comp (productLaw_continuous (k-1) (by omega : 0 < k-1))
  have mapped := Continuous.comp (f := fun x : Law => signLaw rate (w x)) (g := fun y : ProbabilityMeasure Factor => y.map measurable_signComplement.aemeasurable)
    (ProbabilityMeasure.continuous_map comp) sw
  have cv : Continuous ν := mapped
  have cF (j : ℕ) : Continuous (F j) := (((moment_continuous (j+1)).comp cv).pow 2).div_const _
  have bounds (j : ℕ) (x : Law) (hx : x ∈ S) : ‖F j x‖ ≤ C*(1/d j^2) := by
    let m := moment (ν x) (j+1)
    have hw := finiteInverse_productLaw (k-1) (by omega) x hx.1
    have hν := complement_inverse rate (w x) hw
    have hd : 0 < d j := by dsimp [d]; positivity
    have h₀ : 0 ≤ m := moment_nonneg _ _
    have h₁ : m ≤ 1 := by apply (moment_antitone (ν x) (Nat.zero_le (j+1))).trans; simp [moment]
    have upper : m ≤ C/d j := by
      apply (le_div_iff₀ hd).mpr
      rw [mul_comm]
      apply (order_mul_moment_le_inverse (ν x) hν.1 (j+1)).trans
      rw [show inverseMoment (ν x) = _ from hν.2]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ((inverse_productLaw_le (k-1) (by omega) x hx.1).trans hx.2) _) rate.coe_nonneg)
    change ‖m^2/d j‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
    calc m^2/d j ≤ (C/d j)/d j := div_le_div_of_nonneg_right ((by simpa only [pow_one] using pow_le_pow_of_le_one h₀ h₁ (by norm_num : 1 ≤ 2) : m^2 ≤ m).trans upper) hd.le
         _ = _ := by ring
  have summ : Summable (fun j => C*(1/d j^2)) := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have series := continuousOn_tsum (fun j => (cF j).continuousOn) summ bounds
  have site : ContinuousOn (fun x => poissonSite rate (w x)) S := by
    apply series.congr
    intro x hx
    exact (site_series rate (w x) (finiteInverse_productLaw _ _ x hx.1)).tsum_eq.symm
  change ContinuousOn (fun x => poissonSite rate (w x)-(((k-1:ℕ):ℝ)*(α:ℝ))*clauseSlope k (by omega) x) S
  exact site.sub (continuousOn_const.mul (clauseSlope_continuousOn k (by omega) M))

set_option maxHeartbeats 1000000 in
/-- Variational consequences on a single common panel. Strict ascent and
fixed-input strict convexity are the two variational inputs. Both refer
to the actual functional. All differentiation of the selected score,
including the one-sided version at panel endpoints, follows here. -/
theorem selected_variational_panel (k : ℕ) (hk : 2 < k) (S : Set ℝ) (cS : Convex ℝ S)
    (pos : ∀ t ∈ S, 0 < t) (K : Set Law) (compact : IsCompact K) (M : ℝ)
    (cap : ∀ x ∈ K, finiteInverse x ∧ inverseMoment x ≤ M) (η : ℝ → Law)
    (member : ∀ t ∈ S, η t ∈ K)
    (invariant : ∀ t ∈ S, MapsTo (update k hk t.toNNReal) K K)
    (fixed : ∀ t ∈ S, update k hk t.toNNReal (η t) = η t)
    (unique : ∀ t ∈ S, ∀ x ∈ K, update k hk t.toNNReal x=x → x=η t)
    (ascent : ∀ t ∈ S, ∀ x ∈ K, update k hk t.toNNReal x ≠ x →
      score k hk t.toNNReal x < score k hk t.toNNReal (update k hk t.toNNReal x))
    (conv : ∀ x ∈ K, StrictConvexOn ℝ S (fun v : ℝ => score k hk v.toNNReal x)) :
    StrictConvexOn ℝ S (selectedScore k hk η) ∧
      ∀ t ∈ S, HasDerivWithinAt (selectedScore k hk η) (clauseSlope k (by omega) (η t)) S t := by
  have cont := selected_continuous_on_panel k hk S K compact η member fixed unique
  have maximum (u : ℝ) (hu : u ∈ S) (v : ℝ) (hv : v ∈ S) : score k hk v.toNNReal (η u) ≤ selectedScore k hk η v := by
    exact selected_maximizes_of_ascent k hk v.toNNReal K compact (η v) (member v hv) (invariant v hv) (unique v hv)
      ((score_continuous_on_cap k hk v.toNNReal M).mono (fun x hx => cap x hx)) (ascent v hv) (η u) (member u hu)
  refine ⟨selected_strictConvexOn k hk S cS η (fun u hu => conv _ (member u hu)) maximum,?_⟩
  apply selected_derivative_on_panel k hk S η M cont (fun u hu => cap _ (member u hu)) maximum
  intro u hu v hv
  exact tangent_of_convex (conv _ (member u hu)).convexOn hu hv
    (fixed_input_derivative k hk (η u) (cap _ (member u hu)).1 u (pos u hu) (fixed u hu)).hasDerivWithinAt

end SurveyPropagation
