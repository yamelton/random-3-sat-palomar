module
public import SPAnalysis.Inverse
import all SPAnalysis.Inverse
public import SPAnalysis.Limits
import all SPAnalysis.Limits
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators NNReal

namespace SurveyPropagation

theorem logCost_nonneg (r : Message) : 0 ≤ logCost r :=
  neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr r.2.2).le (sub_le_self _ r.2.1))

theorem logCost_le_inverse (r : Message) : logCost r ≤ (1-(r:ℝ))⁻¹ := by
  unfold logCost
  rw [← Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr r.2.2))]

theorem admissible_of_finiteInverse (x : Law) (hi : finiteInverse x) :
    Integrable logCost (x : Measure Message) := by
  have h : Measurable logCost := by unfold logCost; fun_prop
  apply hi.mono' h.aestronglyMeasurable
  exact ae_of_all _ fun r => by rw [Real.norm_eq_abs, abs_of_nonneg (logCost_nonneg _)]; exact logCost_le_inverse _

/-- Integrable Taylor expansion for a warning under its actual probability law. -/
theorem hasSum_logCost (x : Law) (hi : finiteInverse x) :
    HasSum (fun j : ℕ => moment x (j+1)/(j+1:ℕ)) (∫ r, logCost r ∂(x : Measure Message)) := by
  let F (n : ℕ) (r : Message) := (r:ℝ)^(n+1) / ((n+1:ℕ):ℝ)
  have hInt (n : ℕ) : Integrable (F n) (x : Measure Message) := (integrable_monomial x (n+1)).div_const _
  have hpos (n : ℕ) (r : Message) : 0 ≤ F n r := div_nonneg (pow_nonneg r.2.1 _) (by positivity)
  have e (n : ℕ) : ∫ r, ‖F n r‖ ∂(x : Measure Message) = moment x (n+1)/((n+1:ℕ):ℝ) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _ _)]
    exact integral_div _ _
  have nonneg (n : ℕ) : 0 ≤ moment x (n+1)/((n+1:ℕ):ℝ) := div_nonneg (moment_nonneg _ _) (by positivity)
  have denom (n : ℕ) : moment x (n+1)/((n+1:ℕ):ℝ) ≤ moment x (n+1) := by
    apply div_le_self (moment_nonneg _ _)
    exact_mod_cast Nat.succ_pos n
  have hs := Summable.of_nonneg_of_le nonneg denom ((summable_nat_add_iff 1).mpr (hasSum_moments x hi).summable)
  have hc := hasSum_integral_of_summable_integral_norm hInt (show Summable (fun n => ∫ r, ‖F n r‖ ∂(x : Measure Message)) by simpa only [e] using hs)
  have ev (r : Message) : (∑' n, F n r) = logCost r := by
    simpa [F,logCost] using (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |(r:ℝ)|<1 from (abs_of_nonneg r.2.1).trans_lt r.2.2)).tsum_eq
  simp_rw [ev] at hc
  exact hc.congr_fun (fun n => (integral_div _ _).symm)

/-- The series occurring in the selected derivative is the true expected
clause cost of k independent SP messages, and is summable. -/
theorem clause_series (k : ℕ) (hk : 0 < k) (x : Law) (hi : finiteInverse x) :
    HasSum (slopeTerm k x) (∫ r, logCost r ∂(productLaw k hk x : Measure Message)) := by
  have h := hasSum_logCost _ (finiteInverse_productLaw k hk x hi)
  simpa only [slopeTerm, productLaw_moment] using h

def insert (a : Factor) (p : Message) : Factor :=
  ⟨(a:ℝ)*(1-(p:ℝ)), mul_pos a.2.1 (sub_pos.mpr p.2.2),
    mul_le_one₀ a.2.2 (sub_pos.mpr p.2.2).le (sub_le_self _ p.2.1)⟩

def siteCost (a b : Factor) : ℝ := -Real.log (normalizer a b)

theorem normalizer_insert (a b : Factor) (p : Message) :
    normalizer (insert a p) b = normalizer a b*(1-(p:ℝ)*(root a b:ℝ)) := by
  change normalizer (insert a p) b = normalizer a b*(1-(p:ℝ)*((a:ℝ)*(1-(b:ℝ))/normalizer a b))
  field_simp [(normalizer_pos a b).ne']
  simp [normalizer,insert]
  ring

def scaled (p r : Message) : Message :=
  ⟨(p:ℝ)*(r:ℝ),mul_nonneg p.2.1 r.2.1,
    (mul_le_of_le_one_right p.2.1 r.2.2.le).trans_lt p.2.2⟩

theorem site_increment (a b : Factor) (p : Message) :
    siteCost (insert a p) b-siteCost a b = logCost (scaled p (root a b)) := by
  simp only [siteCost,normalizer_insert,logCost,scaled]
  have hpos : 0 < 1-(p:ℝ)*(root a b:ℝ) := sub_pos.mpr (scaled p (root a b)).2.2
  rw [Real.log_mul (normalizer_pos a b).ne' hpos.ne']
  ring

/-- Expected change in the site cost from one prescribed warning.
The coefficient of p^h is the actual output moment divided by h. -/
theorem expected_insertion (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (p : Message) :
    HasSum (fun j : ℕ => (p:ℝ)^(j+1)*moment (update k hk α x) (j+1)/(j+1:ℕ))
      (∫ ab, (siteCost (insert ab.1 p) ab.2 - siteCost ab.1 ab.2) ∂(fields k hk α x : Measure (Factor × Factor))) := by
  let d := update k hk α x
  let F (n : ℕ) (r : Message) := ((p:ℝ)*(r:ℝ))^(n+1)/((n+1:ℕ):ℝ)
  have point (n : ℕ) (r : Message) : F n r = (p:ℝ)^(n+1)*(r:ℝ)^(n+1)/((n+1:ℕ):ℝ) := by simp [F,mul_pow]
  have hInt (n : ℕ) : Integrable (F n) (d : Measure Message) := by
    simp_rw [show F n = _ from funext (point n)]
    exact ((integrable_monomial _ _).const_mul _).div_const _
  have val (n : ℕ) : ∫ r, F n r ∂(d : Measure Message) = (p:ℝ)^(n+1)*moment d (n+1)/((n+1:ℕ):ℝ) := by
    simp_rw [point]
    rw [integral_div, integral_const_mul]
    rfl
  have fn (n : ℕ) (r : Message) : 0 ≤ F n r := div_nonneg (pow_nonneg (mul_nonneg p.2.1 r.2.1) _) (by positivity)
  have hb (n : ℕ) (r : Message) : F n r ≤ (p:ℝ)^(n+1) := by
    rw [point]
    apply (div_le_self _ (by exact_mod_cast Nat.succ_pos n)).trans
    · exact mul_le_of_le_one_right (pow_nonneg p.2.1 _) (pow_le_one₀ r.2.1 r.2.2.le)
    · exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg r.2.1 _)
  have hn : Summable (fun n => ∫ r, ‖F n r‖ ∂(d : Measure Message)) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun n => (p:ℝ)^(n+1))
    · intro n
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
        integral_mono (hInt n).norm (integrable_const ((p:ℝ)^(n+1))) (fun r => by simpa [Real.norm_eq_abs,abs_of_nonneg (fn n r)] using hb n r)
    · exact (summable_nat_add_iff 1).mpr (hasSum_geometric_of_lt_one p.2.1 p.2.2).summable
  have h := hasSum_integral_of_summable_integral_norm hInt hn
  have sum (r : Message) : (∑' n, F n r) = logCost (scaled p r) := by
    simpa [F,logCost,scaled] using (Real.hasSum_pow_div_log_of_abs_lt_one
      ((abs_of_nonneg (scaled p r).2.1).trans_lt (scaled p r).2.2)).tsum_eq
  simp_rw [sum,val] at h
  have hm : Measurable (fun r => logCost (scaled p r)) := by unfold logCost scaled; fun_prop
  change HasSum _ (∫ ab, _ ∂(fields k hk α x : Measure (Factor × Factor)))
  simp_rw [site_increment]
  unfold d update at h
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_root.aemeasurable hm.aestronglyMeasurable] at h
  exact h

theorem unique_zero_of_inverse_cap (k : ℕ) (hk : 2 < k) (η : ℝ → Law)
    {a l r b : ℝ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    (hc : ContinuousOn (selectedScore k hk η) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (selectedScore k hk η)
      (∫ p, logCost p ∂(productLaw k (by omega) (η t) : Measure Message)) t)
    (hi : ∀ t ∈ Ioo a b, finiteInverse (η t)) (hm : ∀ t ∈ Ioo a b, 0 < moment (η t) 1)
    (hl : selectedScore k hk η l < 0) (hr : 0 < selectedScore k hk η r) :
    ∃ z ∈ Ioo l r, selectedScore k hk η z = 0 ∧
      ∀ t ∈ Icc a b, selectedScore k hk η t = 0 → t = z := by
  apply unique_zero_from_derivative k hk η hal hlr hrb hc _ _ hm hl hr
  · intro t ht
    rw [(clause_series k (by omega) (η t) (hi t ht)).tsum_eq]
    exact hd t ht
  · intro t ht
    exact (clause_series k (by omega) (η t) (hi t ht)).summable

end SurveyPropagation
