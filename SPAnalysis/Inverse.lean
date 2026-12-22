module
public import SPAnalysis.Compound
import all SPAnalysis.Compound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators NNReal

namespace SurveyPropagation

theorem hasSum_moments (x : Law) (hi : finiteInverse x) : HasSum (moment x) (inverseMoment x) := by
  let F (n : ℕ) (r : Message) := ∑ h ∈ Finset.range n, (r:ℝ)^h
  have fi (n : ℕ) : Integrable (F n) (x : Measure Message) :=
    integrable_finset_sum _ (fun h _ => integrable_monomial x h)
  have hb (n : ℕ) (r : Message) : ‖F n r‖ ≤ (1-(r:ℝ))⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun h _ => pow_nonneg r.2.1 h))]
    rw [← one_div, le_div_iff₀ (sub_pos.mpr r.2.2), geom_sum_mul_neg]
    linarith [pow_nonneg r.2.1 n]
  have h := tendsto_integral_of_dominated_convergence (fun r : Message => (1-(r:ℝ))⁻¹)
    (fun n => (fi n).aestronglyMeasurable) hi (fun n => ae_of_all _ (hb n))
    (ae_of_all _ (fun r => (hasSum_geometric_of_lt_one r.2.1 r.2.2).tendsto_sum_nat))
  have hN (n : ℕ) : ∫ r, F n r ∂(x : Measure Message) = ∑ h ∈ Finset.range n, moment x h :=
    integral_finset_sum _ (fun i _ => integrable_monomial x i)
  change Tendsto (fun n => ∫ r, F n r ∂(x : Measure Message)) atTop (𝓝 (inverseMoment x)) at h
  simp_rw [hN] at h
  have hs := summable_of_sum_range_le (fun n => show 0 ≤ moment x n from integral_nonneg
    (fun r => pow_nonneg r.2.1 n)) (moment_head_le_inverse x hi)
  rw [← tendsto_nhds_unique hs.hasSum.tendsto_sum_nat h]
  exact hs.hasSum

theorem finiteInverse_productLaw (n : ℕ) (hn : 0 < n) (x : Law) (hi : finiteInverse x) :
    finiteInverse (productLaw n hn x) := by
  let j : Fin n := ⟨0, hn⟩
  change Integrable _ (Measure.map (leafProduct hn) (iid n x : Measure (Fin n → Message)))
  have hg : Measurable (fun r : Message => (1-(r:ℝ))⁻¹) := by fun_prop
  rw [integrable_map_measure hg.aestronglyMeasurable (measurable_leafProduct hn).aemeasurable]
  have h := (measurePreserving_eval (μ := fun _ : Fin n => (x : Measure Message)) j).integrable_comp_of_integrable hi
  apply h.mono' (hg.comp (measurable_leafProduct hn)).aestronglyMeasurable
  apply ae_of_all
  intro a
  change ‖(1-(leafProduct hn a : ℝ))⁻¹‖ ≤ (1-(a j:ℝ))⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr (leafProduct hn a).2.2).le)]
  apply inv_anti₀ (sub_pos.mpr (a j).2.2)
  apply sub_le_sub_left
  have hprod := Finset.prod_le_one₀ (s := Finset.univ.erase j) (f := fun i => (a i : ℝ))
    (fun i _ => (a i).2.1) (fun i _ => (a i).2.2.le)
  change (∏ i, (a i:ℝ)) ≤ (a j:ℝ)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (a j).2.1

theorem warning_tail (n : ℕ) (hn : 0 < n) (x : Law) (hi : finiteInverse x) :
    HasSum (fun j : ℕ => (moment x (j+2))^n)
      (inverseMoment (productLaw n hn x)-1-moment (productLaw n hn x) 1) := by
  let w := productLaw n hn x
  have hw := hasSum_moments w (finiteInverse_productLaw n hn x hi)
  have h := (hasSum_nat_add_iff' 2).mpr hw
  have one : moment w 0 = 1 := by simp [moment]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one] at h
  convert h using 1
  · ext j
    exact (productLaw_moment n hn x (j+2)).symm
  · ring

/-- Exact inverse-moment recursion for the actual SP update and finiteness
at its output. The two Poisson fields in this identity are independent. -/
theorem inverse_update (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (hi : finiteInverse x) :
    finiteInverse (update k hk α x) ∧
    inverseMoment (update k hk α x) = 1 +
      Real.exp ((countRate k α : ℝ)*(∑' j : ℕ, (moment x (j+2))^(k-1))) -
      Real.exp (-(countRate k α : ℝ)*(moment x 1)^(k-1)) := by
  let w := productLaw (k-1) (by omega) x
  let rate := countRate k α
  let ν := signLaw rate w
  let A (a : Factor) := (a:ℝ)
  let B (b : Factor) := (b:ℝ)⁻¹-1
  have hA : Integrable A (ν : Measure Factor) := by
    apply (integrable_const (μ := (ν : Measure Factor)) (1:ℝ)).mono' (measurable_subtype_coe.aestronglyMeasurable)
    exact ae_of_all _ fun a => by rw [Real.norm_eq_abs,abs_of_pos a.2.1]; exact a.2.2
  have hb := sign_inverse rate w (finiteInverse_productLaw (k-1) (by omega) x hi)
  have hB : Integrable B (ν : Measure Factor) := hb.1.sub (integrable_const 1)
  have hAB := hA.mul_prod hB
  have hm := measurable_root.aemeasurable (μ := (ν : Measure Factor).prod (ν : Measure Factor))
  have hgi : Measurable (fun r : Message => (1-(r:ℝ))⁻¹) := by fun_prop
  have iden (ab : Factor × Factor) : (1-(root ab.1 ab.2:ℝ))⁻¹ = 1+A ab.1*B ab.2 := inverse_root _ _
  constructor
  · change Integrable _ (Measure.map _ ((ν : Measure Factor).prod (ν : Measure Factor)))
    rw [integrable_map_measure hgi.aestronglyMeasurable hm]
    exact ((integrable_const 1).add hAB).congr (ae_of_all _ fun ab => (iden ab).symm)
  · change (∫ r : Message, (1-(r:ℝ))⁻¹ ∂(Measure.map _ ((ν : Measure Factor).prod (ν : Measure Factor)))) = _
    rw [integral_map hm hgi.aestronglyMeasurable]
    simp_rw [iden]
    rw [integral_add (integrable_const 1) hAB, integral_const, integral_prod_mul]
    change _ + (∫ a : Factor, (a:ℝ) ∂(signLaw rate w : Measure Factor)) *
      (∫ b : Factor, (b:ℝ)⁻¹-1 ∂(signLaw rate w : Measure Factor)) = _
    rw [sign_mean, integral_sub hb.1 (integrable_const 1), hb.2, integral_const]
    simp only [measureReal_univ_eq_one, one_smul]
    rw [(warning_tail (k-1) (by omega) x hi).tsum_eq]
    change 1+Real.exp (-(rate:ℝ)*moment w 1)*(Real.exp ((rate:ℝ)*(inverseMoment w-1))-1) =
      1+Real.exp ((rate:ℝ)*(inverseMoment w-1-moment w 1)) -
        Real.exp (-(rate:ℝ)*(moment x 1)^(k-1))
    rw [← productLaw_moment (k-1) (by omega) x 1, mul_sub, ← Real.exp_add, mul_one]
    change 1+(_-Real.exp (-(rate:ℝ)*moment w 1)) = _
    rw [show -(rate:ℝ)*moment w 1+(rate:ℝ)*(inverseMoment w-1) =
      (rate:ℝ)*(inverseMoment w-1-moment w 1) by ring]
    ring

theorem finiteInverse_ordinary (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (n : ℕ) :
    finiteInverse (ordinary k hk α n) := by
  induction n with
  | zero =>
    change Integrable (fun r : Message => (1-(r:ℝ))⁻¹) (Measure.dirac half)
    exact integrable_dirac (by simp)
  | succ n ih =>
    rw [ordinary, Function.iterate_succ_apply'] 
    exact (inverse_update k hk α _ ih).1

end SurveyPropagation
