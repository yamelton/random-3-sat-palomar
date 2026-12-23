module
public import Unified.QuotientFirstZero
import all Unified.QuotientFirstZero
public import Unified.SpectralKernel
import all Unified.SpectralKernel
@[expose] public section


/-! A fresh request in one sign. An arbitrary literal law is independent of the
request intensity. The insertion series has the exact physical weighting. -/
noncomputable section
namespace Unified.Quotient
open Set Filter Topology MeasureTheory
open scoped unitInterval
open Stationarity.PoissonMix

def pair (z : I × I) : I := ⟨(z.1 : ℝ) * (z.2 : ℝ),
  mul_nonneg z.1.2.1 z.2.2.1, mul_le_one₀ z.1.2.2 z.2.2.1 z.2.2.2⟩
def inserted (y : Literal) (u : Intensity) : ℝ :=
  ∫ z, L (pair z) ∂y.val.prod u.val

def Eterm (y : Literal) (u : Intensity) (n : ℕ) :=
  moments y.val n * moments u.val n / den n

theorem inserted_expansion (y : Literal) (u : Intensity) :
    HasSum (Eterm y u) (inserted y u) ∧ inserted y u ≤ ∫ p, L p ∂u.val := by
  let μ := y.val.prod u.val
  have hp : Measurable pair := by unfold pair; fun_prop
  have hL : Measurable L := ((measurable_const.sub measurable_subtype_coe).log).neg
  have h : ∀ᵐ z ∂μ, ((z : I × I).2 : ℝ) < 1 :=
    Measure.quasiMeasurePreserving_snd.ae u.property.2.2.1
  have hb (z : I × I) : (pair z : ℝ) ≤ (z.2 : ℝ) :=
    mul_le_of_le_one_left z.2.2.1 z.1.2.2
  have ha : ∀ᵐ x : I ∂μ.map pair, (x : ℝ) < 1 := by
    rw [ae_map_iff hp.aemeasurable (measurableSet_lt measurable_subtype_coe measurable_const)]
    exact h.mono fun z hz => lt_of_le_of_lt (hb z) hz
  have hi : Integrable (fun z : I × I => L z.2) μ := by
    simpa only [one_mul] using
      (integrable_const (μ := y.val) (1:ℝ)).mul_prod u.property.2.2.2
  have hbound : ∀ᵐ z : I × I ∂μ, ‖L (pair z)‖ ≤ L z.2 := by
    refine h.mono fun z hz => ?_
    have h₁ := sub_pos.mpr hz
    have h₂ := sub_le_sub_left (hb z) 1
    unfold L
    rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (h₁.le.trans h₂)
      (sub_le_self _ (pair z).2.1)))]
    exact neg_le_neg (Real.log_le_log h₁ h₂)
  have hc := hi.mono' (hL.comp hp).aestronglyMeasurable hbound
  have he (n : ℕ) : moments (μ.map pair) n = moments y.val n * moments u.val n := by
    erw [moments, integral_map hp.aemeasurable
      (continuous_subtype_val.pow _).aestronglyMeasurable]
    change (∫ z, ((z.1 : ℝ) * (z.2 : ℝ))^(n+1) ∂y.val.prod u.val) = _
    simp only [mul_pow]
    exact integral_prod_mul (μ := y.val) (ν := u.val) (fun a : I => (a : ℝ)^(n+1)) (fun b : I => (b : ℝ)^(n+1))
  have hs := log_moment_sum ha
    ((integrable_map_measure hL.aestronglyMeasurable hp.aemeasurable).mpr hc)
  simp_rw [he] at hs
  rw [integral_map hp.aemeasurable hL.aestronglyMeasurable] at hs
  refine ⟨hs, ?_⟩
  have ht := integral_mono_ae hc hi (hbound.mono fun z hz => (le_abs_self _).trans hz)
  unfold μ at ht
  rw [integral_fun_snd] at ht
  have h₀ : y.val.real univ = 1 := by simp
  simpa only [h₀, one_smul] using! ht

theorem inserted_nonneg (y : Literal) (u : Intensity) : 0 ≤ inserted y u := by
  rw [← (inserted_expansion y u).1.tsum_eq]
  exact tsum_nonneg fun n => div_nonneg
    (mul_nonneg (integral_nonneg (fun x => pow_nonneg x.2.1 _))
      (integral_nonneg (fun x => pow_nonneg x.2.1 _))) (den_pos _).le

/-- Average over the number of old requests. No truncation of the moment index. -/
theorem insertion_mean {q : ℝ} (hq : 0 ≤ q) (Y : ℕ → Literal) (y : Literal)
    (hy : ∀ j, HasSum (fun n => pmf q n * moments (Y n).val j) (moments y.val j))
    (u : Intensity) : HasSum (fun n => pmf q n * inserted (Y n) u) (inserted y u) := by
  have hp (n : ℕ) : 0 ≤ pmf q n := by unfold pmf; positivity
  let f (n j : ℕ) := pmf q n * Eterm (Y n) u j
  have hr (n : ℕ) : HasSum (f n) (pmf q n * inserted (Y n) u) :=
    (inserted_expansion (Y n) u).1.mul_left _
  have hc (j : ℕ) : HasSum (fun n => f n j) (Eterm y u j) := by
    simpa only [f, Eterm, mul_assoc, mul_div_assoc] using
      (hy j).mul_right (moments u.val j / den j)
  have hs : Summable (fun n => pmf q n * inserted (Y n) u) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (inserted_nonneg _ _))
      (fun n => mul_le_mul_of_nonneg_left (inserted_expansion (Y n) u).2 (hp n))
      ((pmf_sum q).summable.mul_right _)
  have hf : 0 ≤ Function.uncurry f := fun z => mul_nonneg (hp z.1)
    (div_nonneg (mul_nonneg (integral_nonneg (fun x => pow_nonneg x.2.1 _))
      (integral_nonneg (fun x => pow_nonneg x.2.1 _))) (den_pos _).le)
  have hb : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hf).mpr
    refine ⟨fun n => (hr n).summable, ?_⟩
    simpa only [Function.uncurry_apply_pair, fun n => (hr n).tsum_eq] using
      (show Summable (fun n => ∑' j, f n j) by
        simp_rw [fun n => (hr n).tsum_eq]
        exact hs)
  apply hs.hasSum_iff.mpr
  rw [← (inserted_expansion y u).1.tsum_eq]
  exact (tsum_congr fun n => (hr n).tsum_eq.symm).trans
    (hb.tsum_comm.symm.trans (tsum_congr fun j => (hc j).tsum_eq))

end Unified.Quotient
