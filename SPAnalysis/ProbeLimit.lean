module
public import SPAnalysis.CoordinateProbes
import all SPAnalysis.CoordinateProbes
public import SPAnalysis.Binomial
import all SPAnalysis.Binomial
public import SPAnalysis.DoubleSite
import all SPAnalysis.DoubleSite
@[expose] public section


noncomputable section
open MeasureTheory Set Filter Complex
open scoped NNReal Topology BigOperators

namespace SurveyPropagation.Fourier

def probeValue (r : ℕ) (t : Message) (F : Message → ℝ) : ℝ :=
  ∑ i : Fin (r+1), probeCoef r t i*F (probeSite t i)

def radius (n : ℕ) : Message :=
  ⟨(1/2:ℝ)^(n+1),by positivity,pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

theorem radius_pos (n : ℕ) : 0 < (radius n:ℝ) := by dsimp [radius]; positivity
theorem radius_half (n : ℕ) : (radius n:ℝ) ≤ 1/2 := by
  simpa only [pow_one] using! pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by omega : 1 ≤ n+1)

theorem radius_zero : Tendsto (fun n => (radius n:ℝ)) atTop (𝓝 (0:ℝ)) := by
  simpa [radius,pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (1/2:ℝ)

theorem sample_estimate (r : ℕ) (t : Message) (ht : 0 < (t:ℝ)) (up : (t:ℝ) ≤ 1/2)
    {F : Message → ℝ} {B : ℕ → ℝ} {M : ℝ} (cap : ∀ j, |B j| ≤ M)
    (hs : ∀ p : Message, HasSum (fun j => B j*(p:ℝ)^(j+1)) (F p)) :
    |probeValue r t F-B r| ≤ (2*M*(leading r)⁻¹)*(t:ℝ) := by
  let c := probeCoef r t
  let P (i : Fin (r+1)) := probeSite t i
  let A (j : ℕ) := B j*signal P c (j+1)
  have m0 := (abs_nonneg (B 0)).trans (cap 0)
  have exactSum : HasSum A (probeValue r t F) := by
    apply (hasSum_sum (s := Finset.univ) (fun i _ => (hs (P i)).mul_left (c i))).congr_fun
    intro j; dsimp [A,signal]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have split := exactSum.summable.sum_add_tsum_nat_add (r+1)
  have low : ∑ j ∈ Finset.range r, A j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj; have ji := Finset.mem_range.mp hj
    rw [show A j=B j*signal P c (j+1) from rfl,probe_low r t (by omega) (by omega),mul_zero]
  have head : A r=B r := by dsimp only [A]; rw [probe_target r t ht,mul_one]
  rw [Finset.sum_range_succ,low,zero_add,head,exactSum.tsum_eq] at split
  have tail (j : ℕ) : |A (j+(r+1))| ≤ (M*(leading r)⁻¹*(t:ℝ))*(t:ℝ)^j := by
    dsimp only [A]; rw [abs_mul,show j+(r+1)+1=r+1+(j+1) by omega]
    have h := mul_le_mul (cap (j+(r+1))) (probe_tail r t ht (j+1)) (abs_nonneg _) m0
    exact h.trans_eq (by rw [pow_succ]; ring)
  have geo := hasSum_geometric_of_lt_one ht.le t.2.2
  have st := (summable_nat_add_iff (r+1)).mpr exactSum.summable
  have upper := st.abs.tsum_le_tsum tail (geo.summable.mul_left _)
  rw [tsum_mul_left,geo.tsum_eq] at upper
  have norm := norm_tsum_le_tsum_norm (f := fun j : ℕ => A (j+(r+1))) (by simpa only [Real.norm_eq_abs] using st.abs)
  simp only [Real.norm_eq_abs] at norm
  have inv : (1-(t:ℝ))⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr t.2.2)).mpr (by linarith only [up])
  have l0 := (leading_pos r).le
  have a := mul_le_mul_of_nonneg_left inv (mul_nonneg (mul_nonneg m0 (inv_nonneg.mpr l0)) ht.le)
  rw [←split,add_sub_cancel_left]
  exact (norm.trans upper).trans (a.trans_eq (by ring))

theorem sample_limit (r : ℕ) {F : Message → ℝ} {B : ℕ → ℝ} {M : ℝ} (cap : ∀ j, |B j| ≤ M)
    (hs : ∀ p : Message, HasSum (fun j => B j*(p:ℝ)^(j+1)) (F p)) :
    Tendsto (fun n => probeValue r (radius n) F) atTop (𝓝 (B r)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := radius_zero.const_mul (2*M*(leading r)⁻¹)
  rw [mul_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => sample_estimate r _ (radius_pos n) (radius_half n) cap hs) h

private theorem coeff_bound (n : ℕ) (t : ℝ) : ∃ C : ℝ, ∀ j : ℕ, |(coefficient (node n t) (j+1)).re| ≤ C := by
  obtain ⟨H,hH⟩ := exists_nat_ge (((n:ℝ)/2)^2+t^2)
  let C := ∑ j ∈ Finset.range (H+1), ‖coefficient (node n t) j‖
  have head (j : ℕ) (hj : j ≤ H) : ‖coefficient (node n t) j‖ ≤ C :=
    Finset.single_le_sum (fun i _ => norm_nonneg (coefficient (node n t) i)) (Finset.mem_range.mpr (by omega))
  have ph : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  have bound : ((n:ℝ)/2)^2+t^2 ≤ 2*H*((n:ℝ)/2+1)+1 := by nlinarith only [hH,ph,mul_nonneg ph (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨C,fun j => (Complex.abs_re_le_norm _).trans ?_⟩
  rcases le_total (j+1) H with low|high
  · exact head _ low
  · exact (coefficient_tail high bound).trans (head H le_rfl)

theorem feature_limit (r n : ℕ) (t : ℝ) :
    Tendsto (fun j => probeValue r (radius j) (feature n t)) atTop (𝓝 (coefficient (node n t) (r+1)).re) := by
  obtain ⟨C,hC⟩ := coeff_bound n t
  apply sample_limit r hC
  intro p
  have hs := Complex.reCLM.hasSum (binomial_mark (node n t) p)
  have term (j : ℕ) : Complex.reCLM (coefficient (node n t) j*(p:ℂ)^j) =
      (coefficient (node n t) j).re*(p:ℝ)^j := by
    simp only [Complex.reCLM_apply,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  simp only [term,Complex.reCLM_apply] at hs
  have tail := (hasSum_nat_add_iff' 1).mpr hs
  simpa only [Finset.sum_range_one,coefficient,pow_zero,mul_one,Complex.one_re,feature] using tail

end SurveyPropagation.Fourier
