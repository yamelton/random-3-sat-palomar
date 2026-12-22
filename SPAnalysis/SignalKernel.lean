module
public import SPAnalysis.GramOrder
import all SPAnalysis.GramOrder
public import SPAnalysis.CoordinateProbes
import all SPAnalysis.CoordinateProbes
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators

namespace SurveyPropagation.Fourier

theorem origin_expansion (p y : Message) :
    HasSum (fun j : ℕ => 2*((p:ℝ)^(j+1)*(y:ℝ)^(j+1))/((j:ℝ)+1)) (originValue p y) := by
  have lo : 0 ≤ (p:ℝ)*(y:ℝ) := mul_nonneg p.2.1 y.2.1
  have hi : (p:ℝ)*(y:ℝ) < 1 := (mul_le_of_le_one_right p.2.1 y.2.2.le).trans_lt p.2.2
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg lo).trans_lt hi)).mul_left 2
  convert h using 1
  · funext j; rw [mul_pow]; ring
  · unfold originValue; ring

theorem cross_signal {N M : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (Q : Fin M → Message) (d : Fin M → ℝ) :
    HasSum (fun j : ℕ => 2*(signal P c (j+1)*signal Q d (j+1))/((j:ℝ)+1))
      (∑ i, ∑ l, (c i*d l)*originValue (P i) (Q l)) := by
  apply (hasSum_sum (s := Finset.univ) (fun i _ => hasSum_sum (s := Finset.univ)
    (fun l _ => (origin_expansion (P i) (Q l)).mul_left (c i*d l)))).congr_fun
  intro j
  simp only [signal,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem origin_signal {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) :
    HasSum (fun j : ℕ => 2*(signal P c (j+1))^2/((j:ℝ)+1)) (kernelForm originValue P c) := by
  simpa only [sq,kernelForm] using cross_signal P c P c

theorem signal_form_order {N : ℕ} (ρ : ℝ≥0) (w : Law) (P : Fin N → Message) (c : Fin N → ℝ) :
    0 ≤ kernelForm (kernelValue ρ w) P c ∧ kernelForm (kernelValue ρ w) P c ≤
      ∑' j : ℕ, 2*(signal P c (j+1))^2/((j:ℝ)+1) := by
  rw [(origin_signal P c).tsum_eq]; exact kernel_order ρ w P c

end SurveyPropagation.Fourier
