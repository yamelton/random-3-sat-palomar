module
public import ThreeSat.Split.Criterion
import all ThreeSat.Split.Criterion
public import ThreeSat.Binomial.Shift
import all ThreeSat.Binomial.Shift
public import ThreeSat.Mesh.Tensor
import all ThreeSat.Mesh.Tensor
@[expose] public section


/-! Quadratic majorants for shifted polynomials. Integrating the
majorant only uses the norms of the unshifted columns. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

def frontBuffer (n : ℕ) (s : Front) :=
  ((n:ℝ)+1) * ∑ k ∈ range (n+1), (Info.weight n/Info.weight k)*‖front k s‖^2
def rearBuffer (m : ℕ) (t : Rear) :=
  ((m:ℝ)+1) * ∑ k ∈ range (m+1), ‖rear k t‖^2

theorem front_nn (n : ℕ) (s : Front) : 0 ≤ frontBuffer n s :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (div_nonneg (weight_pos _).le (weight_pos _).le) (sq_nonneg _))
theorem rear_nn (n : ℕ) (s : Rear) : 0 ≤ rearBuffer n s := by unfold rearBuffer; positivity

theorem front_meas (n : ℕ) : Measurable (front n) :=
  (coeff_m _).comp measurable_subtype_coe
theorem rear_meas (m : ℕ) : Measurable (rear m) :=
  (coeff_m _).comp measurable_subtype_coe

theorem frontBuffer_meas (n : ℕ) : Measurable (frontBuffer n) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.mul ((front_meas k).norm.pow_const _))
theorem rearBuffer_meas (n : ℕ) : Measurable (rearBuffer n) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
    (rear_meas k).norm.pow_const _)

theorem front_mean (F : Frame) (n : ℕ) :
    Mean F.σ (fun s => ‖front n s‖^2) (Info.weight n) := by
  have he := front_gram F n n
  rw [self_test,if_pos rfl,Complex.ofReal_inj] at he
  exact ⟨(top_rep F n).left.int,he⟩

theorem rear_mean (F : Frame) (m : ℕ) :
    Mean F.τ (fun t => ‖rear m t‖^2) 1 := by
  have he := rear_gram F m m
  rw [self_test,if_pos rfl,← Complex.ofReal_one,Complex.ofReal_inj] at he
  exact ⟨(bottom_rep F m).left.int,he⟩

theorem frontBuffer_mean (F : Frame) (n : ℕ) :
    Mean F.σ (frontBuffer n) (((n:ℝ)+1)^2 * Info.weight n) := by
  refine ((Mean.finite_sum (range (n+1)) fun k _ =>
    (front_mean F k).scale (Info.weight n/Info.weight k)).scale ((n:ℝ)+1)).congr (fun _ => rfl) ?_
  simp only [div_mul_cancel₀ _ (weight_pos _).ne',sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

theorem rearBuffer_mean (F : Frame) (m : ℕ) :
    Mean F.τ (rearBuffer m) (((m:ℝ)+1)^2) := by
  refine ((Mean.finite_sum (range (m+1)) fun k _ =>
    rear_mean F k).scale ((m:ℝ)+1)).congr (fun _ => rfl) ?_
  simp [sq]

theorem finite_square {J : Type} (S : Finset J) (a : J → ℂ) :
    ‖∑ i ∈ S, a i‖^2 ≤ (S.card:ℝ) * ∑ i ∈ S, ‖a i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖a i‖)

theorem back_shift (t : Rear) {w : ℂ} (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖coeff (t.val+w) m‖^2 ≤ rearBuffer m t := by
  rw [Binomial.shift]
  apply (finite_square _ _).trans
  rw [card_range,Nat.cast_succ,rearBuffer]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (coeff_le hw _)) _

theorem front_shift (s : Front) {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖s.val*(s.val-1)*Info.weight n*coeff (s.val+w-2) n‖^2 ≤ frontBuffer n s := by
  rw [show s.val+w-2=s.val-2+w by ring,Binomial.shift,mul_sum]
  apply (finite_square _ _).trans
  rw [card_range,Nat.cast_succ,frontBuffer]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i hi
  have he := weight_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hp := Info.weight_pos i
  have hq := Info.weight_pos n
  rw [front,coeff_factor]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hk := pow_le_one₀ (norm_nonneg _) (coeff_le hw (n-i)) (n := 2)
  calc
    _ ≤ (‖s.val‖^2*‖s.val-1‖^2)*Info.weight n^2 * ‖coeff (s.val-2) i‖^2 := by
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) hk) (by positivity)
    _ ≤ (‖s.val‖^2*‖s.val-1‖^2)*(Info.weight n*Info.weight i)* ‖coeff (s.val-2) i‖^2 := by
      gcongr; exact (sq _).le.trans (mul_le_mul_of_nonneg_left he hq.le)
    _ = _ := by field_simp
end ThreeSat.Bands
