module
public import ThreeSat.Limits.Signs
import all ThreeSat.Limits.Signs
@[expose] public section


/-! Poisson weights conditioned to be at most a given cutoff.
A bias by the degree removes exactly one level of the cutoff. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Degree


def sumExp (t : ℝ) (n : ℕ) := ∑ d ∈ range (n+1), t^d/(d.factorial:ℝ)

variable {t : ℝ} (h : 0 < t)
include h

theorem positive (n : ℕ) : 0 < sumExp t n :=
  sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))

def count (n : ℕ) := Law.weighted (range (n+1))
  (fun d => t^d/(d.factorial:ℝ)/sumExp t n)
  (fun _ => div_nonneg (by positivity) (positive h n).le)
  (by rw [← sum_div]; exact div_self (positive h n).ne')

omit h in
def slope (t : ℝ) (n : ℕ) := t * sumExp t n / sumExp t (n+1)

theorem slope_pos (n : ℕ) : 0 < slope t n :=
  div_pos (mul_pos h (positive h n)) (positive h (n+1))

theorem slope_le (n : ℕ) : slope t n ≤ t := by
  refine (div_le_iff₀ (positive h (n+1))).mpr (mul_le_mul_of_nonneg_left ?_ h.le)
  unfold sumExp
  rw [sum_range_succ _ (n+1)]
  exact le_add_of_nonneg_right (by positivity)

theorem count_atom (n d : ℕ) :
    (count h n).atom d = if d < n+1 then t^d/(d.factorial:ℝ)/sumExp t n else 0 := by
  simp [count,Law.weighted,Law.atom,Law.mass,ind]

theorem bias (n : ℕ) (f : ℕ → ℝ) :
    (count h (n+1)).E (fun d => d * f (d-1)) = slope t n * (count h n).E f := by
  unfold count Law.weighted
  dsimp only
  rw [sum_range_succ' _ (n+1),mul_sum,Nat.cast_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro d _
  rw [Nat.add_sub_cancel,Nat.factorial_succ,pow_succ,Nat.cast_mul,slope]
  have hf := positive h n
  have hg := positive h (n+1)
  field_simp

theorem average (n : ℕ) :
    (count h (n+1)).E Nat.cast = slope t n := by
  simpa only [Law.E_const,mul_one] using bias h n (fun _ => 1)

theorem pgf (n : ℕ) (a : ℝ) :
    (count h n).E (fun d => a^d) = sumExp (t*a) n / sumExp t n := by
  unfold count Law.weighted
  dsimp only
  conv_rhs => lhs; unfold sumExp
  rw [sum_div]
  exact sum_congr rfl fun d _ => by rw [mul_pow]; ring

omit h in
theorem shift (k : ℕ) : Tendsto (fun n : ℕ => n+k) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id

omit h in
theorem exponential (x : ℝ) : Tendsto (sumExp x) atTop (𝓝 (exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat.comp (shift 1)

omit h in
theorem tends : Tendsto (slope t) atTop (𝓝 t) := by
  simpa only [mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] using
    ((exponential t).const_mul t).div ((exponential t).comp (shift 1)) (Real.exp_pos _).ne'

theorem generating (x : ℝ) : Tendsto (fun n => (count h n).E (fun d => x^d))
    atTop (𝓝 (exp (t*(x-1)))) := by
  simp_rw [pgf]
  rw [mul_sub,mul_one,exp_sub]
  exact (exponential _).div (exponential _) (Real.exp_pos _).ne'

theorem moving {u : ℕ → ℝ} {a : ℝ} (hu : ∀ n, Valid (u n))
    (ha : Tendsto u atTop (𝓝 a)) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (count h (m n)).E (fun d => (u n)^d)) atTop (𝓝 (exp (t*(a-1)))) := by
  have hw : Valid a :=
    ⟨ge_of_tendsto' ha fun n => (hu n).1,le_of_tendsto' ha fun n => (hu n).2⟩
  have hv : Vanishes (fun n => t * |u n-a|) := by
    simpa using ((ha.sub_const a).abs.const_mul t)
  refine Limits.near ((generating h a).comp hm) hv fun n => ?_
  simp only [Function.comp_apply,← Law.E_sub]
  refine (Law.E_abs _ _).trans ((Law.E_mono _ fun d => pow_lip (hu n) hw d).trans ?_)
  rw [Law.E_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  cases m n with
  | zero => simpa [count,Law.weighted] using h.le
  | succ k => rw [average]; exact slope_le h k

theorem signs {u v : ℕ → ℝ} {a b : ℝ} (hu : ∀ n, Valid (u n)) (hv : ∀ n, Valid (v n))
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto v atTop (𝓝 b))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (count h (m n)).E (fun d => ((u n+v n)/2)^d))
      atTop (𝓝 (signLimit (t/2) a b)) := by
  rw [signLimit,← Real.exp_add,show t/2*(a-1)+t/2*(b-1) = t*((a+b)/2-1) by ring]
  exact moving h (fun n => ⟨by linarith only [(hu n).1,(hv n).1],
    by linarith only [(hu n).2,(hv n).2]⟩) ((ha.add hb).div_const 2) hm

end ThreeSat.Degree

