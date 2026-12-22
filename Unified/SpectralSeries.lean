module
public import Stationarity.Conclusion
import all Stationarity.Conclusion
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section


/-! Differentiating a Poisson mixture of two laws of whole warnings.

H i j is a conditional mean with i old and j new warnings, each with a
fresh sign. The total intensity L is twice the one-sign intensity.
The recursion mixes each of the n remaining warnings independently.
Uniform bounds below are on an open neighbourhood of the closed segment.
-/

open Set MeasureTheory
noncomputable section
namespace Stationarity.PoissonMix

abbrev Table := ℕ → ℕ → ℝ

def delta (H : Table) : Table := fun i j => H i (j+1) - H (i+1) j

def mix (H : Table) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, i, j, _ => H i j
  | n+1, i, j, t => (1-t) * mix H n (i+1) j t + t * mix H n i (j+1) t

theorem mix_left (H : Table) (n i j : ℕ) : mix H n i j 0 = H (i+n) j := by
  induction n generalizing i with
  | zero => simp [mix]
  | succ n ih => simp [mix, ih, add_assoc, Nat.add_comm 1]

theorem mix_right (H : Table) (n i j : ℕ) : mix H n i j 1 = H i (j+n) := by
  induction n generalizing j with
  | zero => simp [mix]
  | succ n ih => simp [mix, ih, add_assoc, Nat.add_comm 1]

theorem mix_delta (H : Table) (n i j : ℕ) (t : ℝ) :
    mix (delta H) n i j t = mix H n i (j+1) t - mix H n (i+1) j t := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [mix, ih]; ring

theorem mix_deriv_succ (H : Table) (n i j : ℕ) (t : ℝ) :
    HasDerivAt (mix H (n+1) i j) (((n:ℝ)+1) * mix (delta H) n i j t) t := by
  induction n generalizing i j with
  | zero =>
    have h := (((hasDerivAt_id' t).const_sub 1).mul_const (H (i+1) j)).add
      ((hasDerivAt_id' t).mul_const (H i (j+1)))
    convert h using 1
    simp [mix,delta]; ring
  | succ n ih =>
    have h := (((hasDerivAt_id' t).const_sub 1).mul (ih (i+1) j)).add
      ((hasDerivAt_id' t).mul (ih i (j+1)))
    convert h using 1
    rw [← show mix H (n+1) i (j+1) t - mix H (n+1) (i+1) j t =
      mix (delta H) (n+1) i j t from (mix_delta H _ _ _ _).symm]
    have e := mix_delta H (n+1) i j t
    rw [mix] at e
    push_cast
    linarith only [e, congrArg (fun x => (n:ℝ)*x) e]

def Growth (H : Table) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, |H i j| ≤ C * 2^(i+j)

theorem Growth.of_linear {H : Table} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i j, |H i j| ≤ C * (1+(i:ℝ)+j)) : Growth H := by
  refine ⟨C,hc,fun i j => (h i j).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  have b : ∀ k : ℕ, 1 + (k:ℝ) ≤ 2^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; push_cast; linarith
  simpa [add_assoc] using b (i+j)

theorem Growth.diff {H : Table} (h : Growth H) : Growth (delta H) := by
  obtain ⟨C,hc,he⟩ := h
  refine ⟨4*C, by positivity, fun i j => (abs_sub _ _).trans
    ((add_le_add (he i (j+1)) (he (i+1) j)).trans ?_)⟩
  rw [← add_assoc, show i+1+j = i+j+1 by omega, pow_succ]
  exact le_of_eq (by ring)

theorem mix_bound {H : Table} {C : ℝ}
    (h : ∀ i j, |H i j| ≤ C * 2^(i+j))
    (n i j : ℕ) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) :
    |mix H n i j t| ≤ C * 2^(i+j) * 8^n := by
  induction n generalizing i j with
  | zero => simpa [mix] using h i j
  | succ n ih =>
    have h₀ : |1-t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have h₁ : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
    rw [mix]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul h₀ (ih (i+1) j) (abs_nonneg _) (by norm_num))
      (mul_le_mul h₁ (ih i (j+1)) (abs_nonneg _) (by norm_num))).trans ?_
    rw [show i+1+j = i+j+1 by omega, show i+(j+1) = i+j+1 by omega, pow_succ, pow_succ]
    exact le_of_eq (by ring)

def pmf (L : ℝ) (n : ℕ) := Real.exp (-L) * (L^n / (n.factorial:ℝ))
def term (L : ℝ) (H : Table) (n : ℕ) (t : ℝ) := pmf L n * mix H n 0 0 t
def mean (L : ℝ) (H : Table) (t : ℝ) := ∑' n, term L H n t

theorem term_control (L : ℝ) {H : Table} (h : Growth H) :
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ n t, t ∈ Ioo (-1:ℝ) 2 → ‖term L H n t‖ ≤ b n := by
  obtain ⟨C,_,he⟩ := h
  refine ⟨_,(Real.summable_pow_div_factorial (|L| * 8)).mul_left
    (Real.exp (-L)*C), fun n t ht => ?_⟩
  rw [term, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (mix_bound he n 0 0 t ht) (abs_nonneg _)).trans ?_
  simp only [pmf, abs_mul, abs_div, abs_pow, abs_of_pos (Real.exp_pos _),
    Nat.zero_add, pow_zero, mul_pow]
  rw [abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ _)]
  exact le_of_eq (by ring)

def dterm (L : ℝ) (H : Table) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => L * term L (delta H) n t

theorem term_deriv (L : ℝ) (H : Table) (n : ℕ) (t : ℝ) :
    HasDerivAt (term L H n) (dterm L H n t) t := by
  cases n with
  | zero => exact hasDerivAt_const t (pmf L 0 * H 0 0)
  | succ n =>
    have h := (mix_deriv_succ H n 0 0 t).const_mul (pmf L (n+1))
    convert h using 1
    simp only [dterm, term, pmf, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp

theorem mean_deriv (L : ℝ) {H : Table} (h : Growth H) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 2) :
    HasDerivAt (mean L H) (L * mean L (delta H) t) t := by
  obtain ⟨b,hb,eb⟩ := term_control L h
  obtain ⟨c,hc,ec⟩ := term_control L h.diff
  let d : ℕ → ℝ := fun n => if n = 0 then 0 else |L| * c (n-1)
  have hd : Summable d := (summable_nat_add_iff 1).mp (by
    simpa [d] using hc.mul_left |L|)
  have ed : ∀ n y, y ∈ Ioo (-1:ℝ) 2 → ‖dterm L H n y‖ ≤ d n := by
    intro n y hy
    cases n with
    | zero => simp [d,dterm]
    | succ n =>
      simp only [d,dterm, norm_mul, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa using ec n y hy) (abs_nonneg _)
  have hs : Summable (fun n => term L H n t) :=
    Summable.of_norm_bounded hb (fun n => eb n t ht)
  have hds : Summable (fun n => dterm L H n t) :=
    Summable.of_norm_bounded hd (fun n => ed n t ht)
  have D := hasDerivAt_tsum_of_isPreconnected hd isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => term_deriv L H n y) ed ht hs ht
  rw [hds.tsum_eq_zero_add] at D
  simp only [dterm, zero_add, tsum_mul_left] at D
  exact D

private theorem larger {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t ∈ Ioo (-1:ℝ) 2 :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem mean_cont (L : ℝ) {H : Table} (h : Growth H) :
    ContinuousOn (mean L H) (Icc 0 1) :=
  fun _ ht => (mean_deriv L h (larger ht)).continuousAt.continuousWithinAt

def path (L : ℝ) {H : Table} (h : Growth H) : Curve where
  value := mean L H
  slope t := L * mean L (delta H) t
  V t := L^2 * mean L (delta (delta H)) t
  continuous := mean_cont L h
  continuous' := continuousOn_const.mul (mean_cont L h.diff)
  continuous'' := continuousOn_const.mul (mean_cont L h.diff.diff)
  first _ ht := mean_deriv L h (larger (Ioo_subset_Icc_self ht))
  second _ ht := by
    rw [sq,mul_assoc]
    exact (mean_deriv L h.diff (larger (Ioo_subset_Icc_self ht))).const_mul L

end Stationarity.PoissonMix
