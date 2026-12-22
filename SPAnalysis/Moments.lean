module
public import SPAnalysis.Update
import all SPAnalysis.Update
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators

namespace SurveyPropagation

def inverseMoment (x : Law) : ℝ := ∫ r, (1-(r:ℝ))⁻¹ ∂(x : Measure Message)
def finiteInverse (x : Law) : Prop := Integrable (fun r : Message => (1-(r:ℝ))⁻¹) (x : Measure Message)

theorem integrable_monomial (x : Law) (h : ℕ) :
    Integrable (fun r : Message => (r:ℝ)^h) (x : Measure Message) := by
  apply (integrable_const (μ := (x : Measure Message)) (1:ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg r.2.1 _)]
    exact pow_le_one₀ r.2.1 r.2.2.le

theorem moment_antitone (x : Law) : Antitone (moment x) := by
  intro h j hj
  apply integral_mono (integrable_monomial _ _) (integrable_monomial _ _)
  intro r
  exact pow_le_pow_of_le_one r.2.1 r.2.2.le hj

/-- Integrating a square with respect to the measure weighted by r^H
gives the log-convexity estimate used in the Fourier-tail bound. -/
theorem moment_cauchy (x : Law) (H j : ℕ) :
    (moment x (H+j))^2 ≤ moment x H * moment x (H+2*j) := by
  let a := moment x H
  let b := moment x (H+j)
  have ha : 0 ≤ a := integral_nonneg fun r => pow_nonneg r.2.1 _
  have hb : 0 ≤ b := integral_nonneg fun r => pow_nonneg r.2.1 _
  by_cases hp : 0 < a
  · have hv : 0 ≤ ∫ r : Message,
        (a^2 * (r:ℝ)^(H+2*j) - (2*a*b)*(r:ℝ)^(H+j) + b^2*(r:ℝ)^H) ∂(x : Measure Message) := by
      apply integral_nonneg
      intro r
      have eqn : a^2 * (r:ℝ)^(H+2*j) - (2*a*b)*(r:ℝ)^(H+j) + b^2*(r:ℝ)^H =
          (r:ℝ)^H * (a*(r:ℝ)^j-b)^2 := by
        rw [show H+2*j=H+(j+j) by omega, pow_add, pow_add, pow_add]
        ring
      change 0 ≤ a^2 * (r:ℝ)^(H+2*j) - (2*a*b)*(r:ℝ)^(H+j) + b^2*(r:ℝ)^H
      rw [eqn]
      exact mul_nonneg (pow_nonneg r.2.1 _) (sq_nonneg _)
    have h₁ := (integrable_monomial x (H+2*j)).const_mul (a^2)
    have h₂ := (integrable_monomial x (H+j)).const_mul (2*a*b)
    have h₃ := (integrable_monomial x H).const_mul (b^2)
    rw [integral_add (f := fun r : Message => a^2*(r:ℝ)^(H+2*j)-(2*a*b)*(r:ℝ)^(H+j))
      (g := fun r : Message => b^2*(r:ℝ)^H) (h₁.sub h₂) h₃, integral_sub h₁ h₂] at hv
    simp only [integral_const_mul] at hv
    change 0 ≤ a^2*moment x (H+2*j)-(2*a*b)*b+b^2*a at hv
    have hprod : 0 ≤ a*(a*moment x (H+2*j)-b^2) := by linarith only [hv]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp hprod)
  · have ha0 : a=0 := le_antisymm (le_of_not_gt hp) ha
    have hb0 : b=0 := le_antisymm ((moment_antitone x (Nat.le_add_right H j)).trans ha0.le) hb
    change b^2 ≤ a*_
    simp [ha0,hb0]

/-- Partial sums of true moments are bounded by the inverse moment. -/
theorem moment_head_le_inverse (x : Law) (hi : finiteInverse x) (N : ℕ) :
    ∑ h ∈ Finset.range N, moment x h ≤ inverseMoment x := by
  unfold moment inverseMoment
  rw [← integral_finset_sum _ (fun i _ => integrable_monomial x i)]
  apply integral_mono (integrable_finset_sum _ (fun i _ => integrable_monomial x i)) hi
  intro r
  change (∑ h ∈ Finset.range N, (r:ℝ)^h) ≤ (1-(r:ℝ))⁻¹
  rw [← one_div, le_div_iff₀ (sub_pos.mpr r.2.2), geom_sum_mul_neg]
  linarith [pow_nonneg r.2.1 N]

private theorem sum_pairs (c : ℕ → ℝ) (H N : ℕ) :
    (∑ h ∈ Finset.range (H+1), c h) +
    (∑ j ∈ Finset.range N, (c (H+2*j+1)+c (H+2*j+2))) =
    ∑ h ∈ Finset.range (H+1+2*N), c h := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j => c (H+2*j+1)+c (H+2*j+2)) n, ← add_assoc, ih]
    rw [show H+1+2*(n+1) = (H+1+2*n+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show H+2*n+1=H+1+2*n by omega, show H+2*n+2=H+1+2*n+1 by omega]
    ring

/-- The actual infinite tail in the panel and spectral certificates.
The exponent is written e+2 to include every warning arity at least two. -/
theorem power_tail (x : Law) (hi : finiteInverse x) (H e : ℕ) :
    (∑' j : ℕ, (moment x (H+j+1))^(e+2)) ≤
      (moment x H)^(e+1)/2 * (inverseMoment x - ∑ h ∈ Finset.range (H+1), moment x h) := by
  let c := moment x
  have positive (h : ℕ) : 0 ≤ c h := integral_nonneg fun r => pow_nonneg r.2.1 _
  have term (j : ℕ) : (c (H+j+1))^(e+2) ≤
      (c H)^(e+1)/2*(c (H+2*j+1)+c (H+2*j+2)) := by
    have ca := moment_cauchy x H (j+1)
    change (c (H+(j+1)))^2 ≤ c H*c (H+2*(j+1)) at ca
    rw [show H+(j+1)=H+j+1 by omega, show H+2*(j+1)=H+2*j+2 by omega] at ca
    have cm : c (H+2*j+2) ≤ c (H+2*j+1) := moment_antitone x (by omega)
    have hp : c (H+j+1)^e ≤ c H^e := pow_le_pow_left₀ (positive _) (moment_antitone x (by omega)) _
    rw [pow_add, pow_succ (c H) e]
    calc c (H+j+1)^e*c (H+j+1)^2 ≤ c H^e*(c H*c (H+2*j+2)) :=
            mul_le_mul hp ca (sq_nonneg _) (pow_nonneg (positive _) _)
         _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (positive H) e) (positive H)) (sub_nonneg.mpr cm)]
  have bounds (N : ℕ) : (∑ j ∈ Finset.range N, c (H+j+1)^(e+2)) ≤
      c H^(e+1)/2 * (inverseMoment x - ∑ h ∈ Finset.range (H+1), c h) := by
    have hh := moment_head_le_inverse x hi (H+1+2*N)
    rw [← sum_pairs] at hh
    calc _ ≤ ∑ j ∈ Finset.range N, c H^(e+1)/2*(c (H+2*j+1)+c (H+2*j+2)) :=
            Finset.sum_le_sum (fun i _ => term i)
         _ ≤ _ := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg (positive _) _) (by norm_num))
            linarith only [hh]
  exact (summable_of_sum_range_le (fun n => pow_nonneg (positive (H+n+1)) _) bounds).tsum_le_of_sum_range_le bounds

end SurveyPropagation
