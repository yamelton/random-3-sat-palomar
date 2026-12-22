module
public import SPAnalysis.Inverse
import all SPAnalysis.Inverse
@[expose] public section


noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SurveyPropagation.Common

def p (k : ℕ) : ℝ := (1/2 : ℝ)^k
def epsilon (k : ℕ) : ℝ := (121/100 : ℝ)*k*p k
def b (k h : ℕ) : ℝ := (1/2 : ℝ)^h + epsilon k * (1/2 - (1/2 : ℝ)^h)
def weight (k h : ℕ) : ℝ := (b k h)^(k-2)
def amplitude (k : ℕ) : ℝ := (347/1000 : ℝ)*(k:ℝ)*((k:ℝ)-1)*2^k
def z (k : ℕ) : ℝ := 2*p k
def factor (k : ℕ) : ℝ := amplitude k *
  (weight k 4 + max ((z k/2+(z k)^2)*weight k 1)
    ((1/8+z k/2)*(weight k 2+3*weight k 3/2)+(z k)^2*weight k 2))

def inClass (k : ℕ) (x : Law) : Prop :=
  (1-p k)/2 ≤ moment x 1 ∧ (∀ h, 1 ≤ h → moment x h ≤ b k h) ∧
  finiteInverse x ∧ inverseMoment x ≤ 11/4

theorem epsilon_nonneg (k : ℕ) : 0 ≤ epsilon k := by unfold epsilon p; positivity

theorem b_nonneg {h : ℕ} (hh : 1 ≤ h) (k : ℕ) : 0 ≤ b k h := by
  have hh' : (1/2:ℝ)^h ≤ 1/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hh
  exact add_nonneg (by positivity) (mul_nonneg (epsilon_nonneg k) (sub_nonneg.mpr hh'))

theorem initial_mem (k : ℕ) : inClass k initial := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [initial_moment, pow_one]
    have : 0 ≤ p k := by unfold p; positivity
    linarith
  · intro h hh
    have h' : (1/2:ℝ)^h ≤ 1/2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hh
    rw [initial_moment]
    exact le_add_of_nonneg_right (mul_nonneg (epsilon_nonneg k) (sub_nonneg.mpr h'))
  · change Integrable (fun r : Message => (1-(r:ℝ))⁻¹) (Measure.dirac half)
    exact integrable_dirac (by simp)
  · change (∫ r : Message, (1-(r:ℝ))⁻¹ ∂Measure.dirac half) ≤ _
    norm_num [half]

theorem eps_step {k : ℕ} (hk : 1 ≤ k) : epsilon (k+1) ≤ epsilon k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold epsilon p
  rw [pow_succ, Nat.cast_add_one]
  have hp : 0 ≤ (1/2:ℝ)^k := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hp]

theorem cap_step {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) : b (k+1) h ≤ b k h := by
  have h' : (1/2:ℝ)^h ≤ 1/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hh
  exact add_le_add_right (mul_le_mul_of_nonneg_right (eps_step hk) (sub_nonneg.mpr h')) _

theorem cap_third {k h : ℕ} (hk : 6 ≤ k) (hh : 2 ≤ h) : b k h ≤ 1/3 := by
  have heps : epsilon k ≤ epsilon 6 := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (eps_step (by omega)).trans ih
  have he : epsilon k ≤ 121*6/(100*64) := by convert heps using 1; norm_num [epsilon,p]
  have hpow : (1/2:ℝ)^h ≤ 1/4 := by
    convert pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hh using 1; norm_num
  have h' : (1/2:ℝ)^h ≥ 0 := by positivity
  unfold b
  nlinarith [mul_nonneg (epsilon_nonneg k) h']

theorem amplitude_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ amplitude k := by
  have : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  unfold amplitude
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sub_nonneg.mpr this)) (by positivity)

theorem amplitude_step {k : ℕ} (hk : 6 ≤ k) : amplitude (k+1) ≤ 3*amplitude k := by
  have h : (6:ℝ) ≤ k := by exact_mod_cast hk
  unfold amplitude
  rw [pow_succ, Nat.cast_add_one]
  have hp : (0:ℝ) ≤ (k:ℝ)*2^k := by positivity
  nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-5 by linarith) hp]

theorem weighted_step {k h : ℕ} (hk : 6 ≤ k) (hh : 2 ≤ h) :
    amplitude (k+1)*weight (k+1) h ≤ amplitude k*weight k h := by
  have hw := b_nonneg (by omega : 1 ≤ h) (k+1)
  have hpow := pow_le_pow_left₀ hw (cap_step (by omega : 1 ≤ k) (by omega : 1 ≤ h)) (k-2)
  have hthird := cap_third (show 6 ≤ k+1 by omega) hh
  have hr : weight (k+1) h ≤ weight k h*(1/3) := by
    unfold weight
    rw [show k+1-2=k-2+1 by omega, pow_succ]
    exact mul_le_mul hpow hthird hw (pow_nonneg (b_nonneg (by omega) _) _)
  have h := mul_le_mul (amplitude_step hk) hr (pow_nonneg hw _) (mul_nonneg (by norm_num) (amplitude_nonneg (by omega)))
  linarith only [h]

theorem z_step (k : ℕ) : z (k+1) = z k/2 := by unfold z p; rw [pow_succ]; ring

theorem weighted_first_step {k : ℕ} (hk : 6 ≤ k) :
    amplitude (k+1)*((z (k+1)/2+(z (k+1))^2)*weight (k+1) 1) ≤
    amplitude k*((z k/2+(z k)^2)*weight k 1) := by
  have w₁ (n : ℕ) : weight n 1 = (1/2:ℝ)^(n-2) := by simp [weight,b]
  have zz : 0 ≤ z k := by unfold z p; positivity
  have ha := amplitude_nonneg (by omega : 1 ≤ k)
  have hw : 0 ≤ (1/2:ℝ)^(k-2) := by positivity
  rw [z_step, w₁, w₁, show k+1-2=k-2+1 by omega, pow_succ]
  calc _ ≤ 3*amplitude k * ((z k/2/2+(z k/2)^2)*((1/2:ℝ)^(k-2)*(1/2))) :=
              mul_le_mul_of_nonneg_right (amplitude_step hk) (by positivity)
       _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ha hw) zz,
                              mul_nonneg (mul_nonneg ha hw) (sq_nonneg (z k))]

theorem factor_step {k : ℕ} (hk : 6 ≤ k) : factor (k+1) ≤ factor k := by
  let A := amplitude
  let w := weight
  have positive (j h : ℕ) (hj : 1 ≤ j) (hh : 1 ≤ h) : 0 ≤ A j*w j h :=
    mul_nonneg (amplitude_nonneg hj) (pow_nonneg (b_nonneg hh _) _)
  have aa := amplitude_nonneg (by omega : 1 ≤ k)
  have aa' := amplitude_nonneg (by omega : 1 ≤ k+1)
  have zz : 0 ≤ z k := by unfold z p; positivity
  have zz' : 0 ≤ z (k+1) := by unfold z p; positivity
  have zl : z (k+1) ≤ z k := by rw [z_step]; linarith
  have h₂ := weighted_step hk (le_rfl : 2 ≤ 2)
  have h₃ := weighted_step hk (by omega : 2 ≤ 3)
  have h₄ := weighted_step hk (by omega : 2 ≤ 4)
  have aux : A (k+1)*w (k+1) 2+3*(A (k+1)*w (k+1) 3)/2 ≤ A k*w k 2+3*(A k*w k 3)/2 := by
    dsimp [A,w]; linarith only [h₂,h₃]
  have t₁ := mul_le_mul (show (1:ℝ)/8+z (k+1)/2 ≤ 1/8+z k/2 by linarith) aux
    (show 0 ≤ A (k+1)*w (k+1) 2+3*(A (k+1)*w (k+1) 3)/2 by
      linarith [positive (k+1) 2 (by omega) (by omega),positive (k+1) 3 (by omega) (by omega)]) (by positivity)
  have t₂ := mul_le_mul (pow_le_pow_left₀ zz' zl 2) h₂ (positive (k+1) 2 (by omega) (by omega)) (sq_nonneg _)
  unfold factor
  rw [mul_add (amplitude (k+1)),mul_add (amplitude k), mul_max_of_nonneg _ _ aa',mul_max_of_nonneg _ _ aa]
  apply add_le_add h₄
  apply max_le_max (weighted_first_step hk)
  dsimp [A,w] at t₁
  linarith only [t₁,t₂]

/-- The real three-coordinate majorant is strictly below one for the
entire infinite range; its small and large base bounds are exact rationals. -/
theorem factor_bound {k : ℕ} (hk : 6 ≤ k) : factor k < 797/1000 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [factor,amplitude,weight,b,z,p,epsilon,max_def]
  | succ k hk ih => exact (factor_step hk).trans_lt ih

theorem factor_large {k : ℕ} (hk : 8 ≤ k) : factor k < 1/3 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [factor,amplitude,weight,b,z,p,epsilon,max_def]
  | succ k hk ih => exact (factor_step (by omega)).trans_lt ih

end SurveyPropagation.Common
