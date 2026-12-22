module
public import ThreeSat.Profile.Round
import all ThreeSat.Profile.Round
public import ThreeSat.Profile.Functions
import all ThreeSat.Profile.Functions
public import ThreeSat.Profile.Numbers
import all ThreeSat.Profile.Numbers
@[expose] public section


/-! Lifting the entrywise rational bounds to the quadrature rule. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Profile

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Polarized


variable {D A B : ℤ} (hd : 1 < (D:ℝ)) (ha : (A:ℝ)/D ∈ Ioc (0:ℝ) 1)
    (hb : (B:ℝ)/D ∈ Ioc (0:ℝ) 1)
include hd ha hb

theorem upper_price (j : ℕ) :
    sample j ((A:ℝ)/D) ((B:ℝ)/D) ≤ (price D A B j:ℝ)/(30*unitCost) := by
  let q := newton (A*B) 10
  unfold price; dsimp only
  split
  next h =>
    obtain ⟨hn,hl,hu⟩ := h
    have hh (s : ℤ) (hs : (s:ℝ)/20 ∈ Icc (0:ℝ) 1) :
        jointValue ((s:ℝ)/20) ((A:ℝ)/D) ((B:ℝ)/D) j * unitCost ≤ (joint D s A B q j:ℝ) := by
      have h₁ := (le_div_iff₀ positive).mp (normal_upper hd ha hb hs j)
      have h₂ := (le_div_iff₀ positive).mp (shared_upper hd ha hb hs hn hl hu j)
      unfold jointValue joint q
      push_cast
      linarith only [h₁,h₂]
    have h₁ := hh 20 (by constructor <;> norm_num)
    have h₂ := hh 11 (by constructor <;> norm_num)
    have h₃ := hh 0 (by constructor <;> norm_num)
    norm_num only [Int.cast_ofNat,Int.cast_zero,div_self (by norm_num : (20:ℝ) ≠ 0),
      zero_div] at h₁ h₂ h₃
    rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 30) positive)]
    unfold sample
    push_cast
    unfold q at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  exact (sample_bound ha hb j).trans (by rw [precision]; norm_num)

omit hd ha hb

theorem upper_rule {Q : Rule} {f : ℝ → ℝ} {g : ℤ → ℤ} {s : ℝ} (h : Good Q)
    (ht : ∀ p ∈ Q, f (location p) ≤ (g p.1:ℝ)/s) :
    average den Q f ≤ (FixedLog.total Q g:ℝ)/(s*mass Q) := by
  have he (R : Rule) (hr : ∀ p ∈ R, p ∈ Q) :
      eval den R f ≤ (FixedLog.total R g:ℝ)/s := by
    induction R with
    | nil => simp [FixedLog.total_eq]
    | cons p R ih =>
      have hp := hr p (List.mem_cons_self ..)
      have hw : (0:ℝ) ≤ p.2 := by exact_mod_cast (h.2 p hp).2.2
      rw [eval_cons,show FixedLog.total (p::R) g = p.2*g p.1+FixedLog.total R g by
        simp [FixedLog.total_eq],Int.cast_add,Int.cast_mul,add_div,mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (ht p hp) hw)
        (ih (fun _ hx => hr _ (List.mem_cons_of_mem _ hx)))
  rw [Propagation.average,← div_div]
  exact div_le_div_of_nonneg_right (he Q (fun _ => id))
    (by exact_mod_cast h.1.le : (0:ℝ) ≤ mass Q)

theorem upper_twice (j : ℕ) :
    twice coarse (sample j) ≤ (totalPrice den coarse j:ℝ)/(30*unitCost*(mass coarse:ℝ)^2) := by
  rw [sq,← mul_assoc]
  refine upper_rule coarse_good (g:=fun x => FixedLog.total coarse (fun y => price den x y j))
    fun p hp => ?_
  exact upper_rule coarse_good fun q hq => upper_price (D:=den) (by norm_num [den])
    (coarse_good.loc hp) (coarse_good.loc hq) j

theorem price_estimate {j : ℕ} (hj : j ≤ 6) :
    twice coarse (sample j) ≤ (budget j:ℝ)/100 := by
  have hh := verify_prices
  simp only [verify,List.all_eq_true,decide_eq_true_eq] at hh
  have hz : (0:ℝ) < mass coarse := by exact_mod_cast coarse_good.1
  have hd : (0:ℝ) < 30 * unitCost * (mass coarse : ℝ)^2 :=
    mul_pos (mul_pos (by norm_num) positive) (pow_pos hz _)
  refine (upper_twice j).trans ((div_le_div_iff₀ hd (by norm_num)).mpr ?_)
  rw [mul_comm _ (100:ℝ)]
  exact_mod_cast (hh j (List.mem_range.mpr (by omega)))

end
end ThreeSat.Profile
