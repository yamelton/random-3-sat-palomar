module
public import ThreeSat.Midpoint.Omission
import all ThreeSat.Midpoint.Omission
public import ThreeSat.Midpoint.Toll
import all ThreeSat.Midpoint.Toll
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Midpoint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights


open ThreeSat.Mesh


variable {A B : Chart} {n m : ℕ} {G : Densities} {k : ℤ}

theorem subtotal_nn (a : Bool) (A : Chart) (n : ℕ) :
    0 ≤ (subtotal a A n:ℝ) := by
  rw [subtotal,total_eq,Int.cast_sum]
  exact sum_nonneg fun i _ => by exact_mod_cast (le_max_left 0 _ : 0 ≤ lower a (pick A i))

theorem covered (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : covers A B n m k = true) :
    83535026125/10^9 + 1/10^9 - (k:ℝ)/10^12 ≤
      (∑ p ∈ both A n, capS 14 rowCap p) * (∑ p ∈ simple B m, capT 14 (fun _ => 1) p) := by
  obtain ⟨hn,hm,_,he⟩ := of_decide_eq_true hc
  have hh : (83535026125*1000+1000-(k:ℝ))*(D:ℝ)^2 ≤
      10^12*(subtotal true A n:ℝ)*subtotal false B m := by
    unfold Midpoint.base at he
    exact_mod_cast he
  have h₁ : (subtotal true A n:ℝ) ≤ (∑ p ∈ both A n, capS 14 rowCap p) * (D:ℝ) := by
    rw [subtotal,total_eq,Int.cast_sum,twice ha hn,sum_mul]
    exact sum_le_sum fun i hi => left_ok hg ha ((mem_range.mp hi).trans_le hn)
  have h₂ : (subtotal false B m:ℝ) ≤ (∑ p ∈ simple B m, capT 14 (fun _ => 1) p) * (D:ℝ) := by
    rw [subtotal,total_eq,Int.cast_sum,plain hb hm,sum_mul]
    exact sum_le_sum fun i hi => right_ok hg hb ((mem_range.mp hi).trans_le hm)
  have hu := mul_le_mul h₁ h₂ (subtotal_nn _ _ _) ((subtotal_nn _ _ _).trans h₁)
  apply le_of_mul_le_mul_right _ (pow_pos dpos 2)
  linarith only [hu,hh]


theorem loss_bound (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : covers A B n m k = true) :
    chargeError G 14 1 (fun _ => 1) (both A n) (simple B m) ≤ (k:ℝ)/10^12 := by
  have hw := covered hg ha hb hc
  have ht := toll_nn width_pos (by norm_num : (0:ℝ)<14)
  have he := total_first hg ha (of_decide_eq_true hc).1
  have hu := cap_partial hg (both A n)
  have h₁ := mul_le_mul_of_nonneg_right cap_upper ht
  have h₂ := mul_le_mul_of_nonneg_right he ht
  have h₃ := mul_le_mul_of_nonneg_right hu ht
  unfold chargeError loss
  dsimp only
  linarith only [h₁,h₂,h₃,toll14,cap_upper,hw]

end ThreeSat.Midpoint

