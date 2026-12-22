module
public import CertifiedDecision
public import ThreeSat.Stability.Cap
import all ThreeSat.Stability.Cap
public meta import ThreeSat.Stability.Cap
public import ThreeSat.Stability.Checks
import all ThreeSat.Stability.Checks
public meta import ThreeSat.Stability.Checks
public import ThreeSat.Stability.Rates
import all ThreeSat.Stability.Rates
public meta import ThreeSat.Stability.Rates
@[expose] public section


/-! Exact rational comparisons for the checked rows. -/

namespace ThreeSat.Stability

open Check Finset

def priceI (j : ℕ) := rowsI[j]!.cost
def priceJ (j : ℕ) := rowsJ[j]!.cost

theorem dualI {j : ℕ} (hj : j < 50) : Majorizes (B j) rowsI[j]! :=
  majorant (i_ok j) (okI hj)

theorem dualJ {j : ℕ} (hj : j < 8) : Majorizes (C j) rowsJ[j]! :=
  majorant (j_ok j) (okJ hj)

/-- Move a small part of the bound for the constant coefficient to
orders two and three. The resulting correction has nonpositive sum for
every input in the unit interval. -/
def adjust (j : ℕ) : ℚ :=
  (if j = 2 then 27/1000 else 0) + (if j = 3 then 23/1000 else 0) -
    (if j = 0 then 50/1000 else 0)

private def itest (j : ℕ) : Bool :=
  decide (0 ≤ priceI j ∧ (12801/1000:ℚ)*hi (j+2)*priceI j ≤
    99/100*((1-(7/25)^(j+1))/(1-7/25)) + adjust j)
private def jtest (j : ℕ) : Bool :=
  decide (0 ≤ priceJ j ∧ hi 9 ≤ hi (j+1))

private theorem icheck : (List.range 50).all itest = true := by record_decision
private theorem jcheck : (List.range 8).all jtest = true := by record_decision

private theorem jzero : (12801/1000:ℚ)*hi 1*priceJ 0 ≤ 99/100 := by record_decision
private theorem jone : (12801/1000:ℚ) * ((1-2/5) *
    (∑ j ∈ range 8, (hi (j+1) - hi 9) * priceJ j) + hi 9*fu) ≤ 99/100 := by
  record_decision

noncomputable section

theorem priceI_bound {j : ℕ} (hj : j < 50) :
    0 ≤ (priceI j:ℝ) ∧ β * (hi (j+2):ℝ) * (priceI j:ℝ) ≤ q * geo j + (adjust j:ℝ) := by
  have v := List.all_eq_true.mp icheck j (List.mem_range.mpr hj)
  simp only [itest,decide_eq_true_eq] at v
  constructor
  · exact_mod_cast v.1
  · simpa only [β, q, geo, γ, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub,
      Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr v.2

theorem priceI_tail {j : ℕ} (hj : 50 ≤ j) :
    β * (hi 52:ℝ) * ((28/3)/(1-γ)) ≤ q * geo j := by
  have he : (hi 52:ℝ) = 8240999/10^9 := by
    have e : hi 52 = 8240999/10^9 := by record_decision
    rw [e]
    push_cast
    rfl
  have hp := pow_le_pow_of_le_one γ_pos.le γ_lt_one.le (by omega : 6 ≤ j+1)
  unfold geo
  apply le_trans (b := q * ((1-γ^6)/(1-γ)))
  · rw [he]
    norm_num [β, γ, q]
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_sub_left hp _) (sub_nonneg.mpr γ_lt_one.le)) q_pos.le

theorem priceJ_bound {j : ℕ} (hj : j < 8) :
    0 ≤ (priceJ j:ℝ) ∧ (hi 9:ℝ) ≤ (hi (j+1):ℝ) := by
  have v := List.all_eq_true.mp jcheck j (List.mem_range.mpr hj)
  simp only [jtest,decide_eq_true_eq] at v
  exact ⟨by exact_mod_cast v.1, by exact_mod_cast v.2⟩

theorem jzero_real : β * (hi 1:ℝ) * (priceJ 0:ℝ) ≤ q := by
  simpa only [β, q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr jzero

theorem jone_real : β * ((1-a) *
    (∑ j ∈ range 8, ((hi (j+1):ℝ) - (hi 9:ℝ)) * (priceJ j:ℝ)) + (hi 9:ℝ)*(fu:ℝ)) ≤ q := by
  simpa only [β, a, q, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_sum, Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr jone

end
end ThreeSat.Stability
