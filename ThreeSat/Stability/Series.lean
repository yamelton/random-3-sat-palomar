module
public import ThreeSat.Stability.Rates
import all ThreeSat.Stability.Rates
@[expose] public section


/-! Generating functions for the three recurrences used in the checker. -/

namespace ThreeSat.Stability

open Finset Set

theorem conv_recurrence {f g : ℕ → ℝ} {a s : ℝ} (hf : HasSum f s)
    (ha : a ∈ Ico (0:ℝ) 1) (hz : g 0 = f 0)
    (hs : ∀ j, g (j+1) = a*g j + f (j+1)) :
    HasSum g (s/(1-a)) := by
  have he (j : ℕ) : g j = ∑ k ∈ range (j+1), f k*a^(j-k) := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      rw [hs, Finset.sum_range_succ, ih, Nat.sub_self, pow_zero,mul_one,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hk)), pow_succ]
      ring
  have hg := hasSum_geometric_of_lt_one ha.1 ha.2
  have h := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq, ← div_eq_mul_inv] at h
  exact h.congr_fun he

theorem one_plus_geom {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    HasSum (fun j : ℕ => ((j:ℝ)+1)*u^j) (1/(1-u)^2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := u) (by rw [Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2)).add
    (hasSum_geometric_of_lt_one hu.1 hu.2)
  rw [show u/(1-u)^2 + (1-u)⁻¹ = 1/(1-u)^2 by field_simp [(sub_pos.mpr hu.2).ne']; ring] at h
  apply h.congr_fun
  intro j
  ring

theorem mul_mem {u z : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    u*z ∈ Ico (0:ℝ) 1 :=
  ⟨mul_nonneg hu.1 hz.1,(mul_le_of_le_one_right hu.1 hz.2).trans_lt hu.2⟩

theorem term_sum {u v z : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) :
    HasSum (fun j => term u v j*z^j) ((1/(1-u*z)^2)/(1-v*z)) := by
  apply conv_recurrence (one_plus_geom (mul_mem hu hz)) (mul_mem hv hz)
  · simp [term]
  · intro j
    rw [term]
    push_cast
    rw [mul_pow,pow_succ z]
    ring

theorem prefix_sum {u v z : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (hz : z ∈ Ico (0:ℝ) 1) :
    HasSum (fun j => prefixSum u v j*z^j) (((1/(1-u*z)^2)/(1-v*z))/(1-z)) := by
  apply conv_recurrence (term_sum hu hv (Ico_subset_Icc_self hz)) hz
  · simp [term,prefixSum]
  · intro j
    rw [prefixSum, pow_succ z]
    ring

theorem geo_sum {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) :
    HasSum (fun j => geo j*z^j) (h z) := by
  have hg := mul_mem ⟨γ_pos.le,γ_lt_one⟩ (Ico_subset_Icc_self hz)
  have ht := ((hasSum_geometric_of_lt_one hz.1 hz.2).sub
    ((hasSum_geometric_of_lt_one hg.1 hg.2).mul_left γ)).div_const (1-γ)
  rw [show ((1-z)⁻¹-γ*(1-γ*z)⁻¹)/(1-γ) = h z by
    unfold h
    have hh : 0 < 1-z*γ := by rw [mul_comm]; exact sub_pos.mpr hg.2
    field_simp [hh.ne',(sub_pos.mpr hz.2).ne',(sub_pos.mpr hg.2).ne',(sub_pos.mpr γ_lt_one).ne']
    ring] at ht
  apply ht.congr_fun
  intro j
  rw [geo, mul_pow, pow_succ γ]
  ring

theorem term_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : ℕ) :
    0 ≤ term u v j := by
  induction j with
  | zero => simp [term]
  | succ j ih => rw [term]; positivity

theorem prefix_eq (u v : ℝ) (j : ℕ) :
    prefixSum u v j = ∑ i ∈ range (j+1), term u v i := by
  induction j with
  | zero => simp [prefixSum,term]
  | succ j ih => rw [prefixSum,sum_range_succ,ih]

theorem term_le_prefix {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : ℕ) :
    term u v j ≤ prefixSum u v j := by
  rw [prefix_eq]
  exact single_le_sum (f := term u v) (fun i _ => term_pos hu hv i) (mem_range.mpr (by omega))

theorem prefix_le {u v : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (j : ℕ) : prefixSum u v j ≤ (1/(1-u)^2)/(1-v) := by
  have ht := term_sum hu hv (right_mem_Icc.mpr zero_le_one)
  simp only [one_pow,mul_one] at ht
  rw [prefix_eq]
  exact ht.tsum_eq ▸ ht.summable.sum_le_tsum (range (j+1)) (fun i _ => term_pos hu.1 hv.1 i)

end ThreeSat.Stability
