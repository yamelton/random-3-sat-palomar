module
public import ThreeSat.Law.Reveals
import all ThreeSat.Law.Reveals
@[expose] public section


/-!
A finite pinning estimate. The number of pins is uniform below T. The
average relative entropy for k random queries is at most k² log |K| / T,
uniformly in the law, public observation, and distribution of indices.
-/

open OAI.DilutedSpinGlass Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

namespace Law

def count (T : ℕ) [NeZero T] := ofFinite (FiniteLaw.uniform : FiniteLaw (Fin T)) Fin.val

theorem E_count (T : ℕ) [NeZero T] (f : ℕ → ℝ) :
    (count T).E f = (∑ t ∈ range T, f t) / T := by
  rw [count,E_finite,FiniteLaw.expect,← Fin.sum_univ_eq_sum_range f T]
  simp [FiniteLaw.uniform,← Finset.mul_sum,div_eq_inv_mul]

end Law

namespace Pin

theorem slide (f : ℕ → ℝ) (T k : ℕ) :
    ∑ t ∈ range T, (f (t+k)-f t) = ∑ j ∈ range k, (f (T+j)-f j) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have h₁ := Finset.sum_range_add f k T
  have h₂ := Finset.sum_range_add f T k
  rw [Nat.add_comm k T] at h₁
  simp_rw [Nat.add_comm k _] at h₁
  linarith only [h₁,h₂]

theorem increments (f : ℕ → ℝ) {b : ℝ} (hb : ∀ t, f (t+1) - f t ≤ b) (k : ℕ) :
    f k - f 0 ≤ k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul]
    linarith only [ih,hb k]

theorem telescope (f : ℕ → ℝ) {b : ℝ} (hb : ∀ t, f (t+1) - f t ≤ b)
    (hm : ∀ t j, f t ≤ f (t+j)) (T k : ℕ) :
    ∑ t ∈ range T, ((k:ℝ)*(f (t+1)-f t) - (f (t+k)-f t)) ≤ k^2*b := by
  rw [sum_sub_distrib,← Finset.mul_sum,sum_range_sub,slide]
  have he (j : ℕ) (hj : j ∈ range k) : f T - f 0 - (k:ℝ)*b ≤ f (T+j) - f j := by
    have hu : f j ≤ f k := by
      simpa [Nat.add_sub_of_le (mem_range.mp hj).le] using hm j (k-j)
    linarith only [hm T j,hu,increments f hb k]
  have hi := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul] at hi
  linarith only [hi]

variable {Ω Γ ι K : Type*} (P : Law Ω) (G : Ω → Γ) (X : ι → Ω → K) (R : Law ι)

def pins (T : ℕ) [NeZero T] := (Law.count T).bind R.draws

theorem pinning [Fintype K] (T k : ℕ) [NeZero T] :
    (pins R T).E (fun xs => (R.draws k).E fun ys =>
      (P.map (observe G X xs)).E fun g => discrepancy (P.fiber (observe G X xs) g) X ys)
      ≤ (k:ℝ)^2*log (Fintype.card K)/T := by
  change (Law.count T).E (fun t => error P G X R t k) ≤ _
  rw [Law.E_count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [error_eq]
  exact telescope _ (profile_inc P G X R) (profile_mono P G X R) T k

theorem pinning_post [Fintype K] (T k : ℕ) [NeZero T] :
    (pins R T).E (fun xs => (R.draws k).E fun ys =>
      P.E fun x => discrepancy (P.post (observe G X xs) x) X ys) ≤
      (k:ℝ)^2*log (Fintype.card K)/T :=
  pinning P G X R T k

end Pin
end ThreeSat.Discrete
