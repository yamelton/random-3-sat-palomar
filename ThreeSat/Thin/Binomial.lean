module
public import ThreeSat.Dissipation.Identity
import all ThreeSat.Dissipation.Identity
@[expose] public section


/-! The two binomial kernels, in counting measure and in the
entropy weights. All proofs allow thinning with probability zero. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


def B (p : ℝ) (n i : ℕ) := (n.choose i:ℝ) * p^i * (1-p)^(n-i)
def C (p : ℝ) (n i : ℕ) := B p (n+2) (i+2)

variable {p t : ℝ} {n i : ℕ}

theorem B_nn (hp : p ∈ Icc (0:ℝ) 1) (n i : ℕ) : 0 ≤ B p n i :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp.1 _)) (pow_nonneg (sub_nonneg.mpr hp.2) _)

theorem B_lt (p : ℝ) (hi : n < i) : B p n i = 0 := by simp [B,Nat.choose_eq_zero_of_lt hi]

theorem B_gen (p t : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), B p n i * t^i = (1-p+p*t)^n := by
  rw [add_comm (1-p),add_pow]
  exact sum_congr rfl fun _ _ => by rw [B,mul_pow]; ring

theorem B_sum (p : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), B p n i = 1 := by simpa using B_gen p 1 n

theorem B_bound (hp : p ∈ Icc (0:ℝ) 1) (n i : ℕ) : B p n i ≤ 1 := by
  by_cases he : n < i
  · rw [B_lt _ he]; exact zero_le_one
  exact (single_le_sum (f := B p n) (fun _ _ => B_nn hp _ _)
    (mem_range.mpr (Nat.lt_succ.mpr (le_of_not_gt he)))).trans_eq (B_sum _ _)

theorem truncate (p : ℝ) {N : ℕ} (hn : n < N) (f : ℕ → ℝ) :
    ∑ i ∈ range N, B p n i * f i =
    ∑ i ∈ range (n+1), B p n i * f i :=
  (sum_subset (range_mono hn) fun i _ hi => by
    rw [B_lt _ (Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr hi))),zero_mul]).symm

theorem C_sum (hp : p ∈ Icc (0:ℝ) 1) {N : ℕ} (hn : n < N) :
    ∑ i ∈ range N, C p n i ≤ 1 := by
  have he := @truncate (n+2) p (N+2) (by omega) (fun _ => 1)
  simp only [mul_one,B_sum] at he
  rw [sum_range_succ',sum_range_succ'] at he
  unfold C
  linarith only [he,B_nn hp (n+2) 1,B_nn hp (n+2) 0]

theorem B_series (hp : p ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (i : ℕ) :
    HasSum (fun n => B p n i * t^n) ((p*t)^i / (1-(1-p)*t)^(i+1)) := by
  have hh : ‖(1-p)*t‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) ht.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hp.2) ht.2).trans_lt (sub_lt_self _ hp.1)
  apply (hasSum_nat_add_iff' i).mp
  rw [sum_eq_zero (fun k hk => by rw [B_lt _ (mem_range.mp hk),zero_mul]),sub_zero,div_eq_mul_one_div]
  refine ((hasSum_choose_mul_geometric_of_norm_lt_one i hh).mul_left ((p*t)^i)).congr_fun ?_
  intro n
  rw [B,Nat.add_sub_cancel,pow_add,mul_pow,mul_pow]
  ring

theorem B_column (hp : p ∈ Ioc (0:ℝ) 1) (i : ℕ) :
    HasSum (fun n => B p n i) p⁻¹ := by
  have he := B_series hp ⟨zero_le_one,le_rfl⟩ i
  simp only [one_pow,mul_one,sub_sub_cancel,pow_succ] at he
  convert he using 1
  field_simp [hp.1.ne']

theorem balance (p : ℝ) (n i : ℕ) :
    weight n * C p n i = p^2 * weight i * B p n i := by
  have he (m k : ℕ) : ((m:ℝ)+1) * (m.choose k:ℝ) =
      ((m+1).choose (k+1):ℝ) * ((k:ℝ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq m k
  rw [C,B,B,Nat.add_sub_add_right,pow_add,weight,weight]
  have hw := he (n+1) (i+1)
  push_cast at hw
  rw [show (n:ℝ)+1+1=n+2 by ring, show (i:ℝ)+1+1=i+2 by ring] at hw
  field_simp
  linear_combination - (p^i * p^2 * (1-p)^(n-i)) * ((i:ℝ)+1) * hw
    - (p^i * p^2 * (1-p)^(n-i)) * ((n:ℝ)+2) * he n i

theorem C_column (hp : p ∈ Icc (0:ℝ) 1) (i : ℕ) :
    HasSum (fun n => weight n * C p n i) (p*weight i) := by
  simp_rw [balance]
  rcases hp.1.eq_or_lt with he|he
  · subst p; simp; exact hasSum_zero
  convert (B_column ⟨he,hp.2⟩ i).mul_left (p^2*weight i) using 1
  field_simp

end ThreeSat.Thin
