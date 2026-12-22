module
public import ThreeSat.Matching.Pattern
import all ThreeSat.Matching.Pattern
@[expose] public section


/-! Limits for counts on a common scale. The scale may vary along any filter. -/

open Finset Filter Real
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Matching

variable {α ι κ : Type*} {l : Filter α} {N : α → ℝ}

def Scaled (l : Filter α) (N : α → ℝ) (u : α → ι → ℕ) (v : ι → ℝ) :=
  ∀ i, Tendsto (fun n => (u n i : ℝ) / N n) l (𝓝 (v i))

theorem tsub_scale {u v : α → ℕ} {a b : ℝ} (hN : Tendsto N l atTop)
    (hu : Tendsto (fun n => (u n : ℝ) / N n) l (𝓝 a))
    (hv : Tendsto (fun n => (v n : ℝ) / N n) l (𝓝 b)) (hab : b ≤ a) :
    Tendsto (fun n => ((u n - v n : ℕ) : ℝ) / N n) l (𝓝 (a - b)) := by
  have H := (hu.sub hv).max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_left (sub_nonneg.mpr hab)] at H
  refine H.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  rw [← sub_div]
  rcases le_total (v n) (u n) with h|h
  · rw [Nat.cast_sub h,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) hn.le
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) hn.le

theorem falling_scale {u : α → ℕ} {a : ℝ} (hN : Tendsto N l atTop)
    (hu : Tendsto (fun n => (u n : ℝ) / N n) l (𝓝 a)) (ha : 0 ≤ a) (k : ℕ) :
    Tendsto (fun n => ((u n).descFactorial k:ℝ) / N n ^ k) l (𝓝 (a ^ k)) := by
  induction k with
  | zero => simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := l))
  | succ k ih =>
    have H := tsub_scale (v := fun _ => k) hN hu (hN.const_div_atTop k) ha
    rw [sub_zero] at H
    simpa only [Nat.descFactorial_succ,Nat.cast_mul,pow_succ',← div_mul_div_comm] using H.mul ih

variable {s t : α → ι → ℕ} {S T : ι → ℝ}

theorem Scaled.sub (hs : Scaled l N s S) (ht : Scaled l N t T)
    (hN : Tendsto N l atTop) (hle : T ≤ S) :
    Scaled l N (fun n => s n - t n) (S - T) :=
  fun i => tsub_scale hN (hs i) (ht i) (hle i)

variable [Fintype ι]

theorem Scaled.collect (hs : Scaled l N s S) (f : ι → κ) :
    Scaled l N (fun n => Matching.collect f (s n)) (fun k => ∑ i with f i = k, S i) := by
  intro k
  unfold Matching.collect
  simpa only [Nat.cast_sum,sum_div] using
    tendsto_finset_sum (univ.filter (fun i => f i = k)) (fun i _ => hs i)

theorem Scaled.ways (hs : Scaled l N s S) (hN : Tendsto N l atTop) (hS : 0 ≤ S)
    (k : ι → ℕ) :
    Tendsto (fun n => (Matching.ways (s n) k:ℝ) / N n ^ (∑ i, k i)) l
      (𝓝 (∏ i, S i ^ k i)) := by
  simpa only [Matching.ways,Nat.cast_prod,prod_div_distrib,prod_pow_eq_pow_sum] using
    tendsto_finset_prod univ (fun i _ => falling_scale hN (hs i) (hS i) (k i))

theorem mono_pos {v : ι → ℝ} {k : ι → ℕ} (h : ∀ i, 0 < k i → 0 < v i) :
    0 < ∏ i, v i ^ k i := by
  apply prod_pos
  intro i _
  by_cases hi : k i = 0
  · simp [hi]
  · exact pow_pos (h i (Nat.pos_of_ne_zero hi)) _

theorem Scaled.ratio [Fintype κ] {z : α → κ → ℕ} {Z : κ → ℝ}
    (hs : Scaled l N s S) (hz : Scaled l N z Z) (hN : Tendsto N l atTop)
    (hS : 0 ≤ S) (hZ : 0 ≤ Z) {k : ι → ℕ} {j : κ → ℕ}
    (hc : ∑ i, k i = ∑ i, j i) (hk : ∀ i, 0 < k i → 0 < S i) :
    Tendsto (fun n => (Matching.ways (z n) j:ℝ) / Matching.ways (s n) k) l
      (𝓝 ((∏ i, Z i ^ j i) / ∏ i, S i ^ k i)) := by
  have H := (hz.ways hN hZ j).div (hs.ways hN hS k) (mono_pos hk).ne'
  refine H.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Pi.div_apply,hc,div_div_div_cancel_right₀ (pow_pos hn _).ne']

end ThreeSat.Matching
