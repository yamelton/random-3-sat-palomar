module
public import BypassPrice.Pointwise
import all BypassPrice.Pointwise
@[expose] public section


/-! Block summation with exact endpoints. The block beginning at
2^k - 1 has total weight 2^(-k-1). The tail uses a one-sided estimate
because its residual can be negative. -/

open Finset ThreeSat ThreeSat.Stability ThreeSat.Info
noncomputable section
namespace BypassFinite
namespace Dual

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def edge (k : ℕ) := 2^k-1

theorem edge_cast (k : ℕ) : (edge k : ℝ) + 1 = (2:ℝ)^k := by
  have h : 0 < (2:ℕ)^k := by positivity
  have hh : edge k + 1 = 2^k := Nat.sub_add_cancel h
  exact_mod_cast hh

theorem edge_le (k : ℕ) : edge k ≤ edge (k+1) :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ k)) _

def accum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, weight i * f i

theorem weight_range (n : ℕ) :
    ∑ i ∈ range n, weight i = 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,weight_diff,Nat.cast_succ]
    ring

theorem interval {m n : ℕ} (hmn : m ≤ n) {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ i, m ≤ i → c ≤ f i) :
    (1/((m:ℝ)+1)-1/((n:ℝ)+1))*c ≤ accum f n - accum f m := by
  have hw : 1/((m:ℝ)+1)-1/((n:ℝ)+1) = ∑ i ∈ Ico m n, weight i := by
    rw [sum_Ico_eq_sub _ hmn,weight_range,weight_range]
    ring
  rw [hw,sum_mul,accum,accum,← sum_Ico_eq_sub _ hmn]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (h i (mem_Ico.mp hi).1) (weight_pos i).le

theorem dyadic {k : ℕ} {f : ℕ → ℝ} {c : ℝ} (h : ∀ i, edge k ≤ i → c ≤ f i) :
    blockWeight k * c ≤ accum f (edge (k+1)) - accum f (edge k) := by
  have hi := interval (edge_le k) h
  have he : 1/(2:ℝ)^k - 1/(2:ℝ)^(k+1) = blockWeight k := by
    rw [blockWeight,pow_succ]
    field_simp
    ring
  rw [edge_cast,edge_cast,he] at hi
  exact hi

variable {E : Experiment} {d : Plan} {L z : ℕ → ℝ} {C : ℕ → ℕ → ℝ}

theorem scale_price (v : d.Valid L C) {j : ℕ} (hj : j < d.J) (k : ℕ) (D : ℝ) :
    blockWeight k * (d.slope k j * B j * D - B j^3*C k j) =
      d.Y * (d.p k * d.q j * D) - blockWeight k * B j^3 * C k j := by
  have hb := (v.bpos j hj).ne'
  have hw : 0 < blockWeight k := by unfold blockWeight;positivity
  rw [mul_sub]
  congr 1
  · rw [Plan.slope]
    field_simp
  · ring

theorem head_bound (h : E.Calibrated) (v : d.Valid L C)
    {j : ℕ} (hj : j < d.J) (hb : E.b (j+1) ≤ B j)
    (hz : z j * B j ≤ L j) (m : ℕ) (hm : m ≤ d.N) :
    (∑ k ∈ range m, (d.Y * (d.p k * d.q j * E.warning.deficit (2^k-1) j)
        - blockWeight k * B j^3 * C k j)) ≤ accum (slack E z j) (edge m) := by
  induction m with
  | zero => simp [accum,edge]
  | succ m ih =>
    rw [sum_range_succ]
    have hr := dyadic (k:=m) (f:=slack E z j)
      (fun _ hi => block_price h v hm hj hb hz hi)
    rw [scale_price v hj] at hr
    exact (add_le_add (ih (by omega)) hr).trans_eq (by ring)

def linearColumn (d : Plan) (W : Experiment) (j : ℕ) :=
  ∑ k ∈ range d.N, d.p k * d.q j * W.deficit (2^k-1) j

def columnCharge (d : Plan) (L : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (j : ℕ) :=
  (∑ k ∈ range d.N, blockWeight k * B j^3 * C k j) +
    (1/(2:ℝ)^d.N) * (L j-1) * B j^3

theorem column (h : E.Calibrated) (v : d.Valid L C)
    {j : ℕ} (hj : j < d.J) (hb : E.b (j+1) ≤ B j)
    (hz : z j * B j ≤ L j) {n : ℕ} (hn : 2^d.N ≤ n) :
    d.Y * linearColumn d E.warning j - columnCharge d L C j ≤ accum (slack E z j) n := by
  have h₁ := head_bound h v hj hb hz d.N le_rfl
  rw [sum_sub_distrib,← mul_sum] at h₁
  have he : edge d.N ≤ n := (Nat.sub_le _ _).trans hn
  have h₂ := interval (f:=slack E z j) he (fun i _ => tail_price h v hj hb hz i)
  rw [edge_cast] at h₂
  have hp : 0 ≤ (1/((n:ℝ)+1)) * ((L j-1)*B j^3) := by
    have := sub_nonneg.mpr (v.level j hj)
    have := v.bpos j hj
    positivity
  unfold linearColumn columnCharge
  linarith only [h₁,h₂,hp]

#print axioms column
end Dual
end BypassFinite
