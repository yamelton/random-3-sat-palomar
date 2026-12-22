module
public import CertifiedDecision
public import ThreeSat.Stencil.Tables
import all ThreeSat.Stencil.Tables
public meta import ThreeSat.Stencil.Tables
public import ThreeSat.Quadrature.Analytic
import all ThreeSat.Quadrature.Analytic
public meta import ThreeSat.Quadrature.Analytic
@[expose] public section


/-! A short exact certificate for the interpolation stencil.
The bound on the absolute sum also holds between the two middle nodes. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Stencil

open ThreeSat.Quadrature
set_option exponentiation.threshold 1024

def point (i : ℕ) : ℤ := 2*i-63
def entry (i j : ℕ) : ℤ := (table.getD i #[]).getD j 0

theorem ok (k j : Fin size) :
    ∑ i ∈ range size, entry i j.val * point i ^ k.val =
      if k.val = j.val then common else 0 := by
  revert k j
  record_decision

theorem budget : (∑ i ∈ range size, ∑ j ∈ range size, |entry i j|) ≤ 6*common := by
  record_decision

theorem common_pos : (0:ℝ) < common := by
  have h : 0 < common := by record_decision
  exact_mod_cast h

def loc (i : ℕ) : ℝ := point i / (240:ℝ)
def row (x : ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range size, entry i j * (240*x)^j) / common

theorem loc_abs {i : ℕ} (hi : i ∈ range size) : |loc i| ≤ 63/240 := by
  have hh : i < 64 := mem_range.mp hi
  have he : |point i| ≤ 63 := by unfold point; rw [abs_le]; omega
  rw [loc,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 240)]
  gcongr
  exact_mod_cast he

theorem recover (x : ℝ) {k : ℕ} (hk : k ∈ range size) :
    ∑ i ∈ range size, row x i * loc i ^ k = x^k := by
  have hv (j : ℕ) (hj : j ∈ range size) :
      ∑ i ∈ range size, (entry i j:ℝ) * (point i:ℝ)^k =
      if k = j then (common:ℝ) else 0 := by
    have hu := congrArg (Int.cast (R:=ℝ)) (ok ⟨k,mem_range.mp hk⟩ ⟨j,mem_range.mp hj⟩)
    push_cast at hu
    exact hu
  simp only [row,loc,div_pow,div_mul_div_comm,sum_mul,← sum_div]
  rw [sum_comm]
  have hw (j : ℕ) (hj : j ∈ range size) :
      ∑ i ∈ range size, (entry i j:ℝ) * (240*x)^j * (point i:ℝ)^k =
        (if k = j then (common:ℝ) else 0) * (240*x)^j := by
    rw [← hv j hj,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl hw,sum_eq_single_of_mem k hk
    (by intro j _ hj; rw [if_neg (Ne.symm hj),zero_mul]),if_pos rfl,mul_pow]
  field_simp [common_pos.ne']

theorem bound {x : ℝ} (hx : |x| ≤ 1/240) :
    ∑ i ∈ range size, |row x i| ≤ 6 := by
  have hh : |240*x| ≤ 1 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 240)]; linarith
  simp only [row,abs_div,abs_of_pos common_pos,← sum_div]
  apply (div_le_iff₀ common_pos).mpr
  have hb : (∑ i ∈ range size, ∑ j ∈ range size, |(entry i j:ℝ)|) ≤ 6*(common:ℝ) := by
    exact_mod_cast budget
  refine le_trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_)) hb
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hh)

theorem polynomial (x : ℝ) (c : ℕ → ℝ) :
    ∑ i ∈ range size, row x i * (∑ j ∈ range size, c j * loc i ^ j) =
      ∑ j ∈ range size, c j * x^j := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← recover x hj,mul_sum]
  exact sum_congr rfl fun i _ => by ring

end ThreeSat.Stencil
