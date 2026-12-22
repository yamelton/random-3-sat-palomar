module
public import ThreeSat.Binomial.Ray
import all ThreeSat.Binomial.Ray
@[expose] public section


/-! The two kernels determine the binomial columns in squared mean. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open MeasureTheory.Measure

def root (i : ℕ) := √(Info.weight i)
theorem root_sq (i : ℕ) : root i ^ 2 = Info.weight i := Real.sq_sqrt (Info.weight_pos i).le
theorem root_le (i : ℕ) : root i ^ 2 ≤ 1 := by
  rw [root_sq]
  exact le_hasSum weight_sum i (fun k _ => (Info.weight_pos k).le)

def vec (y : ℝ) (i : ℕ) := ((root i*(y^(i+2)-y):ℝ):ℂ)
theorem vec_good {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : Good count (vec y) := by
  refine (good_bound weight_sum ?_).1
  intro i
  rw [vec,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,root_sq,sub_sq_comm]
  exact mul_le_of_le_one_right (Info.weight_pos i).le
    (pow_le_one₀ (row_mem hy i).1 (row_mem hy i).2)

theorem vec_gram {y v : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    test count (vec y) (fun n => conj (vec v n)) = (kernel y v:ℂ) := by
  rw [test,count_eval ((vec_good hy).prod (vec_good hv).conjugate),
    ← (kernel_sum hy hv).tsum_eq,Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [vec,vec,Complex.conj_ofReal,← Complex.ofReal_mul,← root_sq]
  congr 1; ring

theorem ray_good {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    Good count (ray (fun _ => 1) 0 x) := by
  refine (good_bound (hasSum_geometric_of_lt_one hx.1 hx.2) ?_).1
  intro i
  simp only [ray,zero_le,if_true,Nat.sub_zero,Complex.ofReal_one,one_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact pow_le_of_le_one (pow_nonneg hx.1 _) (pow_le_one₀ hx.1 hx.2.le) (by decide)

theorem ray_gram {x v : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) :
    test count (ray (fun _ => 1) 0 x) (fun n => conj (ray (fun _ => 1) 0 v n)) =
      (((1-x*v)⁻¹:ℝ):ℂ) := by
  have hh := Stability.mul_mem hx (Ico_subset_Icc_self hv)
  rw [test,count_eval ((ray_good hx).prod (ray_good hv).conjugate),
    ← tsum_geometric_of_lt_one hh.1 hh.2,Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  simp [ray,mul_pow]

def top (F : Frame) : Bridge Front (Icc (0:ℝ) 1) where
  μ := F.σ
  v y s := atom s (1-y.val)
  w y := vec y.val
  gv y := ⟨by unfold atom wave; fun_prop,
    (abs_square (μ := F.σ) (f := fun s => atom s (1-y.val))
      (F.front y.2 y.2).1 (F.front y.2 y.2).2).integrable⟩
  gw y := vec_good y.2
  gram y v := (F.front y.2 v.2).2.trans (vec_gram y.2 v.2).symm

def bottom (F : Frame) : Bridge Rear (Ico (0:ℝ) 1) where
  μ := F.τ
  v y s := wave s.val (1-y.val)
  w y := ray (fun _ => 1) 0 y.val
  gv y := ⟨by unfold wave; fun_prop,
    (abs_square (μ := F.τ) (a := (1-y.val*y.val)⁻¹) (f := fun s : Rear => wave s.val (1-y.val))
      (F.rear y.2 y.2).1 (F.rear y.2 y.2).2).integrable⟩
  gw y := ray_good y.2
  gram y v := (F.rear y.2 v.2).2.trans (ray_gram y.2 v.2).symm

def front (n : ℕ) (s : Front) := coeff s.val (n+2)
def rear (l : ℕ) (t : Rear) := coeff t.val l

theorem bottom_rep (F : Frame) (l : ℕ) :
    (bottom F).Rep (rear l) (slot (fun _ => 1) l) := by
  refine extract (z := fun s : Rear => s.val) (m := 0)
    (fun _ => by norm_num) measurable_subtype_coe (fun j => ?_) l
  simp_rw [rem_zero _ (t_mem j)]
  exact (bottom F).basis ⟨_,(Ioo_subset_Ico_self (t_mem j))⟩

end ThreeSat.Binomial

