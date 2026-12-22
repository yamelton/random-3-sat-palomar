module
public import ThreeSat.Binomial.Basis
import all ThreeSat.Binomial.Basis
@[expose] public section


/-! Identification of the columns, including the affine part removed
in the first variable. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open MeasureTheory.Measure

def f1 (y : ℝ) (s : Front) : ℂ := rem s.val 1 y + 1
def g1 (y : ℝ) (i : ℕ) := ((root i*(y^(i+1)-1):ℝ):ℂ)

theorem slope_rep (F : Frame) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    (top F).Rep (f1 y) (g1 y) := by
  have hn := Complex.ofReal_ne_zero.mpr hy.1.ne'
  have he : f1 y = fun s => (y:ℂ)⁻¹*atom s (1-y) := by
    funext s
    rw [f1,← rem_step _ 0 hy,rem_zero _ hy,coeff_zero,atom,Complex.ofReal_sub,Complex.ofReal_one]
    field_simp; ring
  have hg : g1 y = fun i => (y:ℂ)⁻¹*vec y i := by
    funext i
    rw [g1,vec,pow_succ _ (i+1)]
    push_cast; field_simp
  rw [he,hg]
  exact ((top F).basis ⟨_,Ioo_subset_Icc_self hy⟩).scale _

theorem affine_rep (F : Frame) :
    (top F).Rep (fun s => coeff s.val 1 + 1) (fun i => -(root i:ℂ)) := by
  refine Bridge.Rep.limit (fun j => slope_rep F (t_mem j)) (C := 1) (fun j => ?_)
    (by simp only [coeff_one]; fun_prop) (fun s => (rem_lim _ _).add_const _) ?_
  · refine (good_bound weight_sum ?_).2
    intro i
    rw [g1,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,root_sq,sub_sq_comm]
    have hu := t_mem j
    have hh : t j ^ (i+1) ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
    exact mul_le_of_le_one_right (Info.weight_pos i).le
      (pow_le_one₀ (sub_nonneg.mpr hh) (sub_le_self _ (pow_nonneg hu.1.le _)))
  intro i
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((t_lim.pow (i+1)).sub_const 1).const_mul (root i))
  simpa [g1,Function.comp_def] using hh

theorem top_rep (F : Frame) (n : ℕ) : (top F).Rep (front n) (slot root n) := by
  refine extract (z := fun s : Front => s.val) (m := 2)
    root_le measurable_subtype_coe (fun j => ?_) n
  have hn := Complex.ofReal_ne_zero.mpr (t_mem j).1.ne'
  have he : (fun s : Front => rem s.val 2 (t j)) =
      fun s => (t j:ℂ)⁻¹*(f1 (t j) s-(coeff s.val 1+1)) := by
    funext s
    rw [f1,add_sub_add_right_eq_sub,rem_step _ _ (t_mem j)]
  have hg : ray root 0 (t j) = fun i => (t j:ℂ)⁻¹*(g1 (t j) i- -(root i:ℂ)) := by
    funext i
    simp only [ray,zero_le,if_true,Nat.sub_zero,g1,pow_succ]
    push_cast; field_simp; ring
  rw [he,hg]
  exact ((slope_rep F (t_mem j)).sub (affine_rep F)).scale _

theorem slot_eval {f : ℕ → ℂ} {w : ℕ → ℝ} {n : ℕ} (h : Good count f)
    (hj : Good count (slot w n)) :
    test count f (fun k => conj (slot w n k)) = f n * w n := by
  rw [test,count_eval (h.prod hj.conjugate),tsum_eq_single n]
  · simp [slot]
  intro i hi; simp [slot,hi.symm]

theorem front_gram (F : Frame) (m n : ℕ) :
    test F.σ (front m) (fun s => conj (front n s)) =
      if m=n then (Info.weight n:ℂ) else 0 := by
  rw [show test F.σ (front m) (fun s => conj (front n s)) = _ from
      (top_rep F m).cross (top_rep F n),slot_eval (top_rep F m).right (top_rep F n).right]
  split <;> rename_i hh
  · simp [slot,hh,← sq,← Complex.ofReal_pow,root_sq]
  simp [slot,hh]

theorem front_cancel (F : Frame) (m n : ℕ) : test F.σ (front m) (front n) = 0 :=
  (top_rep F m).cancel (top_rep F n) fun i j => F.cancel i.2 j.2

theorem rear_gram (F : Frame) (m n : ℕ) :
    test F.τ (rear m) (fun s => conj (rear n s)) = if m=n then 1 else 0 := by
  rw [show test F.τ (rear m) (fun s => conj (rear n s)) = _ from
      (bottom_rep F m).cross (bottom_rep F n),
    slot_eval (bottom_rep F m).right (bottom_rep F n).right]
  simp [slot]
theorem front_read (F : Frame) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    test F.σ (fun s => atom s (1-y)) (fun s => conj (front n s)) =
      ((Info.weight n * (y^(n+2)-y):ℝ):ℂ) := by
  refine (((top F).basis ⟨y,hy⟩).cross (top_rep F n)).trans ?_
  rw [slot_eval ((top F).gw _) (top_rep F n).right]
  change vec y n * (root n:ℂ) = _
  rw [vec,← Complex.ofReal_mul,← root_sq]
  congr 1; ring

theorem front_null (F : Frame) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    test F.σ (fun s => atom s (1-y)) (front n) = 0 :=
  ((top F).basis ⟨y,hy⟩).cancel (top_rep F n) fun i j => F.cancel i.2 j.2

theorem rear_read (F : Frame) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) :
    test F.τ (fun t => wave t.val (1-x)) (fun s => conj (rear n s)) = ((x^n:ℝ):ℂ) := by
  refine (((bottom F).basis ⟨x,hx⟩).cross (bottom_rep F n)).trans ?_
  rw [slot_eval ((bottom F).gw _) (bottom_rep F n).right]
  change ray (fun _ => 1) 0 x n * ((1:ℝ):ℂ) = _
  simp [ray]

end ThreeSat.Binomial
