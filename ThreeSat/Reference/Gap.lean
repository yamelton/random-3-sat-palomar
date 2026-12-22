module
public import SatResidual
import all SatResidual
public import ThreeSat.Reference.Double
import all ThreeSat.Reference.Double
public import ThreeSat.Reference.Tensor
import all ThreeSat.Reference.Tensor
@[expose] public section


/-! Correctness of the larger, tail-recursive computation. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


namespace Fast

theorem weight (L : Rule) : Residual.weight L = mass L := by
  have he (R : Rule) (a : ℤ) :
      R.foldl (fun u p => u+p.2) a = a+mass R := by
    induction R generalizing a with
    | nil => simp [mass]
    | cons p R ih =>
      rw [List.foldl_cons,ih]
      simp [mass,add_assoc]
  simpa only [zero_add] using! he L 0

theorem absolute (L : Rule) : Residual.absolute L = variation L := by
  have he (R : Rule) (a : ℤ) :
      R.foldl (fun u p => u+max p.2 (-p.2)) a = a+variation R := by
    induction R generalizing a with
    | nil => simp [variation]
    | cons p R ih =>
      rw [List.foldl_cons,ih]
      simp [variation,add_assoc,abs_eq_max_neg]
  simpa only [zero_add] using! he L 0

theorem bound (D : ℤ) (n : ℕ) (L : Rule) : Residual.bound D n L = localCost D n L := by
  induction n generalizing L with
  | zero => rw [Residual.bound,absolute,localCost]
  | succ n ih =>
    rw [Residual.bound,localCost,weight,ih,abs_eq_max_neg]
    rfl

theorem estimate (D : ℤ) (n k : ℕ) (L : Rule) :
    Residual.estimate D n k L = Quadrature.cost D n k L := by
  induction k generalizing L with
  | zero => exact absolute L
  | succ k ih =>
    rw [Residual.estimate,Quadrature.cost]
    rw [bound,ih]
    rfl

theorem test {D C : ℤ} {Q R : Rule} (h : Residual.test D C Q R) : check D 42 46 C Q R := by
  simp only [Residual.test,estimate] at h
  exact h

end Fast

noncomputable def gapMoment (n : ℕ) (x : ℝ) := (1-x)^n

theorem gap_test (n : ℕ) : Test (gapMoment n) 1 := by
  refine ⟨zero_le_one,(fun z => (1-z)^n),by fun_prop,fun z hz => ?_,fun x _ => ?_⟩
  · rw [disc,Metric.mem_closedBall,dist_comm,dist_eq_norm] at hz
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp [gapMoment]

theorem power_gap (x y : ℝ) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    {e : ℝ} (he : 0 ≤ e) (h : |x-y| ≤ e*(1-x)) (n : ℕ) :
    |x^n-y^n| ≤ e := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',pow_succ',show x*x^n-y*y^n = x*(x^n-y^n)+(x-y)*y^n by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (pow_nonneg hy.1 _)]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih hx.1)
      ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy.1 hy.2.le)).trans h)).trans ?_
    exact le_of_eq (by ring)

theorem gap_mass_eq (Q : Rule) : mass (Residual.gaps den square Q) = mass Q ^ 2 := by
  rw [pow_two,← mass_cross]
  simp [mass,Residual.gaps,cross,List.map_flatMap,Function.comp_def]

noncomputable def approxGap (x y : ℝ) :=
  (Residual.rounded den square ⌊den*x⌋ ⌊den*y⌋:ℝ)/square

theorem node_at (x : ℤ) : ⌊(den:ℝ)*(x/den)⌋ = x := by
  rw [mul_div_cancel₀ _ (show (den:ℝ) ≠ 0 by exact_mod_cast den_pos.ne'),Int.floor_intCast]

theorem gap_eval (Q : Rule) (f : ℝ → ℝ) :
    average square (Residual.gaps den square Q) f = twice Q (fun x y => f (approxGap x y)) := by
  have he (p : Point) (R : Rule) :
      eval square (R.map fun q => (Residual.rounded den square p.1 q.1,p.2*q.2)) f =
        (p.2:ℝ)*eval den R (fun y => f (approxGap (p.1/den) y)) := by
    induction R with
    | nil => simp
    | cons q R ih =>
      rw [List.map_cons,eval_cons,ih,eval_cons,mul_add,Int.cast_mul,mul_assoc]
      simp only [approxGap,node_at]
  have h (R : Rule) :
      eval square (R.flatMap fun p => Q.map fun q =>
        (Residual.rounded den square p.1 q.1,p.2*q.2)) f / (mass Q:ℝ) =
      eval den R (fun x => average den Q (fun y => f (approxGap x y))) := by
    induction R with
    | nil => simp
    | cons p R ih =>
      rw [List.flatMap_cons,eval_append,add_div,ih,he,eval_cons,mul_div_assoc]
      rfl
  rw [Propagation.average,gap_mass_eq,Residual.gaps,pow_two,Int.cast_mul,← div_div,h,twice]
  rfl

end ThreeSat.Reference
