module
public import ThreeSat.Propagation.Run
import all ThreeSat.Propagation.Run
@[expose] public section


/-! A posteriori error bound for the full Poisson law, with an optional
second compression of the final rule. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Propagation

open ThreeSat.Tree ThreeSat.Quadrature


namespace Plan
variable {A : Plan} {T : Operator}

def rawError (A : Plan) (n : ℕ) :=
  (A.run n).budget + roundUp (2*A.scale*7^n) n.factorial

theorem raw_bound (h : A.Models T) {n : ℕ} (hn : 14 ≤ n) {f : ℝ → ℝ} {M x : ℝ}
    (hm : 0 < M) (hf : Test f M) (hs : HasSum (A.power T f) x) :
    |x-A.grid.dot (A.run n).acc f| ≤ (A.rawError n:ℝ)*M := by
  have ha := (hasSum_nat_add_iff' n).mpr hs
  have hb := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    ((A.scale:ℝ)*((7:ℝ)^n/n.factorial))).mul_right M
  have hu : (0:ℝ) < A.scale := by exact_mod_cast h.pos
  have he := ha.norm_le_of_bounded hb (fun i => by
    rw [Real.norm_eq_abs]
    refine (power_bound h hf _).trans ?_
    rw [mul_assoc (A.scale:ℝ) _ (_^i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail_coef hn i) hu.le) hm.le)
  rw [Real.norm_eq_abs] at he
  rw [rawError,Int.cast_add,add_comm,add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (he.trans ?_) (run_sum h hm hf n))
  apply mul_le_mul_of_nonneg_right _ hm.le
  refine le_trans ?_ (upper _ (by positivity))
  push_cast
  ring_nf
  exact le_rfl

def finalCheck (A : Plan) (n : ℕ) (L : Rule) (C : ℤ) :=
  check A.grid.den 66 64 (C-A.rawError n) (A.grid.rule (A.run n).acc) L

theorem final_bound (h : A.Models T) {n : ℕ} (hn : 14 ≤ n) {f : ℝ → ℝ} {M x : ℝ}
    (hm : 0 < M) (hf : Test f M) (hs : HasSum (A.power T f) x)
    {C : ℤ} {L : Rule} (ok : A.finalCheck n L C) :
    |x-eval A.grid.den L f| ≤ (C:ℝ)*M := by
  have hh := raw_bound h hn hm hf hs
  have he := check_bound h.good.1 ok hf
  rw [Grid.rule_dot,Int.cast_sub] at he
  refine (abs_sub_le _ _ _).trans ((add_le_add hh he).trans ?_)
  exact le_of_eq (by ring)

end Plan

noncomputable def average (D : ℤ) (L : Rule) (f : ℝ → ℝ) :=
  eval D L f / mass L

theorem normalized {L : Rule} {D C : ℤ} {x M m : ℝ} {f : ℝ → ℝ}
    (hp : 0 < mass L) (hx : |x| ≤ M)
    (he : |m*x-eval D L f| ≤ (C:ℝ)*M)
    (hd : |m-mass L| ≤ C) :
    |x-average D L f| ≤ (2*(C:ℝ)/mass L)*M := by
  have hpos : (0:ℝ) < mass L := by exact_mod_cast hp
  have hh := mul_le_mul hd hx (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [← abs_mul] at hh
  rw [average,sub_div' hpos.ne',abs_div,abs_of_pos hpos,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2]

theorem eval_one (D : ℤ) (L : Rule) : eval D L (fun _ => 1) = mass L := by
  simp [eval,mass,Function.comp_def]

theorem test_one : Test (fun _ => 1) 1 :=
  ⟨zero_le_one,(fun _ => 1),by fun_prop,fun _ _ => by simp,fun _ _ => by simp⟩

end ThreeSat.Propagation
