module
public import ThreeSat.Propagation.Plan
import all ThreeSat.Propagation.Plan
@[expose] public section


/-! Propagating the signed approximation and an absolute error along
the Poisson recurrence. The normalization is postponed until the end. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Propagation

open ThreeSat.Tree ThreeSat.Quadrature


theorem upper (x : ℤ) {y : ℤ} (hy : 0 < y) : (x:ℝ)/y ≤ roundUp x y := by
  have he := (abs_le.mp (ediv_bound x y hy)).2
  rw [roundUp,Int.cast_add,Int.cast_one]
  linarith

theorem up_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ roundUp x y :=
  add_nonneg (Int.ediv_nonneg hx hy) (by decide)

namespace Plan
variable {A : Plan} {T : Operator}

noncomputable def power (A : Plan) (T : Operator) (f : ℝ → ℝ) (n : ℕ) :=
  (A.scale:ℝ) * (A.rate^n / n.factorial) * (T^[n] f 1)

def Approx (A : Plan) (T : Operator) (n : ℕ) (v : Vec) (e : ℤ) : Prop :=
  ∀ {f M}, 0 < M → Test f M → |A.power T f n-A.grid.dot v f| ≤ (e:ℝ)*M

theorem initial (h : A.Models T) : A.Approx T 0 #[A.scale] 0 := by
  intro f M _ _
  simp [power,Grid.dot_start _ h.good]

theorem power_step (A : Plan) (T : Operator) (f : ℝ → ℝ) (n : ℕ) :
    A.power T f (n+1) = A.rate / ((n:ℝ)+1) * A.power T (T f) n := by
  rw [power,power,Function.iterate_succ_apply,pow_succ,Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem scalar_step {s r b x u v y z ε d c e M : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hu : r ≤ b) (hM : 0 ≤ M)
    (ha : b * (ε+d/s) + c ≤ e)
    (h₁ : |x-u| ≤ ε*M) (h₂ : |s*u-v| ≤ d*M)
    (h₃ : |r/s*v-y| ≤ c*M) (hz : z = r*x) :
    |z-y| ≤ e*M := by
  have hh : |r*x-r/s*v| ≤ b*(ε+d/s)*M := by
    rw [show r*x-r/s*v=r*((x-u)+(s*u-v)/s) by field_simp; ring,
      abs_mul,abs_of_nonneg hr,mul_assoc]
    refine mul_le_mul hu ?_ (abs_nonneg _) (hr.trans hu)
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos hs,add_mul,div_mul_eq_mul_div]
    exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ hs.le)
  rw [hz,show r*x-y=r*x-r/s*v+(r/s*v-y) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hh h₃).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ha hM

theorem next_approx (h : A.Models T) {n : ℕ} {v : Vec} {e : ℤ} (he : A.Approx T n v e) :
    A.Approx T (n+1) (A.next v n) (A.increase n v e) := by
  intro f M hz hf
  have ha := he hz (h.stable hf)
  have hb := h.transport v hf
  have hc := h.rounding v n hf
  have hs : (0:ℝ) < A.scale := by exact_mod_cast h.pos
  refine scalar_step hs (div_nonneg h.rpos (by positivity))
    (div_le_div_of_nonneg_right h.rle (by positivity)) hz.le
    ?_ ha hb hc (A.power_step T f n)
  rw [increase,Int.cast_add,Int.cast_natCast]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (upper _ (by positivity))
  push_cast
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right (upper _ h.pos) _) (by norm_num)) (by positivity)

end Plan

end ThreeSat.Propagation
