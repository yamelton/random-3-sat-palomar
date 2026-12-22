module
public import ThreeSat.Radar.Regular
import all ThreeSat.Radar.Regular
@[expose] public section


/-! No interpolation is needed beyond the last lattice patch. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

variable {p : Beam} {L : Nodes} {a : Bool} {A : Chart} {x : ℝ}

theorem model_bound (hp : fits L.size p = true) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ i < L.size, |input a L i (1-exp (-x))*mode a x| ≤ c) :
    ‖model a L p (1-exp (-x))*mode a x‖ ≤ 32*c := by
  rw [model,sum_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans ((sum_mul _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (mat_limit hp) hc)))
  intro i hi
  rw [mul_assoc,← Complex.ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hu i (mem_range.mp hi)) (norm_nonneg _)

theorem signal_decay (hp : fits L.size p = true) {u v : ℝ} (hv : 0 ≤ v)
    (hm : ‖model a L p (1-exp (-x))*mode a x‖ ≤ u)
    (hr : ‖response a p x‖ ≤ v) :
    ‖diff a L p x‖ ≤ u+5*v := by
  have he := eta_range hp
  refine (norm_sub_le ..).trans (add_le_add hm ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
  exact mul_le_mul he.2 hr (norm_nonneg _) (by norm_num)

theorem norm_wave (a : Bool) (p : Beam) (x : ℝ) :
    ‖Complex.exp (-(x:ℂ)*exponent a p)‖ = exp (-x * (exponent a p).re) := by
  simp [Complex.norm_exp,Complex.mul_re]

theorem far_left (hp : fits left.size p = true) (hx : 56 ≤ x) :
    ‖diff true left p x‖ ≤ 5/10^12 := by
  have he := neg56 (by linarith : -x ≤ -56)
  have hw : ‖response true p x‖ ≤ 9/10^13 := by
    have hu := mul_le_mul_of_nonpos_left (exp_bound true hp).1.1 (by linarith : -x ≤ 0)
    have h₁ := neg28 (by linarith only [hu,hx] : -x*(exponent true p).re ≤ -28)
    rw [response,if_pos rfl]
    apply (norm_sub_le _ _).trans
    rw [norm_wave,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    linarith only [he,h₁]
  have hm : ‖model true left p (1-exp (-x))*mode true x‖ ≤ 32*(6/10^16) := by
    refine model_bound hp (by norm_num) (fun i hi => ?_)
    rw [mode,if_pos rfl,mul_one,input,abs_mul,abs_of_pos (s_pos form_left hi)]
    exact (left_term form_left snug_left hi (by linarith)).trans (by linarith only [he])
  exact (signal_decay hp (by norm_num) hm hw).trans (by norm_num)

theorem far_right (hp : fits right.size p = true) (hx : 26 ≤ x) :
    ‖diff false right p x‖ ≤ 2/10^15 := by
  have he := neg26 (by linarith : -x ≤ -26)
  have hw : ‖response false p x‖ ≤ 2/10^17 := by
    have ht : 3/2 ≤ (exponent false p).re := by
      change 3/2 ≤ ((p.key.1+3:ℕ):ℝ)/2; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) p.key.1]
    have hu := mul_le_mul_of_nonpos_left ht (by linarith : -x ≤ 0)
    rw [response,if_neg (by decide),sub_zero,norm_wave]
    exact (decay 39 (by norm_num; linarith only [hx,hu])).trans (by norm_num)
  have hm : ‖model false right p (1-exp (-x))*mode false x‖ ≤ 32*(2/10^19) := by
    refine model_bound hp (by norm_num) (fun i hi => ?_)
    obtain ⟨_,_,hs,hu,_⟩ := (shape_ok form_right).2.2 i hi
    have ht : s right i ≤ 4000 := hu
    have hh := y_ok (show 0 ≤ x by linarith)
    rw [mode,if_neg (by decide),input,base,if_neg (by decide),abs_of_pos]
    · have hp' := mul_le_of_le_one_right hs.le (pow_le_one₀ (n:=deg right i) hh.1 hh.2)
      exact (mul_le_mul (hp'.trans ht) (mul_self_le_mul_self (exp_pos _).le he)
        (by positivity) (by norm_num)).trans (by norm_num)
    · have : 0 < 1-exp (-x) := by linarith only [he]
      positivity
  exact (signal_decay hp (by norm_num) hm hw).trans (by norm_num)

def nodes (a : Bool) := if a then left else right

theorem form (a : Bool) : shape a (nodes a) = true := by
  cases a
  · exact form_right
  · exact form_left

theorem all_real (hr : ready (nodes a).size A = true)
    (ht : run a (nodes a) A = true) (hx : 0 ≤ x) :
    ∑ i ∈ range A.size, ‖diff a (nodes a) (beam A i) x‖^2 ≤ err a ^ 2 := by
  rcases le_total x (limit a) with h|h
  · exact interior (form a) hr ht ⟨hx,h⟩
  let c : ℝ := if a then 5/10^12 else 2/10^15
  have he (i : ℕ) (hi : i ∈ range A.size) :
      ‖diff a (nodes a) (beam A i) x‖^2 ≤ c^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have hp := fit hr (mem_range.mp hi)
    cases a
    · exact far_right hp (by simpa [limit] using h)
    · exact far_left hp (by simpa [limit] using h)
  apply (sum_le_sum he).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (show (A.size:ℝ) ≤ 12000 by exact_mod_cast size_bound hr) (sq_nonneg _)).trans
  cases a <;> norm_num [c,err]

end ThreeSat.Radar

