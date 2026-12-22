module
public import CertifiedDecision
public import ThreeSat.Packet.Regular
import all ThreeSat.Packet.Regular
public meta import ThreeSat.Packet.Regular
public import ThreeSat.Packet.Verify
import all ThreeSat.Packet.Verify
public meta import ThreeSat.Packet.Verify
@[expose] public section


/-! Elementary bounds past the last sampled patch. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

def snug (N : Nodes) :=
  rangeAll N.size fun i =>
    let m := read N i
    decide (m.coeff*m.degree ≤ 10^9*prec ∧ m.coeff*m.angle ≤ 2*prec^2)

theorem snug_left : snug left = true := by record_decision

variable {N : Nodes} {x : ℝ} {i : ℕ}

theorem snug_ok (h : snug N = true) (hi : i < N.size) :
    s N i * deg N i ≤ 10^9 ∧ s N i * amp N i ≤ 2 := by
  simp only [snug,rangeAll,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  rw [s,amp,deg,div_mul_eq_mul_div,div_mul_div_comm,div_le_iff₀ prec_pos',
    div_le_iff₀ (mul_pos prec_pos' prec_pos'),← sq]
  exact ⟨by exact_mod_cast (h _ hi).1,by exact_mod_cast (h _ hi).2⟩

theorem power_gap {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) (hn : 1 ≤ n) :
    |base true n y| ≤ n*(1-y) := by
  have hh : y^n ≤ y := by simpa using pow_le_pow_of_le_one hy.1 hy.2 hn
  have hv := one_add_mul_le_pow (a:=y-1) (by linarith [hy.1]) n
  rw [show 1+(y-1)=y by ring] at hv
  rw [base,if_pos rfl,abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [hv,hy.2]

theorem y_ok (hx : 0 ≤ x) : 1-exp (-x) ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)),sub_le_self _ (exp_pos _).le⟩

theorem left_term (h : shape true N = true) (v : snug N = true) (hi : i < N.size)
    (hx : 0 ≤ x) :
    s N i * |base true (deg N i) (1-exp (-x))| ≤ 10^9*exp (-x) := by
  have hd : 2 ≤ deg N i := ((shape_ok h).2.2 i hi).1
  refine (mul_le_mul_of_nonneg_left (power_gap (y_ok hx) _ (by omega))
    (s_pos h hi).le).trans ?_
  rw [← mul_assoc,sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right (snug_ok v hi).1 (exp_pos _).le

theorem left_cost (h : shape true N = true) (v : snug N = true) (b : Bool)
    (hx : 0 ≤ x) : |rule true N b (1-exp (-x))| ≤ 4*10^11*exp (-x) := by
  have ht (i) (hi : i ∈ range N.size) :
      |coef N b i * base true (deg N i) (1-exp (-x))| ≤ 2*(10^9*exp (-x)) := by
    have hu := mem_range.mp hi
    have hp : coef N b i ≤ 2*s N i := by
      have hh := ((shape_ok h).2.2 _ hu).2.2.2.1
      have he := s_pos h hu
      have hm := mul_le_mul_of_nonneg_left (snug_ok v hu).2 he.le
      simp only [coef,w]
      cases b
      · change s N i^2 ≤ 2*s N i
        have : s N i ≤ 1 := hh
        nlinarith
      · change s N i^2*amp N i ≤ 2*s N i; linarith only [hm]
    rw [abs_mul,abs_of_pos (coef_mem h hu b).1]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (left_term h v hu hx) (by norm_num))
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have hc : (N.size:ℝ) ≤ 200 := by exact_mod_cast (shape_ok h).2.1
  linarith only [mul_le_mul_of_nonneg_right hc (exp_pos (-x)).le]

theorem right_cost (h : shape false N = true) (b : Bool) (hx : 0 ≤ x) :
    |rule false N b (1-exp (-x))| ≤ 2*10^10 := by
  have ht (i) (hi : i ∈ range N.size) :
      |coef N b i * base false (deg N i) (1-exp (-x))| ≤ 10^8 := by
    have hc := coef_mem h (mem_range.mp hi) b
    have hw := y_ok hx
    rw [abs_mul,abs_of_pos hc.1,base,if_neg (by decide),abs_of_nonneg (pow_nonneg hw.1 _)]
    exact (mul_le_of_le_one_right hc.1.le (pow_le_one₀ hw.1 hw.2)).trans hc.2
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  linarith only [show (N.size:ℝ) ≤ 200 by exact_mod_cast (shape_ok h).2.1]

theorem decay (n : ℕ) (hx : x ≤ -(n:ℝ)) : exp x ≤ ((271/100:ℝ)^n)⁻¹ := by
  rw [← neg_neg x,exp_neg]
  apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
  have he := exp_le_exp.mpr (show (n:ℝ)*1 ≤ -x by linarith)
  rw [exp_nat_mul] at he
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 271/100)
    (by linarith [Real.exp_one_gt_d9] : (271:ℝ)/100 ≤ exp 1) n).trans he

theorem neg26 (hx : x ≤ -26) : exp x ≤ 6/10^12 :=
  (decay 26 (by norm_num; exact hx)).trans (by norm_num)

theorem neg28 (hx : x ≤ -28) : exp x ≤ 8/10^13 :=
  (decay 28 (by norm_num; exact hx)).trans (by norm_num)

theorem neg56 (hx : x ≤ -56) : exp x ≤ 6/10^25 :=
  (decay 56 (by norm_num; exact hx)).trans (by norm_num)

end ThreeSat.Packet

