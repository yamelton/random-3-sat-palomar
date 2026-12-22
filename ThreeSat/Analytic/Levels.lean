module
public import ThreeSat.Analytic.Derivative
import all ThreeSat.Analytic.Derivative
public import ThreeSat.Coordinate.Tighter
import all ThreeSat.Coordinate.Tighter
@[expose] public section


/-! Continuation of the real exponent and of its exponential remainder. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

def width : ℝ := 9/20
theorem width_pos : 0 < width := by norm_num [width]
theorem width_mem : strip width ∈ 𝓝 (0:ℂ) := by
  exact mem_of_superset ((isOpen_lt (Complex.continuous_im.abs) continuous_const).mem_nhds
    (show (0:ℂ) ∈ {z : ℂ | |z.im| < width} by simpa using width_pos))
      (fun z hz => show |z.im| ≤ width from le_of_lt hz)

structure Safe (E : Experiment) (r : ℝ≥0) : Prop where
  inv : Coordinate.inv E ≤ 142/100
  rate : 2*(r:ℝ) ≤ 13

theorem safe_warning {E : Experiment} {P : Process} [P.data.Bounds] (hp : E.prior = P.data.ν)
    (hu : 2*(P.rate:ℝ) ≤ β) : Safe E.warning P.rate :=
  ⟨inv_cap hp,hu.trans (by norm_num [β])⟩

theorem Safe.same {E D : Experiment} {r : ℝ≥0} (hs : Safe E r)
    (hp : D.prior = E.prior) : Safe D r := ⟨(inv_same hp).trans_le hs.inv,hs.rate⟩

def residue (x y : ℂ) := Complex.exp x - Complex.exp y - (x-y)*Complex.exp y

namespace Motion
variable (m : Motion)

def avg (E : Experiment) (z : ℂ) := (m.M E z + m.mirror.M E z)/2
def value (E : Experiment) (r : ℝ≥0) (z : ℂ) := (2*(r:ℂ))*(m.avg E z-1)
def cost (E D : Experiment) (r : ℝ≥0) (z : ℂ) := residue (m.value E r z) (m.value D r z)

theorem val_eq (E : Experiment) (r : ℝ≥0) (x : ℝ) :
    m.value E r x = ((2*(r:ℝ)*((m.M E x).re-1):ℝ):ℂ) := by
  rw [value,avg,M_mirror,Complex.add_conj]
  push_cast
  ring

theorem value_diff (E : Experiment) (r : ℝ≥0) : DifferentiableOn ℂ (m.value E r) (strip width) :=
  ((((m.M_diff E).add (m.mirror.M_diff E)).div_const _).sub_const _).const_mul _

theorem cost_diff (E D : Experiment) (r : ℝ≥0) :
    DifferentiableOn ℂ (m.cost E D r) (strip width) := by
  have he := m.value_diff E r
  have hd := m.value_diff D r
  exact (he.cexp.sub hd.cexp).sub ((he.sub hd).mul hd.cexp)

theorem tangent {E D : Experiment} {r : ℝ≥0} (he : m.value E r 0 = m.value D r 0) :
    m.cost E D r 0 = 0 ∧ deriv (m.cost E D r) 0 = 0 := by
  have hu := ((m.value_diff E r).differentiableAt width_mem).hasDerivAt
  have hv := ((m.value_diff D r).differentiableAt width_mem).hasDerivAt
  refine ⟨by simp [cost,residue,he],?_⟩
  apply HasDerivAt.deriv
  convert! (hu.cexp.sub hv.cexp).sub ((hu.sub hv).mul hv.cexp) using 1
  simp only [Pi.sub_apply,he]
  ring

variable {E D : Experiment} {r : ℝ≥0} {z : ℂ}

theorem avg_le (h : Safe E r) (hz : z ∈ strip width) : ‖m.avg E z‖ ≤ 142/100 := by
  have hw : z ∈ strip (19/40) := le_trans (show |z.im| ≤ width from hz) (show width ≤ 19/40 by norm_num [width])
  rw [avg,norm_div,Complex.norm_ofNat]
  linarith only [norm_add_le (m.M E z) (m.mirror.M E z),m.M_le hw E,m.mirror.M_le hw E,h.inv]

theorem val_norm (h : Safe E r) (hz : z ∈ strip width) : ‖m.value E r z‖ ≤ 32 := by
  rw [value,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg]
  have hw : ‖m.avg E z-1‖ ≤ 142/100+1 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_left (m.avg_le h hz) _)
  exact (mul_le_mul h.rate hw (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem exp_bound (h : Safe E r) (hz : z ∈ strip width) :
    ‖Complex.exp (m.value E r z)‖ ≤ 500 := by
  have he : (m.value E r z).re ≤ 6 := by
    have hh := (Complex.re_le_norm _).trans (m.avg_le h hz)
    norm_num [value,Complex.mul_re,Complex.mul_im]
    linarith only [h.rate,mul_le_mul_of_nonneg_left hh r.coe_nonneg]
  rw [Complex.norm_exp]
  apply (exp_le_exp.mpr he).trans
  rw [show (6:ℝ)=(↑(6:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le _).trans (by norm_num)

theorem cost_bound (h : Safe E r) (h' : Safe D r) (hz : z ∈ strip width) :
    ‖m.cost E D r z‖ ≤ 33000 := by
  rw [cost,residue]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have he : ‖m.value E r z-m.value D r z‖ ≤ 32+32 :=
    (norm_sub_le _ _).trans (add_le_add (m.val_norm h hz) (m.val_norm h' hz))
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add (m.exp_bound h hz)
    (m.exp_bound h' hz))) (mul_le_mul he (m.exp_bound h' hz) (norm_nonneg _)
      (by norm_num))).trans (by norm_num)

end Motion
end ThreeSat.Analytic
