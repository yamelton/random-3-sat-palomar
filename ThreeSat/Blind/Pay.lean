module
public import ThreeSat.Blind.Maps
import all ThreeSat.Blind.Maps
public import ThreeSat.Blind.Product
import all ThreeSat.Blind.Product
@[expose] public section


/-! Generating the moments after the variable update on either branch. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def orient (b : Bool) (z : Duo) := if b then z.swap else z

def pay (b : Bool) (t p : ℝ) (z : Duo) :=
  bias (orient b z) * probe t p (output (orient b z))

@[fun_prop] theorem orient_m (b : Bool) : Measurable (orient b) := by
  cases b
  · exact measurable_id
  · exact measurable_swap
@[fun_prop] theorem pay_m (b : Bool) (t p : ℝ) : Measurable (pay b t p) :=
  (bias_m.comp (orient_m b)).mul ((probe_m _ _).comp (output_m.comp (orient_m b)))

theorem orient_Z (b : Bool) (z : Duo) : Z (orient b z) = Z z := by
  cases b <;> simp [Z,orient,mul_comm]
theorem orient_z0 (b : Bool) (z : Duo) : z0 (orient b z) = z0 z := by
  cases b <;> simp [z0_eq,orient,mul_comm]

theorem den_eq (b : Bool) (A B t : ℝ) :
    den b A B t = 1-(1-A)*(1-B) - main b A B*t := by
  cases b <;> simp [den,main] <;> ring

theorem orient_y (b : Bool) (z : Duo) :
    y (orient b z) = main b (post z.1) (post z.2) / Z z := by
  rw [y,orient_Z]
  cases b <;> simp [orient,main,post]

theorem orient_u (b : Bool) (z : Duo) :
    baseU (orient b z) = main b (pre z.1) (pre z.2) / z0 z := by
  rw [baseU_eq,orient_z0]
  cases b <;> simp [orient,main,pre]

theorem den_post (b : Bool) (t : ℝ) (z : Duo) :
    den b (post z.1) (post z.2) t = Z z * (1-t*y (orient b z)) := by
  have he : Z z * y (orient b z) = main b (post z.1) (post z.2) := by
    have hh := Z_y (orient b z)
    rw [orient_Z] at hh
    rw [hh]
    cases b <;> simp [orient,main,post]
  rw [den_eq,mul_sub (Z z),mul_one,mul_left_comm (Z z) t,he,mul_comm t]
  simp only [post,sub_sub_cancel,Z]

theorem den_pre (b : Bool) (p : ℝ) (z : Duo) :
    den b (pre z.1) (pre z.2) p = z0 z * (1-p*baseU (orient b z)) := by
  rw [den_eq,orient_u,mul_sub (z0 z),mul_one,mul_left_comm (z0 z) p,
    mul_div_cancel₀ _ (z0_pos z).ne',mul_comm p]
  simp only [pre,sub_sub_cancel,z0_eq]

theorem pay_eq (b : Bool) (t p : ℝ) (z : Duo) :
    pay b t p z =
      raw b (post z.1) (post z.2) t / den b (pre z.1) (pre z.2) p := by
  change bias _ * (y (orient b z) ^ 2 / (1-t*y (orient b z)) /
    (1-p*baseU (orient b z))) = _
  rw [bias,orient_Z,orient_z0,raw,den_post,den_pre]
  rcases (Z_nn z).eq_or_lt with he|he
  · rw [← he,zero_div,zero_mul,zero_mul,div_zero,zero_div]
  rw [orient_y,div_pow,div_mul_eq_div_div,div_mul_eq_div_div]
  field_simp [he.ne',(z0_pos z).ne']

variable {E D : Experiment} {P : Process} {t p : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)
include ht hp

theorem pay_bound (b : Bool) (z : Duo) : |pay b t p z| ≤ ceiling t p * xGap z.1 := by
  have he := probe_ok ht hp (output (orient b z))
  rw [pay,abs_of_nonneg (mul_nonneg (bias_nn _) he.1),mul_comm]
  refine mul_le_mul he.2 ?_ (bias_nn _) (he.1.trans he.2)
  rw [bias,orient_Z,orient_z0,xGap,← one_div,z0_eq]
  exact div_le_div₀ zero_le_one (sub_le_self _
    (mul_nonneg (Xr _).1 (Xr _).1)) (xp _)
    (sub_le_sub_left (mul_le_of_le_one_right (xr _).1 (xr _).2.le) 1)

theorem pay_int (b : Bool) (E D : Experiment) : Integrable (pay b t p) (E.law.prod D.law) :=
  ((E.finite.comp_fst D.law).const_mul (ceiling t p)).mono' (pay_m _ _ _).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact pay_bound ht hp b z)

theorem pay_read (h : E.Calibrated) (he : E.prior = P.data.μ.map lack) :
    (∫ z, pay false t p z ∂E.law.prod E.law) = read (update h he) t p :=
  (bias_read bias_m bias_nn output_m (read_mean ht hp (update h he))).eq

end ThreeSat.Blind
