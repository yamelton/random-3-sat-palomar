module
public import ThreeSat.Blind.Pay
import all ThreeSat.Blind.Pay
@[expose] public section


/-! The two inserted signs. The part that is affine in the incoming
posterior vanishes by calibration. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def append (z : Duo) (w : Point) : Duo := (join (z.1,w),z.2)
def prefactor (b : Bool) (t p : ℝ) (z : Duo) :=
  mag b (post z.1) (post z.2) t / den b (pre z.1) (pre z.2) p
def high (b : Bool) (t : ℝ) (z : Duo) := arg b (post z.1) (post z.2) t
def low (b : Bool) (p : ℝ) (z : Duo) := arg b (pre z.1) (pre z.2) p

def transfer (F : ℝ → ℝ → ℝ) (b : Bool) (t p : ℝ) (z : Duo) :=
  prefactor b t p z * F (high b t z) (low b p z)

variable {E : Experiment} {t p : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)
  (b : Bool) (z : Duo)

theorem low_ok (hp : p ∈ Ico (0:ℝ) 1) (b : Bool) (z : Duo) :
    low b p z ∈ Ico (0:ℝ) 1 :=
  arg_ok (Ioc_subset_Icc_self (pre_ok _)) (Ioc_subset_Icc_self (pre_ok _)) hp
    (pre_ok _).1 _

theorem prefactor_nonneg (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)
    (b : Bool) (z : Duo) : 0 ≤ prefactor b t p z :=
  div_nonneg (mag_nn (post_ok _) (post_ok _) ht _)
    (den_nn (Ioc_subset_Icc_self (pre_ok _)) (Ioc_subset_Icc_self (pre_ok _)) hp _)

theorem high_ok (ht : t ∈ Ico (0:ℝ) 1) (b : Bool) (z : Duo) :
    mag b (post z.1) (post z.2) t = 0 ∨ high b t z ∈ Ico (0:ℝ) 1 := by
  rcases (post_ok z.2).1.eq_or_lt with he|he
  · left; simp [mag,det,← he]
  exact Or.inr (arg_ok (post_ok _) (post_ok _) ht he _)

def slopeCoeff (b : Bool) (t p : ℝ) (z : Duo) :=
  linear b (post z.1) (post z.2) t / den b (pre z.1) (pre z.2) p

def signal (b : Bool) (t p : ℝ) (z : Duo) (w : Point) :=
  (X w-x w) / (1-low b p z*x w)

include ht hp

theorem append_eq (w : Point) :
    pay b t p (append z w) =
      pay b t p z / (1-low b p z*x w) +
      slopeCoeff b t p z * (X w/(1-low b p z*x w)) +
      prefactor b t p z * probe (high b t z) (low b p z) w := by
  have he := den_factor (Ioc_subset_Icc_self (pre_ok z.1))
    (Ioc_subset_Icc_self (pre_ok z.2)) hp (pre_ok z.2).1 b (x w)
  rw [pay_eq,pay_eq]
  simp only [append,join_post,join_pre]
  rw [show post w = 1-X w from rfl,show pre w = 1-x w from rfl,
    raw_expansion (post_ok z.1) (post_ok z.2) ht b (Xr w),he]
  unfold low high slopeCoeff prefactor probe
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem append_diff (w : Point) :
    pay b t p (append z w) - pay b t p (append z (reset w)) =
      slopeCoeff b t p z * signal b t p z w +
      prefactor b t p z * (probe (high b t z) (low b p z) w -
        probe (high b t z) (low b p z) (reset w)) := by
  rw [append_eq ht hp,append_eq ht hp,signal,show x (reset w) = x w from rfl,
    show X (reset w) = x w from rfl]
  ring

omit ht in
theorem signal_mean (h : E.Calibrated) :
    Mean E.law (signal b t p z) 0 := by
  let f (u : Msg) := (1-low b p z*u.val)⁻¹
  have hf : Measurable f := by unfold f; fun_prop
  have hi : Integrable f E.prior := by
    refine bounded' hf (b := (1-low b p z)⁻¹) (fun u => ?_)
    have hl := low_ok hp b z
    refine ⟨inv_nonneg.mpr (denom hl (Ico_subset_Icc_self u.2)).le,?_⟩
    unfold f
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr hl.2)
      (sub_le_sub_left (mul_le_of_le_one_right hl.1 u.2.2.le) 1)
  exact (general h hf hi).congr fun w => by rw [signal,div_eq_mul_inv]; rfl

theorem insert_mean (h : E.Calibrated) :
    Mean E.law (fun w => pay b t p (append z w) - pay b t p (append z (reset w)))
      (transfer (incTest E) b t p z) := by
  have he := (signal_mean (t := t) hp b z h).scale (slopeCoeff b t p z)
  rcases high_ok ht b z with hz|hh
  · have hc : prefactor b t p z = 0 := by rw [prefactor,hz,zero_div]
    exact he.congr (fun w => by rw [append_diff ht hp,hc,zero_mul,add_zero])
      (by rw [transfer,hc,zero_mul,mul_zero])
  have hl := low_ok hp b z
  have hw := (read_mean hh hl E).sub (mean_pull reset_m
    (show E.law.map reset = (diag E).law from rfl) (read_mean hh hl _))
  exact (he.add (hw.scale (prefactor b t p z))).congr (fun w => (append_diff ht hp b z w).symm)
    (by rw [mul_zero,zero_add]; rfl)

end ThreeSat.Blind

