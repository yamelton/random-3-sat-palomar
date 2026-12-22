module
public import ThreeSat.Blind.Relation
import all ThreeSat.Blind.Relation
public import ThreeSat.Blind.Product
import all ThreeSat.Blind.Product
@[expose] public section


/-! A weighted geometric mean for the two generating variables. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def gm (u v : ℝ) := √(√(u^3*v))

theorem gm_nn (u v : ℝ) : 0 ≤ gm u v := sqrt_nonneg _

theorem gm_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gm u v ^ 4 = u^3*v := by
  rw [gm,show 4=2*2 from rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]

theorem gm_am {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gm u v ≤ (3*u+v)/4 := by
  apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (by positivity)
  rw [gm_pow hu hv]
  have hw : 0 ≤ (u-v)^2*(81*u^2+14*u*v+v^2) := by positivity
  linarith only [hw]

theorem gm_mul {u v w y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hy : 0 ≤ y) :
    gm (u*w) (v*y) = gm u v * gm w y := by
  have he : gm (u*w) (v*y)^4 = (gm u v * gm w y)^4 := by
    rw [gm_pow (mul_nonneg hu hw) (mul_nonneg hv hy),mul_pow (gm u v),gm_pow hu hv,gm_pow hw hy]
    ring
  exact (pow_left_inj₀ (gm_nn _ _) (mul_nonneg (gm_nn _ _) (gm_nn _ _))
    (show (4:ℕ) ≠ 0 by decide)).mp he

theorem gm_diag {u : ℝ} (hu : 0 ≤ u) : gm u u = u := by
  apply (pow_left_inj₀ (gm_nn _ _) hu (show (4:ℕ) ≠ 0 by decide)).mp
  rw [gm_pow hu hu,pow_succ u 3]

theorem gm_scale {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    gm (c*u) (c*v) = c*gm u v := by rw [gm_mul hc hc hu hv,gm_diag hc]

def guardCost : ℝ := 1 / 10000000
def weight2 (t p : ℝ) := gm (h t) (h p) + guardCost*h t
def back (t : ℝ) := (1-t)*(1-γ*t)
def scale (t p : ℝ) := gm (back t) (back p)

theorem guard_pos : 0 < guardCost := by norm_num [guardCost]

theorem back_ok {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : back t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr ht.2)
      (sub_nonneg.mpr (mul_le_one₀ γ_lt_one.le ht.1 ht.2)),
    mul_le_one₀ (sub_le_self _ ht.1) (sub_nonneg.mpr (mul_le_one₀ γ_lt_one.le ht.1 ht.2))
      (sub_le_self _ (mul_nonneg γ_pos.le ht.1))⟩

theorem scale_ok' {t p : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    scale t p ∈ Icc (0:ℝ) 1 :=
  ⟨gm_nn _ _, (gm_am (back_ok ht).1 (back_ok hp).1).trans
    (by linarith only [(back_ok ht).2,(back_ok hp).2])⟩

variable {t p : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)

include ht

theorem back_pos : 0 < back t :=
  mul_pos (sub_pos.mpr ht.2)
    (sub_pos.mpr (Stability.mul_mem ⟨γ_pos.le,γ_lt_one⟩ (Ico_subset_Icc_self ht)).2)

theorem back_cancel : h t * back t = 1 := div_mul_cancel₀ _ (back_pos ht).ne'

theorem weight_pos (p : ℝ) : 0 < weight2 t p :=
  add_pos_of_nonneg_of_pos (gm_nn _ _) (mul_pos guard_pos (h_pos ht))

theorem guard_le (p : ℝ) : guardCost*(1-t)⁻¹ ≤ weight2 t p :=
  le_add_of_nonneg_of_le (gm_nn _ _) (mul_le_mul_of_nonneg_left (h_compare ht).1 guard_pos.le)

theorem h_upper : h t ≤ 2/(1-t) := by
  refine (h_compare ht).2.trans ?_
  rw [div_eq_mul_inv 2]
  exact mul_le_mul_of_nonneg_right (by norm_num [γ]) (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))

include hp

theorem scale_le : (weight2 t p)⁻¹ ≤ scale t p := by
  rw [inv_le_iff_one_le_mul₀ (weight_pos ht _),mul_comm,weight2,scale,add_mul,
    ← gm_mul (h_pos ht).le (h_pos hp).le (back_pos ht).le (back_pos hp).le,
    back_cancel ht,back_cancel hp,gm_diag zero_le_one]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg guard_pos.le (h_pos ht).le) (gm_nn _ _))

end ThreeSat.Blind
