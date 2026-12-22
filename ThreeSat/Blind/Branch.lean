module
public import ThreeSat.Blind.Envelope
import all ThreeSat.Blind.Envelope
@[expose] public section


/-! A single summand of the operator and its uniform majorant. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


abbrev Triple := ℝ × ℝ × ℝ
def legalBox : Set Triple := Ico (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1
def box : Set Triple := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def major (u : Triple) := (1-u.1)⁻¹*(u.2.1⁻¹+u.2.2⁻¹)
def branch (j : Bool) (t p : ℝ) (u v : Triple) :=
  v.1^2 * (mag j v.2.1 v.2.2 (t*v.1) / den j u.2.1 u.2.2 (p*u.1) *
    weight2 (arg j v.2.1 v.2.2 (t*v.1)) (arg j u.2.1 u.2.2 (p*u.1)))
def total (t p : ℝ) (u v : Triple) := branch false t p u v + branch true t p u v
def normalized (t p : ℝ) (u v : Triple) := total t p u v / weight2 t p

variable {u v : Triple} {t p : ℝ} (hu : u ∈ legalBox) (hv : v ∈ box)
  (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)

include hu

theorem box_mem : u ∈ box :=
  ⟨Ico_subset_Icc_self hu.1,Ioc_subset_Icc_self hu.2.1,Ioc_subset_Icc_self hu.2.2⟩

theorem major_pos : 0 < major u :=
  mul_pos (inv_pos.mpr (sub_pos.mpr hu.1.2))
    (add_pos (inv_pos.mpr hu.2.1.1) (inv_pos.mpr hu.2.2.1))

theorem major_le_one : u.2.1⁻¹+u.2.2⁻¹ ≤ major u :=
  le_mul_of_one_le_left (add_nonneg (inv_nonneg.mpr hu.2.1.1.le) (inv_nonneg.mpr hu.2.2.1.le))
    (one_le_inv₀ (sub_pos.mpr hu.1.2) |>.mpr (sub_le_self _ hu.1.1))

theorem prior_mul (hp : p ∈ Icc (0:ℝ) 1) : p*u.1 ∈ Ico (0:ℝ) 1 := by
  rw [mul_comm]; exact Stability.mul_mem hu.1 hp

theorem den_bound (hp : p ∈ Icc (0:ℝ) 1) (j : Bool) :
    (den j u.2.1 u.2.2 (p*u.1))⁻¹ ≤ major u :=
  (den_inv_le (prior_mul hu hp) hu.2.1 hu.2.2 j).trans (major_le_one hu)

theorem low_bound (hp : p ∈ Icc (0:ℝ) 1) (j : Bool) :
    h (arg j u.2.1 u.2.2 (p*u.1)) / den j u.2.1 u.2.2 (p*u.1) ≤ 2*major u := by
  have hh := box_mem hu
  refine (low_h_le hh.2.1 hh.2.2 (prior_mul hu hp) j hu.2.2.1).trans ?_
  rw [major,← mul_assoc]
  have hw : (1-p*u.1)⁻¹ ≤ (1-u.1)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr hu.1.2)
      (sub_le_sub_left (mul_le_of_le_one_left hu.1.1 hp.2) 1)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num))
    (le_add_of_nonneg_left (inv_nonneg.mpr hu.2.1.1.le)) (inv_nonneg.mpr hu.2.2.1.le)
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hu.1.2.le)))

include hv ht hp

theorem branch_nn (j : Bool) : 0 ≤ branch j t p u v := by
  have hh := box_mem hu
  have hs := Stability.mul_mem ht hv.1
  rcases hv.2.2.1.eq_or_lt with he|he
  · simp [branch,mag,det,← he]
  exact mul_nonneg (sq_nonneg _)
    (mul_nonneg (div_nonneg (mag_nn hv.2.1 hv.2.2 hs _)
      (den_nn hh.2.1 hh.2.2 (prior_mul hu (Ico_subset_Icc_self hp)) _))
      (weight_pos (arg_ok hv.2.1 hv.2.2 hs he _) _).le)

theorem branch_le (j : Bool) : (1-t)*branch j t p u v ≤ 6*major u := by
  have hh := box_mem hu
  have hs := Stability.mul_mem ht hv.1
  have hq := Ico_subset_Icc_self hp
  have hw := prior_mul hu hq
  have hst := mul_le_of_le_one_right ht.1 hv.1.2
  have hd := den_pos hh.2.1 hh.2.2 hw hu.2.2.1 j
  have hl := h_pos (arg_ok hh.2.1 hh.2.2 hw hu.2.2.1 j)
  rcases hv.2.2.1.eq_or_lt with he|he
  · simp [branch,mag,det,← he,(major_pos hu).le]
  have hx := h_pos (arg_ok hv.2.1 hv.2.2 hs he j)
  let m := (1-t)*mag j v.2.1 v.2.2 (t*v.1)
  let D := den j u.2.1 u.2.2 (p*u.1)
  let H := h (arg j v.2.1 v.2.2 (t*v.1))
  let L := h (arg j u.2.1 u.2.2 (p*u.1))
  have hm : 0 ≤ m := mul_nonneg (sub_nonneg.mpr ht.2.le) (mag_nn hv.2.1 hv.2.2 hs j)
  have hc : m * H * D⁻¹ ≤ 2 * major u :=
    mul_le_mul (mag_h_le hv.2.1 hv.2.2 hs j hst)
      (den_bound hu hq j) (inv_nonneg.mpr hd.le) (by norm_num)
  have hf : m * (L / D) ≤ 2 * major u := by
    apply (mul_le_of_le_one_left (div_nonneg hl.le hd.le) (mag_le hv.2.1 hv.2.2 hs j hst)).trans
    exact low_bound hu hq j
  have hg : gm H L + guardCost*H ≤ 2*H + L := by
    unfold guardCost
    linarith only [gm_am hx.le hl.le,hx,hl,show H=h _ from rfl,show L=h _ from rfl]
  have hp0 : 0 ≤ gm H L + guardCost*H :=
    add_nonneg (gm_nn _ _) (mul_nonneg guard_pos.le hx.le)
  calc
    _ = v.1^2 * (m / D * (gm H L + guardCost*H)) := by
      unfold branch weight2 m D H L
      ring
    _ ≤ m / D * (gm H L + guardCost*H) :=
      mul_le_of_le_one_left (mul_nonneg (div_nonneg hm hd.le) hp0)
        (pow_le_one₀ hv.1.1 hv.1.2)
    _ ≤ m / D * (2*H + L) := mul_le_mul_of_nonneg_left hg (div_nonneg hm hd.le)
    _ ≤ _ := by simp only [div_eq_mul_inv] at hf ⊢; linarith only [hf,hc]

theorem normalized_bound : normalized t p u v ∈ Icc (0:ℝ) (120000000*major u) := by
  have hw := weight_pos ht p
  refine ⟨div_nonneg (add_nonneg (branch_nn hu hv ht hp _) (branch_nn hu hv ht hp _)) hw.le,?_⟩
  apply (div_le_iff₀ hw).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left (guard_le ht p)
    (mul_nonneg (by norm_num) (major_pos hu).le))
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht.2),mul_comm]
  unfold total guardCost
  linarith only [branch_le hu hv ht hp false,branch_le hu hv ht hp true]

end ThreeSat.Blind

