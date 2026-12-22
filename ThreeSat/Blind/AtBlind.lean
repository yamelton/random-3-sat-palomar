module
public import ThreeSat.Blind.Response
import all ThreeSat.Blind.Response
@[expose] public section


/-! At the uninformative observation the normalized operator is
bounded by a convex combination of the two one-variable tests, plus
an explicitly controlled regularization term. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def response (t p : ℝ) (u v : Triple) := total t p u v * scale t p

def refCost (t p : ℝ) (z : Joint) :=
  (3*(pointI t z * back t)+pointI p z*back p)/4 + 4*guardCost*major (dataTriple z)

theorem weighted_geom {c k d e x y : ℝ} (hc : 0 ≤ c) (_hk : 0 ≤ k) (hd : 0 < d)
    (he : 0 < e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * (k^2/d^3 / e * gm x y) = gm (c*(k^2/d^3 / d*x)) (c*(k^2/e^3 / e*y)) := by
  rw [gm_scale (by positivity) (by positivity) hc,gm_mul (by positivity) (by positivity) hx hy]
  congr 2
  apply (pow_left_inj₀ (by positivity) (gm_nn _ _) (show (4:ℕ) ≠ 0 by decide)).mp
  rw [gm_pow (by positivity) (by positivity)]
  field_simp

variable {u v : Triple} {t p : ℝ} (hu : u ∈ legalBox)
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)

include hu ht

theorem gain_nn (j : Bool) : 0 ≤ gain j t u := by
  have hh := box_mem hu
  have hs := prior_mul hu (Ico_subset_Icc_self ht)
  exact mul_nonneg (sq_nonneg _)
    (mul_nonneg (div_nonneg (mag_nn hh.2.1 hh.2.2 hs _)
      (den_nn hh.2.1 hh.2.2 hs _)) (h_pos (arg_ok hh.2.1 hh.2.2 hs hu.2.2.1 _)).le)

include hp

theorem diagonal_guard (j : Bool) :
    u.1^2 * (mag j u.2.1 u.2.2 (t*u.1) / den j u.2.1 u.2.2 (p*u.1) *
      h (arg j u.2.1 u.2.2 (t*u.1))) ≤ 2*major u := by
  have hh := box_mem hu
  have hs := prior_mul hu (Ico_subset_Icc_self ht)
  have hw := prior_mul hu (Ico_subset_Icc_self hp)
  have hx := h_pos (arg_ok hh.2.1 hh.2.2 hs hu.2.2.1 j)
  have hd := den_pos hh.2.1 hh.2.2 hw hu.2.2.1 j
  have hm := mag_nn hh.2.1 hh.2.2 hs j
  apply le_trans (mul_le_of_le_one_left (mul_nonneg (div_nonneg hm hd.le) hx.le)
    (pow_le_one₀ hu.1.1 hu.1.2.le))
  have he := mag_h_le hh.2.1 hh.2.2 hs j (mul_le_of_le_one_left hu.1.1 ht.2.le)
  rw [mul_assoc,← le_div_iff₀' (sub_pos.mpr hu.1.2)] at he
  rw [div_eq_mul_inv,mul_right_comm]
  apply le_trans (mul_le_mul he (den_inv_le hw hu.2.1 hu.2.2 j)
    (inv_nonneg.mpr hd.le) (div_nonneg (by norm_num) (sub_nonneg.mpr hu.1.2.le)))
  rw [div_eq_mul_inv,mul_assoc,major]

theorem branch_bound (j : Bool) :
    branch j t p u u * scale t p ≤
      (3*(gain j t u*back t)+gain j p u*back p)/4 + 2*guardCost*major u := by
  have hh := box_mem hu
  have ha := Ico_subset_Icc_self ht
  have hb := Ico_subset_Icc_self hp
  have hs := prior_mul hu ha
  have hw := prior_mul hu hb
  have hx := h_pos (arg_ok hh.2.1 hh.2.2 hs hu.2.2.1 j)
  have hy := h_pos (arg_ok hh.2.1 hh.2.2 hw hu.2.2.1 j)
  have hd := den_pos hh.2.1 hh.2.2 hs hu.2.2.1 j
  have he := den_pos hh.2.1 hh.2.2 hw hu.2.2.1 j
  have hc := gain_nn hu ht j
  have hn := gain_nn hu hp j
  have hm := weighted_geom (sq_nonneg u.1) (k := det j u.2.1 u.2.2)
    (by have a1 := hu.2.1.1; have a2 := hu.2.2.1; have a3 := sub_nonneg.mpr hu.2.2.2
        unfold det; split <;> positivity) hd he hx.le hy.le
  change _ = gm (gain j t u) (gain j p u) at hm
  rw [branch,weight2,mul_add,mul_add,add_mul,mag,hm,scale,← gm_mul hc hn
    (back_pos ht).le (back_pos hp).le]
  refine add_le_add (gm_am (mul_nonneg hc (back_pos ht).le)
    (mul_nonneg hn (back_pos hp).le)) ?_
  have hbnd := mul_le_mul (diagonal_guard hu ht hp j) (scale_ok' ha hb).2
    (scale_ok' ha hb).1 (mul_nonneg (by norm_num) (major_pos hu).le)
  unfold scale mag at hbnd
  linarith only [mul_le_mul_of_nonneg_left hbnd guard_pos.le]

theorem response_le_diag :
    response t p u u ≤
      (3*((gain false t u+gain true t u)*back t)+(gain false p u+gain true p u)*back p)/4 +
        4*guardCost*major u := by
  rw [response,total,add_mul]
  linarith only [branch_bound hu ht hp false,branch_bound hu ht hp true]

omit hu in
theorem diag_comparison (z : Joint) : response t p (dataTriple z) (dataTriple z) ≤ refCost t p z := by
  have hh := response_le_diag (data_legal z) ht hp
  rwa [gain_eq (Ico_subset_Icc_self ht),gain_eq (Ico_subset_Icc_self hp)] at hh

theorem response_nonneg (hv : v ∈ box) : 0 ≤ response t p u v :=
  mul_nonneg (add_nonneg (branch_nn hu hv ht hp _) (branch_nn hu hv ht hp _))
    (gm_nn _ _)

theorem normalized_le (hv : v ∈ box) : normalized t p u v ≤ response t p u v := by
  rw [normalized,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (scale_le ht hp)
    (add_nonneg (branch_nn hu hv ht hp _) (branch_nn hu hv ht hp _))

end ThreeSat.Blind
