module
public import ThreeSat.Stability.Series
import all ThreeSat.Stability.Series
@[expose] public section


namespace ThreeSat.Stability

open Set

structure Legal (u w : ℝ) : Prop where
  left : 0 ≤ u
  right : 0 ≤ w
  gap : 0 < 1-u-w

theorem legal_root {U V : ℝ} (hU : U ∈ Ioc (0:ℝ) 1) (hV : V ∈ Ioc (0:ℝ) 1) :
    Legal (root U V) (root V U) :=
  ⟨(root_range hU hV).1, (root_range hV hU).1, free_pos hU hV⟩

namespace Legal

variable {u w : ℝ} (l : Legal u w)
include l

theorem swap : Legal w u := ⟨l.right,l.left,by linarith [l.gap]⟩

theorem first : u ∈ Ico (0:ℝ) 1 := ⟨l.left, by linarith [l.right,l.gap]⟩

theorem second : w ∈ Ico (0:ℝ) 1 := l.swap.first

theorem free_pos : 0 < free u w := l.gap

theorem u_gap : 0 < 1-u := sub_pos.mpr l.first.2

theorem w_gap : 0 < 1-w := sub_pos.mpr l.second.2

theorem denγ : 1-γ ≤ 1-γ*u :=
  sub_le_sub_left (mul_le_of_le_one_right γ_pos.le l.first.2.le) 1

theorem denγ_pos : 0 < 1-γ*u := lt_of_lt_of_le (sub_pos.mpr γ_lt_one) l.denγ

theorem dena : 1-a ≤ 1-a*u :=
  sub_le_sub_left (mul_le_of_le_one_right a_pos.le l.first.2.le) 1

theorem dena_pos : 0 < 1-a*u := lt_of_lt_of_le (sub_pos.mpr a_lt_one) l.dena

theorem d_range : d u w ∈ Ico (0:ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg l.left (mul_nonneg γ_pos.le l.free_pos.le))
    l.swap.denγ_pos.le, (div_lt_one l.swap.denγ_pos).mpr ?_⟩
  unfold free
  linarith [mul_pos (sub_pos.mpr γ_lt_one) l.u_gap]

theorem e_range : e u ∈ Ico (0:ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr γ_lt_one.le) l.left) l.denγ_pos.le,
    (div_lt_one l.denγ_pos).mpr (by linarith [l.u_gap])⟩

theorem c_range : c u w ∈ Ico (0:ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg l.right (mul_nonneg a_pos.le l.free_pos.le))
    l.dena_pos.le, (div_lt_one l.dena_pos).mpr ?_⟩
  unfold free
  linarith [mul_pos (sub_pos.mpr a_lt_one) l.w_gap]

theorem base₁_pos : 0 < base₁ u w :=
  div_pos (mul_pos (mul_pos l.u_gap l.u_gap) l.w_gap) l.swap.denγ_pos

theorem base₂_nonneg : 0 ≤ base₂ u :=
  div_nonneg (mul_nonneg (mul_self_nonneg _) l.u_gap.le) l.denγ_pos.le

theorem base₃_pos : 0 < base₃ u w := div_pos l.free_pos l.dena_pos

theorem B_nonneg (j : ℕ) : 0 ≤ B j u w := by
  have hp := term_pos l.left l.d_range.1 j
  exact add_nonneg
    (mul_nonneg l.base₁_pos.le (hp.trans (term_le_prefix l.left l.d_range.1 j)))
    (mul_nonneg l.base₂_nonneg (term_pos l.left l.e_range.1 _))

theorem C_nonneg (j : ℕ) : 0 ≤ C j u w := mul_nonneg l.base₃_pos.le (pow_nonneg l.c_range.1 _)

theorem one_d : 1-d u w = (1-γ)*(1-u)/(1-γ*w) := by
  unfold d free
  field_simp [l.swap.denγ_pos.ne']
  ring

theorem one_c : 1-c u w = (1-a)*(1-w)/(1-a*u) := by
  unfold c free
  field_simp [l.dena_pos.ne']
  ring

theorem one_e : 1-e u = (1-u)/(1-γ*u) := by
  unfold e
  field_simp [l.denγ_pos.ne']
  ring

theorem term_le (j : ℕ) : term u (e u) j ≤ 1/(1-u)^2 := by
  have he (n : ℕ) : term u (e u) n ≤ ∑ k ∈ Finset.range (n+1), ((k:ℝ)+1)*u^k := by
    induction n with
    | zero => simp [term]
    | succ n ih =>
      rw [term,Finset.sum_range_succ]
      apply add_le_add
      · exact le_trans (mul_le_of_le_one_left (term_pos l.left l.e_range.1 n) l.e_range.2.le) ih
      · push_cast
        exact le_of_eq (by ring)
  have ht := one_plus_geom l.first
  rw [← ht.tsum_eq]
  exact (he j).trans (ht.summable.sum_le_tsum (Finset.range (j+1)) (by
    intro k _
    have := l.left
    positivity))

theorem B_le (j : ℕ) : B j u w ≤ (2/(1-γ)) * (1-u)⁻¹ := by
  have h₁ := mul_le_mul_of_nonneg_left (prefix_le l.first l.d_range j) l.base₁_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (l.term_le j) l.base₂_nonneg
  have hgu := l.denγ_pos
  have hgw := l.swap.denγ_pos
  have hg := sub_pos.mpr γ_lt_one
  have hu := l.u_gap
  rw [l.one_d] at h₁
  have hgw' : 0 < 1-w*γ := by rwa [mul_comm]
  apply (add_le_add h₁ h₂).trans
  unfold base₁ base₂
  have eq₁ : (1-u)*(1-u)*(1-w)/(1-γ*w) * (1/(1-u)^2 / ((1-γ)*(1-u)/(1-γ*w))) =
      (1-w)/(1-γ) * (1-u)⁻¹ := by field_simp
  have eq₂ : u*u*(1-u)/(1-γ*u) * (1/(1-u)^2) =
      u*u/(1-γ*u) * (1-u)⁻¹ := by field_simp
  rw [eq₁,eq₂,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hu.le)
  have he : u*u ≤ 1 := mul_le_one₀ l.first.2.le l.left l.first.2.le
  have hb := div_le_div₀ zero_le_one he hg l.denγ
  refine (add_le_add (le_refl _) hb).trans ?_
  rw [← add_div, div_le_div_iff_of_pos_right hg]
  linarith [l.right]

theorem C_full : HasSum (fun j => C j u w) (free u w/(1-w)/(1-a)) := by
  have h := (hasSum_geometric_of_lt_one l.c_range.1 l.c_range.2).mul_left (base₃ u w)
  rw [l.one_c, base₃] at h
  convert! h using 1
  field_simp [l.dena_pos.ne', l.w_gap.ne', (sub_pos.mpr a_lt_one).ne']

theorem C_le (j : ℕ) : C j u w ≤ 1/(1-a) := by
  calc
    _ ≤ base₃ u w := mul_le_of_le_one_right l.base₃_pos.le (pow_le_one₀ l.c_range.1 l.c_range.2.le)
    _ ≤ _ := div_le_div₀ zero_le_one (by unfold free; linarith [l.left,l.right])
      (sub_pos.mpr a_lt_one) l.dena

end Legal

end ThreeSat.Stability
