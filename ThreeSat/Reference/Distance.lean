module
public import ThreeSat.Reference.Kernel
import all ThreeSat.Reference.Kernel
public import ThreeSat.Reference.Round
import all ThreeSat.Reference.Round
@[expose] public section


/-! Computing a contracting-metric residual from the logarithmic
energy and the uniform rounding error. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability

noncomputable def tel (i : ℕ) := 1/((i:ℝ)+1) - 1/(((i+1:ℕ):ℝ)+1)

theorem tel_bound (i : ℕ) : 2/((i:ℝ)+1)^2 ≤ 4*tel i := by
  unfold tel
  push_cast
  field_simp
  linarith

theorem tel_sum : HasSum tel 1 := by
  have hn (i : ℕ) : 0 ≤ tel i := by
    have hh : (0:ℝ) ≤ 2/((i:ℝ)+1)^2 := by positivity
    linarith only [tel_bound i,hh]
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have he (n : ℕ) : ∑ i ∈ range n, tel i = 1-1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,tel]; ring
  simp_rw [he]
  simpa only [sub_zero] using tendsto_const_nhds (x:=(1:ℝ)) |>.sub
    tendsto_one_div_add_atTop_nhds_zero_nat

def Weight (w : ℕ → ℝ) : Prop := ∀ j, 0 ≤ w j ∧ w j ≤ 2/((j:ℝ)+1)^2

theorem Weight.sum {w : ℕ → ℝ} (h : Weight w) :
    Summable w ∧ ∑' i, w i ≤ 4 := by
  have he := tel_sum.mul_left 4
  have hh (i : ℕ) := (h i).2.trans (tel_bound i)
  have hs := Summable.of_nonneg_of_le (fun i => (h i).1) hh he.summable
  exact ⟨hs,(hasSum_le hh hs.hasSum he).trans (by norm_num)⟩

theorem distance_step {a b d w j e : ℝ} (hw : 0 ≤ w) (hj : 1 ≤ j)
    (hu : w ≤ 2/j^2) (he : |a-d| ≤ e) :
    w*(a-b)^2 ≤ 2*e^2*w+4*((d-b)^2/j) := by
  have h₁ : (a-b)^2 ≤ 2*e^2+2*(d-b)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hh
    nlinarith only [hh,sq_nonneg (a-d-(d-b))]
  have hv : w ≤ 2/j := hu.trans (div_le_div_of_nonneg_left (by norm_num)
    (zero_lt_one.trans_le hj) (by nlinarith))
  refine (mul_le_mul_of_nonneg_left h₁ hw).trans ?_
  have h₂ := mul_le_mul_of_nonneg_right hv (sq_nonneg (d-b))
  rw [div_mul_eq_mul_div,mul_div_assoc] at h₂
  linarith only [h₂]

theorem distance_bound {μ ν : Measure Msg} [IsProbabilityMeasure ν]
    (h : Survey μ atoms) (hr : Realizes ν atoms) {w : ℕ → ℝ} (hw : Weight w) :
    (∑' j, w j*(moment (output (field ν)) (j+1)-moment μ (j+1))^2) ≤ 2/10^26 := by
  have ht : 0 < mass (singles atoms) := h.total.symm ▸ unit_pos
  have hg := energy_sum square_pos unit_pos out_valid h.sites
  have hb := energy_bound out_valid h.sites out_pos ht norm_check
  have hs := ((hw.sum.1.hasSum).mul_left (2*((1:ℝ)/10^17)^2)).add (hg.mul_left 4)
  have hd (j : ℕ) := distance_step (b:=mom Reference.unit (singles atoms) (j+1))
    (hw j).1 (show 1 ≤ (j:ℝ)+1 by simp) (hw j).2 (rounded_moment hr (j+1))
  simp_rw [h.moments]
  have hx := Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j).1 (sq_nonneg _)) hd hs.summable
  refine (hasSum_le hd hx.hasSum hs).trans ?_
  linarith only [hb,hw.sum.2]

end ThreeSat.Reference
