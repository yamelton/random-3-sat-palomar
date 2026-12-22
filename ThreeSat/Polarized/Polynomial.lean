module
public import ThreeSat.Polarized.Kernel
import all ThreeSat.Polarized.Kernel
@[expose] public section


/-! Evaluation of the finite kernel, both on geometric arrays and
under expectations. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind ThreeSat.Mellin


def argK (u w x y : ℝ) := u*x+w*y+free u w*x*y
def poly (n : ℕ) (u w x y : ℝ) :=
  free u w * ∑ k ∈ range n, argK u w x y ^ k
def kernelK (u w x y : ℝ) := free u w / (1-argK u w x y)

theorem series_eval (n : ℕ) (u w x y a : ℝ) :
    series u w n (fun i j => a*(x^i*y^j)) = a*poly n u w x y := by
  induction n generalizing a with
  | zero => simp [poly,series]
  | succ n ih =>
    rw [series,show (fun i j => u*(a*(x^(i+1)*y^j)) + w*(a*(x^i*y^(j+1))) +
      free u w*(a*(x^(i+1)*y^(j+1)))) =
      (fun i j => (a*argK u w x y)*(x^i*y^j)) by
        funext i j; unfold argK; simp only [pow_succ]; ring,ih]
    simp only [poly,sum_range_succ' _ n,pow_zero,pow_succ,← sum_mul]
    ring

theorem series_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (u w : ℝ) {a : Array2} {d : Ω → Array2}
    (h : ∀ i j, Mean μ (fun p => d p i j) (a i j)) :
    Mean μ (fun p => series u w n (d p)) (series u w n a) := by
  induction n generalizing a d with
  | zero => simp only [series]; exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  | succ n ih =>
    simp only [series]
    refine ((h 0 0).scale (free u w)).add (ih ?_)
    exact fun i j => (((h (i+1) j).scale u).add ((h i (j+1)).scale w)).add
      ((h (i+1) (j+1)).scale (free u w))

variable {u w b c : ℝ} (h : Legal u w) (hb : b ∈ Ico (0:ℝ) 1) (hc : c ∈ Ico (0:ℝ) 1)
include h hb hc

theorem arg_le : argK u w b c + free u w*(1-b) ≤ 1 := by
  have he := mul_le_of_le_one_right (mul_nonneg h.free_pos.le hb.1) hc.2.le
  unfold argK
  linarith only [mul_le_of_le_one_right h.left hb.2.le,mul_le_of_le_one_right h.right hc.2.le,
    he,show free u w = 1-u-w from rfl]

theorem arg_ok : argK u w b c ∈ Ico (0:ℝ) 1 := by
  have hz := mul_pos h.free_pos (sub_pos.mpr hb.2)
  exact ⟨add_nonneg (add_nonneg (mul_nonneg h.left hb.1) (mul_nonneg h.right hc.1))
    (mul_nonneg (mul_nonneg h.free_pos.le hb.1) hc.1),by linarith only [arg_le h hb hc,hz]⟩

theorem poly_sum :
    HasSum (fun k : ℕ => free u w * argK u w b c ^ k) (kernelK u w b c) := by
  rw [kernelK,div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (arg_ok h hb hc).1 (arg_ok h hb hc).2).mul_left _

theorem poly_lim :
    Tendsto (fun n => poly n u w b c) atTop (𝓝 (kernelK u w b c)) := by
  simpa only [poly,mul_sum] using (poly_sum h hb hc).tendsto_sum_nat

theorem poly_ok (n : ℕ) : poly n u w b c ∈ Icc (0:ℝ) (1-b)⁻¹ := by
  have ha := arg_ok h hb hc
  refine ⟨mul_nonneg h.free_pos.le (sum_nonneg fun _ _ => pow_nonneg ha.1 _),?_⟩
  rw [poly,mul_sum]
  refine (sum_le_hasSum _ (fun k _ => mul_nonneg h.free_pos.le (pow_nonneg ha.1 _))
    (poly_sum h hb hc)).trans ?_
  rw [kernelK,← one_div,div_le_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
  linarith only [arg_le h hb hc]

end ThreeSat.Polarized

