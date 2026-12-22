module
public import ThreeSat.Polarized.Polynomial
import all ThreeSat.Polarized.Polynomial
public import ThreeSat.Polarized.Schur
import all ThreeSat.Polarized.Schur
@[expose] public section


/-! The finite two-index sums tend to the entry of the weighted
quadratic form at a fixed pair of fields. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind ThreeSat.Mellin


def short (n : ℕ) (u w : ℝ) (E : Experiment) :=
  ∑ i ∈ range n, Info.weight i * series u w n (fun j k => E.deficit i j * E.deficit i k)

def full (u w : ℝ) (E : Experiment) :=
  ∫ z : Duo, kernel (X z.1) (X z.2)*kernelK u w (x z.1) (x z.2) ∂E.law.prod E.law

def approx (n : ℕ) (u w : ℝ) (z : Duo) :=
  (∑ i ∈ range n, Info.weight i * (X z.1-X z.1^(i+2))*(X z.2-X z.2^(i+2))) *
    poly n u w (x z.1) (x z.2)

variable {u w : ℝ} (h : Legal u w) (E : Experiment)

theorem short_mean (n : ℕ) (u w : ℝ) :
    Mean (E.law.prod E.law) (approx n u w) (short n u w E) := by
  have hx (i j : ℕ) : Mean E.law (fun p => (X p-X p^(i+2))*x p^j) (E.deficit i j) :=
    ((E.c_mean 1 j).sub (E.c_mean (i+2) j)).congr (fun _ => by simp [Info.mixed,sub_mul])
  have he (i : ℕ) := series_mean n u w (μ:=E.law.prod E.law)
    (a:=fun j k => E.deficit i j * E.deficit i k)
    (d:=fun z j k => ((X z.1-X z.1^(i+2))*(X z.2-X z.2^(i+2))) * (x z.1^j*x z.2^k))
    (fun j k => ((hx i j).prod (hx i k)).congr (fun z => mul_mul_mul_comm ..))
  refine (Mean.finite_sum (range n) (fun i _ => (he i).scale (Info.weight i))).congr ?_
  intro z
  simp only [approx,sum_mul,series_eval]
  simp only [mul_assoc]

include h

theorem approx_ok (n : ℕ) (z : Duo) : approx n u w z ∈ Icc (0:ℝ) (xGap z.1) := by
  have hd := poly_ok h (xr z.1) (xr z.2) n
  have hx (i : ℕ) := mul_nonneg (mul_nonneg (Info.weight_pos i).le
    (row_mem (Xr z.1) i).1) (row_mem (Xr z.2) i).1
  have hh := (sum_le_hasSum (range n) (fun i _ => hx i)
    (kernel_sum (Xr z.1) (Xr z.2))).trans (kernel_mem (Xr z.1) (Xr z.2)).2
  exact ⟨mul_nonneg (sum_nonneg fun i _ => hx i) hd.1,
    (mul_le_of_le_one_left hd.1 hh).trans hd.2⟩

theorem short_bound (n : ℕ) :
    |short n u w E| ≤ ∫ p, xGap p ∂E.law := by
  rw [abs_of_nonneg ((short_mean E n u w).nonneg fun z => (approx_ok h n z).1)]
  exact (short_mean E n u w).mono ((Mean.of_int E.finite).fst _) fun z => (approx_ok h n z).2

theorem short_lim :
    Tendsto (fun n => short n u w E) atTop (𝓝 (full u w E)) := by
  simp_rw [← (short_mean E _ u w).eq]
  apply tendsto_integral_of_dominated_convergence (fun z : Duo => xGap z.1)
    (fun n => (short_mean E n u w).integrable.aestronglyMeasurable) (E.finite.comp_fst E.law) _
  · apply ae_of_all
    intro z
    exact (kernel_sum (Xr z.1) (Xr z.2)).tendsto_sum_nat.mul (poly_lim h (xr z.1) (xr z.2))
  · intro n
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (approx_ok h n z).1]; exact (approx_ok h n z).2

omit h in
theorem series_m (n : ℕ) (d : Array2) :
    Measurable (fun z : ℝ × ℝ => series z.1 z.2 n d) := by
  suffices hh : ∀ f : ℝ × ℝ → Array2, (∀ i j, Measurable (fun z => f z i j)) →
      Measurable (fun z => series z.1 z.2 n (f z)) from hh (fun _ => d) (fun _ _ => measurable_const)
  induction n with
  | zero => intros; simp only [series]; exact measurable_const
  | succ n ih =>
    intro f hf
    simp only [series]
    exact Measurable.add (Measurable.mul (by unfold free; fun_prop) (hf 0 0))
      (ih _ (fun i j => by
        have h1 := hf (i+1) j
        have h2 := hf i (j+1)
        have h3 := hf (i+1) (j+1)
        unfold free; fun_prop))

omit h in
theorem short_m (n : ℕ) : Measurable (fun z : ℝ × ℝ => short n z.1 z.2 E) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.const_mul (series_m n _) _

theorem short_upper (n : ℕ) :
    short n u w E ≤ ∑ i ∈ range n, ∑ j ∈ range n,
      ((target u w j + target w u j)/2) * (Info.weight i * E.deficit i j^2/hvec j) := by
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (schur h n (E.deficit i)) (weight_pos i).le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end ThreeSat.Polarized
