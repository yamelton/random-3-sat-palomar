module
public import ThreeSat.Upper.Round
import all ThreeSat.Upper.Round
@[expose] public section


/-!
For any trial law on [0,1), strictly below the threshold every partial sum of
the site series is at most twice the density times the clause cost. The
infinite series and all of the probability measures are handled in Lean.
-/

open OAI.FixedClauseThreshold Real MeasureTheory Filter Finset
open scoped NNReal Topology
noncomputable section

namespace ThreeSat.Upper

def gapMoment (b : ℕ → ℝ) (i : ℕ) := row i (fun j => (b j)^2)
def response (r : ℝ) (b : ℕ → ℝ) (i : ℕ) := row i (signMoment r (gapMoment b))

theorem star_expansion (a r : ℝ) (H : ℕ) (b : ℕ → ℝ) :
    star a r H (gapMoment b) =
      ∑ j ∈ range H, coeff a j * (response r b (j+1))^2 := by
  unfold star siteCut cut response
  simp_rw [rect_prod, sq]

theorem row_limit {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) (k : ℕ) :
    Tendsto (fun n => row k (f n)) atTop (𝓝 (row k g)) := by
  unfold row
  exact tendsto_finset_sum _ (fun i _ => (h i).const_mul _)

theorem response_limit {f : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (b i))) (r : ℝ) (j : ℕ) :
    Tendsto (fun n => response r (f n) j) atTop (𝓝 (response r b j)) := by
  apply row_limit (f := fun n => signMoment r (gapMoment (f n)))
  intro i
  have hh := row_limit (f := fun n l => (f n l)^2) (g := fun l => (b l)^2)
    (fun l => (h l).pow 2) i
  exact Tendsto.rexp ((hh.sub_const 1).const_mul (3*r/2))

theorem coeff_limit (j : ℕ) :
    Tendsto (fun n : ℕ => coeff n j) atTop (𝓝 (1/(j+1 : ℝ))) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ((he.const_sub 1).pow (j+1)).div_const (j+1 : ℝ)
  simpa only [coeff, attenuation, Function.comp_def, sub_zero, one_pow] using hl

theorem finite_partial_bound (μ : Measure Survey) [IsProbabilityMeasure μ]
    {r : ℝ≥0} (hr : (r : ℝ) < limitingCenter 3) {L : ℝ}
    (hl : HasSum (fun j : ℕ => (moments μ (j+1))^3 / (j+1)) L) (H : ℕ) :
    (∑ j ∈ range H, (response r (moments μ) (j+1))^2 / (j+1)) ≤ 2*r*L := by
  have ht : Tendsto (fun k : ℕ => star k r H (gapMoment (grid μ k).moment)) atTop
      (𝓝 (∑ j ∈ range H, (response r (moments μ) (j+1))^2 / (j+1))) := by
    simp_rw [star_expansion]
    apply tendsto_finset_sum
    intro j _
    have hj := response_limit (f := fun k => (grid μ k).moment)
      (b := moments μ) (moment_limit μ) r (j+1)
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using (coeff_limit j).mul (hj.pow 2)
  exact le_of_tendsto ht (Eventually.of_forall fun k =>
    dominated_trial (grid μ k) hr (Nat.cast_nonneg k) H _ (grid_dominated μ k) hl)

/-- The upper-bound inequality in moments. The two sums in the statement
identify the trial score and have independent analytical interpretations. -/
theorem moment_bound (μ : Measure Survey) [IsProbabilityMeasure μ]
    {r : ℝ≥0} (hr : (r : ℝ) < limitingCenter 3) {L S : ℝ}
    (hl : HasSum (fun j : ℕ => (moments μ (j+1))^3 / (j+1)) L)
    (hs : HasSum (fun j : ℕ => (response r (moments μ) (j+1))^2 / (j+1)) S) :
    S ≤ 2*r*L :=
  le_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall (finite_partial_bound μ hr hl))

theorem upper_of_positive (μ : Measure Survey) [IsProbabilityMeasure μ] {r : ℝ≥0} {L S : ℝ}
    (hl : HasSum (fun j : ℕ => (moments μ (j+1))^3 / (j+1)) L)
    (hs : HasSum (fun j : ℕ => (response r (moments μ) (j+1))^2 / (j+1)) S)
    (h : 0 < S - 2*r*L) :
    limitingCenter 3 ≤ r := by
  by_contra! hlt
  exact (sub_nonpos.mpr (moment_bound μ hlt hl hs)).not_gt h

end ThreeSat.Upper
