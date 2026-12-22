module
public import Direct.Fields
import all Direct.Fields
@[expose] public section


/-! Convert an integrable logarithm to a series of moments. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

theorem log_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {a : ℕ → ℝ} {S : ℝ} (hb : ∀ p, f p ∈ Ico (0:ℝ) 1)
    (hm : ∀ k, Mean μ (fun p => f p ^ k) (a k))
    (hl : Mean μ (fun p => -Real.log (1-f p)) S) :
    HasSum (fun j : ℕ => a (j+1) / (j+1:ℝ)) S := by
  rw [← hl.eq]
  refine Info.positive_sum (fun j => (hm (j+1)).div (j+1:ℝ)) ?_ hl.integrable ?_
  · intro j x
    exact div_nonneg (pow_nonneg (hb x).1 _) (by positivity)
  intro x
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_nonneg (hb x).1]
  exact (hb x).2

def gap (p : Factor × Factor) : ℝ := (1-(p.1:ℝ))*(1-(p.2:ℝ))

theorem range_gap (p : Factor × Factor) : gap p ∈ Ico (0:ℝ) 1 :=
  Stability.mul_mem ⟨sub_nonneg.mpr p.1.2.2,sub_lt_self _ p.1.2.1⟩
    ⟨sub_nonneg.mpr p.2.2.2,sub_le_self _ p.2.2.1.le⟩

theorem gap_eq (p : Factor × Factor) : 1 - gap p = z p := by
  unfold gap z
  ring

theorem z_pos (p : Factor × Factor) : 0 < z p :=
  (sub_pos.mpr (range_gap p).2).trans_eq (gap_eq p)

theorem gap_mean {r : ℝ} (hr : 0 ≤ r) (ν : Survey) (k : ℕ) :
    Mean (sides r ν) (fun p => gap p ^ k) (response r (moment ν) k ^ 2) := by
  refine ((sign_mean hr ν k).prod (sign_mean hr ν k)).congr ?_ ?_
  · intro p
    rw [gap,mul_pow]
  rw [sq]

theorem site_mean {r : ℝ} {ν : Survey} (hz : Zero r ν) :
    Mean (sides r ν) (fun p => -siteLog p) (2*r*cost ν) := by
  refine ⟨hz.1.neg,?_⟩
  rw [integral_neg,hz.2.2,cost,mul_neg]
  rfl

theorem site_series {r : ℝ} (hr : 0 ≤ r) {ν : Survey} (hz : Zero r ν) :
    HasSum (fun j : ℕ => response r (moment ν) (j+1)^2 / (j+1:ℝ)) (2*r*cost ν) := by
  apply log_series range_gap (gap_mean hr ν)
  simp_rw [gap_eq]
  exact site_mean hz

end Random3SAT.Direct
