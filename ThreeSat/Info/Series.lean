module
public import ThreeSat.Info.Functional
import all ThreeSat.Info.Functional
@[expose] public section


/-!
A real series equivalent to the full information comparison. It is
absolutely convergent and has no singularity at hard bits. Each of its
coordinates uses only a finite number of input moments.
-/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
open scoped NNReal
noncomputable section

namespace ThreeSat.Info

abbrev Index := ℕ × ℕ
def residual (d : ℕ) (z : Array2) (m : Index) :=
  weight m.1 * (z 1 m.2 ^ d - z (m.1+2) m.2 ^ d)

def delta (rate r : ℝ) (z : Array2) (m : Index) :=
  2*r*residual 3 z m - residual 2 (iterateMoments rate z) m

def series (rate r : ℝ) (z : Array2) := ∑' m, delta rate r z m

namespace Experiment
variable (E : Experiment)

theorem clause_sum : HasSum (residual 3 E.c) E.clause.loss := by
  apply E.clause.loss_series.congr_fun
  intro m
  rw [remaining,clause_c,clause_c]
  rfl

theorem site_sum (rate : ℝ≥0) : HasSum (residual 2 (iterateMoments rate E.c)) (E.site rate).loss := by
  apply (E.site rate).loss_series.congr_fun
  intro m
  rw [remaining,site_c,site_c]
  rfl

theorem residual_pos (m : Index) : 0 ≤ residual 3 E.c m := by
  rw [residual,← clause_c,← clause_c]
  exact (E.clause.remaining_mean m).nonneg (coefficient_pos m)

theorem site_residual_pos (rate : ℝ≥0) (m : Index) :
    0 ≤ residual 2 (iterateMoments rate E.c) m := by
  rw [residual,← site_c,← site_c]
  exact ((E.site rate).remaining_mean m).nonneg (coefficient_pos m)

theorem difference_series (rate : ℝ≥0) (r : ℝ) :
    HasSum (delta rate r E.c) (E.difference rate r) :=
  (E.clause_sum.mul_left (2*r)).sub (E.site_sum rate)

theorem difference_eq (rate : ℝ≥0) (r : ℝ) :
    E.difference rate r = series rate r E.c := (E.difference_series rate r).tsum_eq.symm

theorem value_series {P : Process} {r : ℝ} (hb : Balanced P r) (hp : E.prior = P.data.ν) :
    HasSum (delta P.rate r E.c) (E.value P.rate r) := by
  rw [cancellation hb hp]
  exact E.difference_series _ _

theorem value_eq {P : Process} {r : ℝ} (hb : Balanced P r) (hp : E.prior = P.data.ν) :
    E.value P.rate r = series P.rate r E.c := (E.value_series hb hp).tsum_eq.symm

theorem enclosure (h : E.Calibrated) (m : Index) :
    E.c (m.1+2) m.2 ∈ Icc (E.b (m.1+2+m.2)) (E.b (m.2+1)) :=
  ⟨E.c_lower h (m.1+1) m.2,(E.c_upper (m.1+1) m.2).trans_eq (h m.2)⟩

end Experiment

def MomentComparison (P : Process) (r : ℝ) : Prop :=
  ∀ E : Experiment, E.prior = P.data.ν → E.Calibrated → series P.rate r E.c ≤ 0

theorem comparison_iff (P : Process) (r : ℝ) :
    Comparison P r ↔ MomentComparison P r := by
  unfold Comparison MomentComparison
  simp_rw [← Experiment.difference_eq,Experiment.difference,sub_nonpos]

theorem MomentComparison.information {P : Process} {r : ℝ}
    (h : MomentComparison P r) (hb : Balanced P r) : Information P r :=
  ((comparison_iff P r).mpr h).information hb

/-- Every law of a random refinement with this prior has the required inverse moment. -/
def ofPrior {P : Process} (μ : Measure Point) [IsProbabilityMeasure μ]
    (hp : μ.map Prod.fst = P.data.ν) : Experiment where
  law := μ
  finite := (mean_pull measurable_fst hp (Mean.of_int P.data.finite)).integrable

end ThreeSat.Info
