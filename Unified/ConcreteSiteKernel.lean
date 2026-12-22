module
public import Unified.ConcreteSiteScalar
import all Unified.ConcreteSiteScalar
@[expose] public section


/-! Average the compensated identity, then take the two finite differences.
In particular the square is integrable even at the singular mode, without
an inverse moment hypothesis. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal
open Stationarity.PoissonMix.Inversion
open scoped ComplexConjugate

namespace Batch
variable (A B : Batch)

theorem loss_swap :
    (∫ z, loss z.swap ∂(A.law : Measure Square)) = A.logMean := by
  rw [logMean]
  conv_rhs => rw [← A.symm,integral_map measurable_swap.aemeasurable loss_m.aestronglyMeasurable]

theorem average_int : Integrable averageLoss (A.law : Measure Square) :=
  (A.left_finite.add A.finite).div_const _

theorem average_eq : (∫ z, averageLoss z ∂(A.law : Measure Square)) = A.logMean := by
  have hi : Integrable (fun z => loss z.swap) (A.law : Measure Square) := A.left_finite
  rw [show averageLoss = (fun z => (loss z.swap + loss z) / 2) from rfl, integral_div,
    integral_add hi A.finite,loss_swap]
  change (A.logMean + A.logMean) / 2 = A.logMean
  ring

theorem deficit_int :
    Integrable (Function.uncurry deficit) ((A.law : Measure Square).prod spectralMeasure) := by
  rw [integrable_prod_iff deficit_joint.aestronglyMeasurable]
  constructor
  · filter_upwards [A.left_safe,A.safe] with z ha hb
    exact (scalar ha hb).1
  · apply (A.average_int.sub A.cost_int).congr
    filter_upwards [A.left_safe,A.safe] with z ha hb
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (deficit_nn ha hb _)]
    exact (scalar ha hb).2.symm

theorem deficit_expectation (i : Point) :
    (∫ z, deficit z i ∂(A.law : Measure Square)) = 1 - A.transform i := by
  have hr : Integrable (fun z => (character z i).re) (A.law : Measure Square) :=
    (A.char_int i).re
  unfold deficit transform
  rw [integral_sub (integrable_const _) hr,integral_const,measureReal_univ_eq_one,one_smul]

theorem transform_int :
    Integrable (fun i => 1 - A.transform i) spectralMeasure := by
  apply A.deficit_int.integral_prod_right.congr
  exact Eventually.of_forall A.deficit_expectation

theorem transform_eq :
    (∫ i, 1 - A.transform i ∂spectralMeasure) = A.logMean - A.bg.mean := by
  have h := integral_integral_swap A.deficit_int
  simp only [Function.uncurry_apply_pair,deficit_expectation] at h
  rw [← h, ← A.average_eq, A.mean_eq,← integral_sub A.average_int A.cost_int]
  apply integral_congr_ae
  filter_upwards [A.left_safe,A.safe] with z ha hb
  exact (scalar ha hb).2

def diff (n l : ℕ) (i : Point) :=
  1 - A.transform i ^ n * B.transform i ^ l

theorem diff_int (n l : ℕ) : Integrable (A.diff B n l) spectralMeasure := by
  simpa only [diff,transform_table] using (A.table B n l).transform_int

theorem logMean_table (n l : ℕ) :
    (A.table B n l).logMean = n * A.logMean + l * B.logMean := by
  rw [table,logMean_append,copies_logMean,copies_logMean]

theorem diff_eq (n l : ℕ) : (∫ i, A.diff B n l i ∂spectralMeasure) =
    n * A.logMean + l * B.logMean - (A.table B n l).bg.mean := by
  simpa only [diff,transform_table,logMean_table] using (A.table B n l).transform_eq

def curvature (n l : ℕ) (i : Point) :=
  A.transform i ^ n * B.transform i ^ l * (B.transform i - A.transform i)^2

theorem curvature_eq (n l : ℕ) : A.curvature B n l = fun i =>
    (A.diff B (n+1) (l+1) i - A.diff B n (l+2) i) -
    (A.diff B (n+2) l i - A.diff B (n+1) (l+1) i) := by
  funext i
  simp only [curvature,diff,pow_succ]
  ring

theorem curvature_int (n l : ℕ) : Integrable (A.curvature B n l) spectralMeasure := by
  rw [curvature_eq]
  exact ((A.diff_int B _ _).sub (A.diff_int B _ _)).sub
    ((A.diff_int B _ _).sub (A.diff_int B _ _))

theorem second_difference (n l : ℕ) :
    delta (delta (fun i j => (A.table B i j).bg.mean)) n l =
    ∫ i, A.curvature B n l i ∂spectralMeasure := by
  have hi (a b c d : ℕ) :
      Integrable (fun i => A.diff B a b i - A.diff B c d i) spectralMeasure :=
    (A.diff_int B a b).sub (A.diff_int B c d)
  simp only [curvature_eq]
  rw [integral_sub (hi _ _ _ _) (hi _ _ _ _),
    integral_sub (A.diff_int B _ _) (A.diff_int B _ _),
    integral_sub (A.diff_int B _ _) (A.diff_int B _ _)]
  simp only [diff_eq,delta,Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat]
  ring

def kernel : Kernel (fun i j => (A.table B i j).bg.mean) where
  Ω := Point
  μ := spectralMeasure
  a := A.transform
  b := B.transform
  ma := A.transform_m
  mb := B.transform_m
  ha := Eventually.of_forall A.transform_bound
  hb := Eventually.of_forall B.transform_bound
  square := by
    have h := A.curvature_int B 0 0
    unfold curvature at h
    simpa only [pow_zero,one_mul] using h
  identity := A.second_difference B

end Batch
end Unified.ConcreteSite
