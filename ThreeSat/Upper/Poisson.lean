module
public import ThreeSat.Upper.Site
import all ThreeSat.Upper.Site
public import ThreeSat.Upper.RealEnd
import all ThreeSat.Upper.RealEnd
public import OAI.Probability.SATComputability.PoissonKilling
import all OAI.Probability.SATComputability.PoissonKilling
@[expose] public section


/-!
Average the discrete comparisons over the Poisson number of opportunities.
The two-sign moments factor exactly at this stage. Only first and second
moments of the count are needed on the clause side.
-/

open OAI.DilutedSpinGlass OAI.FixedClauseThreshold.Computability
open Real MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace ThreeSat.Upper
variable {A : Type*} [Fintype A] {n : ℕ}

def signMoment (r : ℝ) (g : ℕ → ℝ) (i : ℕ) :=
  exp ((3*r/2)*(g i-1))

def star (a r : ℝ) (H : ℕ) (g : ℕ → ℝ) :=
  siteCut a H (fun i j => signMoment r g i * signMoment r g j)

theorem star_average [NeZero n] (T : Trial A) (a : ℝ) (H : ℕ) (r : ℝ≥0) :
    (∫ d : ℕ, siteCut a H (fun i j => (rate T n i j)^d)
      ∂poissonMeasure (3*r*n)) = star a r H T.gap := by
  have hint (i j : ℕ) := poisson_power_integrable (3*r*n) (rate_unit (n := n) T i j).1
  rw [integral_siteCut (f := fun d i j => (rate T n i j)^d) hint]
  unfold star
  congr 1
  funext i j
  rw [poisson_power_integral _ (rate_unit T i j).1, signMoment, signMoment, ← Real.exp_add]
  congr 1
  push_cast
  unfold rate
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

def endpointError (v : ℝ) (d : ℕ) := 2*d/9 + ((d : ℝ)/3-v)^2

theorem error_repr (v : ℝ≥0) (d : ℕ) :
    endpointError v d = 2/9*d + (d-(↑(3*v : ℝ≥0) : ℝ))^2/9 := by
  unfold endpointError
  push_cast
  ring

theorem error_integrable (v : ℝ≥0) :
    Integrable (endpointError v) (poissonMeasure (3*v)) := by
  rw [show endpointError v = _ from funext (error_repr v)]
  exact ((poisson_integrable_count _).const_mul _).add ((integrable_sq_deviation _).div_const _)

theorem error_mean (v : ℝ≥0) :
    (∫ d, endpointError v d ∂poissonMeasure (3*v)) = v := by
  simp_rw [error_repr]
  rw [integral_add ((poisson_integrable_count _).const_mul _)
      ((integrable_sq_deviation _).div_const _), integral_const_mul, integral_div,
    poisson_mean, poisson_variance]
  push_cast
  ring

theorem finite_comparison [NeZero n] (T : Trial A) {a : ℝ} (ha : 0 ≤ a)
    (H d m : ℕ) (v : ℝ) {b : ℝ} (hb : 0 < b) :
    n * siteCut a H (fun i j => (rate T n i j)^d) ≤
      a * (relaxedFixedMinimum n m + |(m : ℝ)-v| + b + endpointError v d/b)
      + d * ((2/3)*T.clauseTerm a) := by
  apply (unary_end T ha H d).trans
  apply (interpolation ha T FiniteLaw.uniform d _ (pure_valid _)).trans
  rw [real_end]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (real_end_bound (n := n) d m v hb) ha) _

/-- Finite inequality with explicit count error. No limit in n, H or a
has been taken. -/
theorem poisson_comparison [NeZero n] (T : Trial A) {a : ℝ} (ha : 0 ≤ a)
    (H m : ℕ) (r : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    n * star a r H T.gap ≤
      a * (relaxedFixedMinimum n m + |(m : ℝ)-(r : ℝ)*n| + b + (r : ℝ)*n/b)
      + 2 * r * n * T.clauseTerm a := by
  let v : ℝ≥0 := r * n
  let μ := poissonMeasure (3*v)
  let c := relaxedFixedMinimum n m + |(m : ℝ)-(v : ℝ)| + b
  let w := 2/3 * T.clauseTerm a
  let f := fun d i j => (rate T n i j)^d
  have hi : Integrable (fun d => (n : ℝ) * siteCut a H (f d)) μ :=
    (integrable_siteCut (f := f) (fun i j =>
      poisson_power_integrable _ (rate_unit T i j).1) a H).const_mul _
  have he := (error_integrable v).div_const b
  have hj : Integrable (fun d : ℕ => a * (c + endpointError v d/b)) μ :=
    ((integrable_const c).add he).const_mul _
  have hk := (poisson_integrable_count (3*v)).mul_const w
  have h : (∫ d : ℕ, (n : ℝ) * siteCut a H (f d) ∂μ) ≤
      ∫ d : ℕ, a * (c + endpointError v d/b) + d*w ∂μ :=
    integral_mono hi (hj.add hk) (fun d => finite_comparison T ha H d m v hb)
  rw [integral_const_mul, integral_add hj hk, integral_const_mul,
    integral_add (integrable_const c) he, integral_const, probReal_univ, one_smul,
    integral_div, integral_mul_const] at h
  unfold μ at h
  rw [error_mean, poisson_mean] at h
  have hs : (∫ d, siteCut a H (f d) ∂poissonMeasure (3*v)) = star a r H T.gap := by
    unfold v f
    rw [← mul_assoc, star_average]
  rw [hs] at h
  dsimp only [c, v, w] at h
  push_cast at h
  linarith only [h]

end ThreeSat.Upper
