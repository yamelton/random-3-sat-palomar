module
public import ThreeSat.Bands.Boundary
import all ThreeSat.Bands.Boundary
public import ThreeSat.Bands.Variable
import all ThreeSat.Bands.Variable
@[expose] public section


/-! Marginal integrals of the envelopes. All costs are sums over
the finite set of retained columns. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

variable (T : Design) (y : Vector)

theorem budget_meas {X : Type} [MeasurableSpace X] {f : X → Index → ℝ}
    (hm : ∀ i, Measurable (fun x => f x i)) :
    Measurable (fun x => budget T y (f x)) :=
  measurable_const.mul (measurable_const.mul
    (Finset.measurable_fun_sum _ fun i _ => (hm i).mul measurable_const))

theorem budget_mean {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → Index → ℝ} {a : Vector} (h : ∀ i, Mean μ (fun x => f x i) (a i)) :
    Mean μ (fun x => budget T y (f x)) (budget T y a) :=
  ((Mean.finite_sum T.S fun i _ => (h i).mul (T.amps y i ^ 2)).scale T.S.card).scale _

def cL (i : Index) := 96 * (((i.1:ℝ)+1)^2 * Info.weight i.1)
def cR (i : Index) := ((i.2:ℝ)+1)^2
def bL (t : Rear) := budget T y (fun i => cL i * ‖rear i.2 t‖^2)
def bR (s : Front) := budget T y (fun i => ‖front i.1 s‖^2 * cR i)
def totR := budget T y (fun i => Info.weight i.1 * cR i)

theorem leftEnv_meas (t : Rear) : Measurable (leftEnv T y t) :=
  budget_meas _ _ (f:=fun s i => 96 * frontBuffer i.1 s * ‖rear i.2 t‖^2)
    fun _ => (measurable_const.mul (frontBuffer_meas _)).mul measurable_const
theorem rightEnv_meas (s : Front) : Measurable (rightEnv T y s) :=
  budget_meas _ _ (f:=fun t i => ‖front i.1 s‖^2 * rearBuffer i.2 t)
    fun _ => measurable_const.mul (rearBuffer_meas _)

theorem left_mean (F : Frame) (t : Rear) : Mean F.σ (leftEnv T y t) (bL T y t) :=
  budget_mean T y (f:=fun s i => 96 * frontBuffer i.1 s * ‖rear i.2 t‖^2)
    (a:=fun i => cL i * ‖rear i.2 t‖^2)
    fun i => ((frontBuffer_mean F i.1).scale 96).mul _
theorem right_mean (F : Frame) (s : Front) : Mean F.τ (rightEnv T y s) (bR T y s) :=
  budget_mean T y (f:=fun t i => ‖front i.1 s‖^2 * rearBuffer i.2 t)
    (a:=fun i => ‖front i.1 s‖^2 * cR i)
    fun i => (rearBuffer_mean F i.2).scale _
theorem integrated (F : Frame) : Mean F.σ (bR T y) (totR T y) :=
  budget_mean T y (f:=fun s i => ‖front i.1 s‖^2 * cR i)
    (a:=fun i => Info.weight i.1 * cR i) fun i => (front_mean F _).mul _

variable {E D : Experiment} {r : ℝ≥0}

theorem poly_bound (s : Front) (t : Rear) :
    T.form y (s,t)^2 ≤ T.S.card *
      ∑ i ∈ T.S, ‖front i.1 s‖^2 * ‖rear i.2 t‖^2 * T.amps y i^2 := by
  have hw := sum_mul_sq_le_sq_mul_sq T.S (fun _ => (1:ℝ))
    (fun i => unitCol i (s,t) * T.amps y i)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at hw
  refine hw.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro i _
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (col i (s,t))) 2
  simpa only [unitCol,sq_abs,col,norm_mul,mul_pow] using he

theorem col_int (F : Frame) (h : E.Calibrated) (d : D.Calibrated) (r : ℝ≥0) (t : Rear) :
    Integrable (fun s => part T E D r y (s,t)) F.σ := by
  have he := (((Mean.finite_sum T.S fun i _ =>
    ((front_mean F i.1).mul (‖rear i.2 t‖^2)).mul (T.amps y i^2)).scale T.S.card).scale (2*T.cap))
  refine he.integrable.mono'
    ((part_meas T _ _ _ _).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (part_between T h d r y (s,t)).1]
  apply (part_between T h d r y (s,t)).2.trans
  rw [Design.kernel]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (T.comp_mem h d r (s,t)).2 (by norm_num))
    (poly_bound T y s t) (sq_nonneg _) (mul_nonneg (by norm_num) (cap_pos T).le)

end ThreeSat.Bands

