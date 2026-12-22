module
public import ThreeSat.Bands.Buffer
import all ThreeSat.Bands.Buffer
@[expose] public section


/-! A cubic minorant of the complementary multiplier. This removes
the need to locate poles of the resolvent in the complex strip. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

variable (T : Design)

def minor (q : ℝ) := T.cap*(1-q)*(1+T.τ*q+(T.τ*q)^2)
def price (E D : Experiment) (r : ℝ≥0) (z : Node) := minor T (chordWeight E D r z)
def part (E D : Experiment) (r : ℝ≥0) (y : Vector) (z : Node) :=
  2*price T E D r z*T.form y z^2

theorem cap_pos : 0 < T.cap := inv_pos.mpr (sub_pos.mpr T.lt)

theorem minor_nn {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) : 0 ≤ minor T q :=
  mul_nonneg (mul_nonneg (cap_pos T).le (sub_nonneg.mpr h.2))
    (add_nonneg (add_nonneg zero_le_one (mul_nonneg T.pos.le h.1)) (sq_nonneg _))

theorem minor_le {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) :
    minor T q ≤ T.cap - T.reduce q := by
  apply le_of_mul_le_mul_left _ (T.denom h.2)
  rw [minor,Design.reduce,mul_sub (1-T.τ*q) T.cap,mul_div_cancel₀ _ (T.denom h.2).ne']
  have he : T.cap*(1-T.τ) = 1 := inv_mul_cancel₀ (sub_pos.mpr T.lt).ne'
  have hw := mul_nonneg (mul_nonneg (cap_pos T).le (sub_nonneg.mpr h.2))
    (pow_nonneg (mul_nonneg T.pos.le h.1) 3)
  linarith only [hw,congrArg (fun x : ℝ => x*q) he]

theorem minor_anti {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) :
    minor T q ≤ minor T p := by
  have he (x : ℝ) : minor T x =
      T.cap - x - T.τ*x^2 - T.cap*T.τ^2*x^3 := by
    have hh : T.cap*(1-T.τ) = 1 := inv_mul_cancel₀ (sub_pos.mpr T.lt).ne'
    rw [minor]
    linear_combination -(x+T.τ*x^2) * hh
  rw [he,he]
  have hw := T.pos
  have hc := cap_pos T
  gcongr

variable {E D : Experiment} {r : ℝ≥0}

theorem part_between (h : E.Calibrated) (d : D.Calibrated)
    (r : ℝ≥0) (y : Vector) (z : Node) :
    part T E D r y z ∈ Icc (0:ℝ) (T.kernel E D r y z) := by
  have hh := weight_mem h d r z
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) (minor_nn T hh)) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (minor_le T hh)
      (by norm_num)) (sq_nonneg _)⟩

theorem part_meas (E D : Experiment) (r : ℝ≥0) (y : Vector) :
    Measurable (part T E D r y) := by
  have hm := weight_m E D r
  have hf : Measurable (T.form y) := poly_meas _ _
  unfold part price minor; fun_prop

theorem part_int (F : Frame) (h : E.Calibrated) (d : D.Calibrated)
    (r : ℝ≥0) (y : Vector) :
    Integrable (part T E D r y) F.law := by
  apply (T.kernel_i F h d r y).mono' (part_meas T _ _ _ _).aestronglyMeasurable
  apply ae_of_all
  intro z
  have hh := part_between T h d r y z
  exact (Real.norm_of_nonneg hh.1).le.trans hh.2

def avgQ (m : Motion) (E D : Experiment) (r : ℝ≥0) (z : ℂ) :=
  (2*Complex.exp (m.value D r z)+Complex.exp (m.value E r z))/3
def extQ (m : Motion) (E D : Experiment) (r : ℝ≥0) (z : ℂ) :=
  let q := avgQ m E D r z
  (T.cap:ℂ)*(1-q)*(1+T.τ*q+(T.τ*q)^2)

theorem ext_diff (m : Motion) (E D : Experiment) (r : ℝ≥0) :
    DifferentiableOn ℂ (extQ T m E D r) (strip width) := by
  have hd := m.value_diff D r
  have he := m.value_diff E r
  unfold extQ avgQ
  dsimp only
  fun_prop

theorem avgQ_le (m : Motion) (h : Match E D r) {z : ℂ} (hz : z ∈ strip width) :
    ‖avgQ m E D r z‖ ≤ 500 := by
  rw [avgQ,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<3)]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [m.exp_bound h.left hz,m.exp_bound h.right hz])

theorem ext_bound (ht : T.τ ≤ 1/2) (m : Motion) (h : Match E D r)
    {z : ℂ} (hz : z ∈ strip width) :
    ‖extQ T m E D r z‖ ≤ 100000000 := by
  let q := avgQ m E D r z
  have hq : ‖q‖ ≤ 500 := avgQ_le m h hz
  have he : ‖(T.τ:ℂ)*q‖ ≤ 250 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg T.pos.le]
    exact (mul_le_mul ht hq (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : ‖(T.cap:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (cap_pos T).le,Design.cap,← one_div,
      div_le_iff₀ (sub_pos.mpr T.lt)]; linarith
  have hw : ‖1-q‖ ≤ 501 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hq])
  have hs : ‖1+(T.τ:ℂ)*q+((T.τ:ℂ)*q)^2‖ ≤ 65000 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    have ha := norm_add_le (1:ℂ) ((T.τ:ℂ)*q)
    rw [norm_one] at ha
    nlinarith only [ha,he,norm_nonneg ((T.τ:ℂ)*q)]
  unfold extQ
  dsimp only
  rw [norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul hc hw (norm_nonneg _) (by norm_num)) hs
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

end ThreeSat.Bands

