module
public import ThreeSat.Split.Payment
import all ThreeSat.Split.Payment
public import ThreeSat.Analytic.Amplitude
import all ThreeSat.Analytic.Amplitude
public import ThreeSat.Polarized.Chord
import all ThreeSat.Polarized.Chord
@[expose] public section


/-! A scalar completion of the square replaces the infinite operator
comparison by a lower bound for a positive finite form. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Split

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open ThreeSat.Binomial

def chordWeight (E D : Experiment) (r : ℝ≥0) (z : Node) :=
  (2*exp (level D r z.1 z.2)+exp (level E r z.1 z.2))/3

variable {E D : Experiment} {r : ℝ≥0} {z : Node} {q : ℝ}

theorem weight_mem (h : E.Calibrated) (d : D.Calibrated) (r : ℝ≥0) (z : Node) :
    chordWeight E D r z ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold chordWeight; positivity,?_⟩
  have hw (A : Experiment) (ha : A.Calibrated) :=
    (Real.exp_le_one_iff.mpr (Analytic.level_nonpos ha r z.1 z.2))
  rw [chordWeight]
  linarith only [hw E h,hw D d]

theorem weight_m (E D : Experiment) (r : ℝ≥0) :
    Measurable (chordWeight E D r) :=
  ((measurable_const.mul (level_m D r).exp).add (level_m E r).exp).div_const _

namespace Design

variable (T : Design)

def cap (T : Design) := (1-T.τ)⁻¹
def reduce (T : Design) (q : ℝ) := q/(1-T.τ*q)
def comp (T : Design) (E D : Experiment) (r : ℝ≥0) (z : Node) :=
  T.cap-T.reduce (chordWeight E D r z)
def kernel (T : Design) (E D : Experiment) (r : ℝ≥0) (y : Vector) (z : Node) :=
  2*T.comp E D r z*T.form y z^2

theorem denom (hq : q ≤ 1) : 0 < 1-T.τ*q :=
  sub_pos.mpr ((mul_le_of_le_one_right T.pos.le hq).trans_lt T.lt)

theorem reduce_mono {p : ℝ} (hp : p ≤ q) (hq : q ≤ 1) : T.reduce p ≤ T.reduce q := by
  rw [reduce,reduce,div_le_div_iff₀ (T.denom (hp.trans hq)) (T.denom hq)]
  linarith only [hp]

theorem comp_mem (h : E.Calibrated) (d : D.Calibrated) (r : ℝ≥0) (z : Node) :
    T.comp E D r z ∈ Icc (0:ℝ) T.cap := by
  have hq := weight_mem h d r z
  rw [comp]
  refine ⟨sub_nonneg.mpr ((T.reduce_mono hq.2 le_rfl).trans_eq ?_),
    sub_le_self _ (div_nonneg hq.1 (T.denom hq.2).le)⟩
  rw [reduce,cap,mul_one,one_div]

theorem comp_m (E D : Experiment) (r : ℝ≥0) :
    Measurable (T.comp E D r) :=
  measurable_const.sub ((weight_m E D r).div
    (measurable_const.sub (measurable_const.mul (weight_m E D r))))

theorem kernel_m (E D : Experiment) (r : ℝ≥0) (y : Vector) :
    Measurable (T.kernel E D r y) :=
  (measurable_const.mul (T.comp_m E D r)).mul ((poly_meas _ _).pow_const _)

theorem kernel_i (F : Frame) (h : E.Calibrated) (d : D.Calibrated) (r : ℝ≥0) (y : Vector) :
    Integrable (T.kernel E D r y) F.law := by
  refine ((poly_norm F T.S (T.amps y)).scale T.cap).integrable.mono'
    (T.kernel_m _ _ _ _).aestronglyMeasurable (ae_of_all _ ?_)
  intro p
  have hp := T.comp_mem h d r p
  rw [kernel,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hp.1) (sq_nonneg _)),form]
  linarith only [mul_le_mul_of_nonneg_right hp.2 (sq_nonneg (poly T.S (T.amps y) p))]

theorem complete (hq : q ≤ 1) (f g : ℝ) :
    T.τ*q*f^2 ≤ (f-g)^2 + T.τ*T.reduce q*g^2 := by
  have hd := T.denom hq
  rw [reduce]
  apply le_of_mul_le_mul_left _ hd
  field_simp
  nlinarith only [sq_nonneg ((1-T.τ*q)*f-g)]

theorem point (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hr : 0 < (r:ℝ)) (y : Vector) (z : Node) :
    4*T.τ/(2*(r:ℝ))^2*liftAt E D r z + T.τ*T.kernel E D r y z ≤
      2*(diff E D z-T.form y z)^2 + T.τ*T.cap*(2*T.form y z^2) := by
  have hc : liftAt E D r z ≤ (2*(r:ℝ)*diff E D z)^2/2*chordWeight E D r z := by
    rw [liftAt,chordWeight,diff,← level_step r h d hp]
    exact Polarized.chord _ _
  have hn := mul_le_mul_of_nonneg_left hc
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) T.pos.le) (sq_nonneg (2*(r:ℝ))))
  rw [show 4*T.τ/(2*(r:ℝ))^2*((2*(r:ℝ)*diff E D z)^2/2*chordWeight E D r z) =
    2*T.τ*chordWeight E D r z*diff E D z^2 by field_simp; ring] at hn
  have hh := T.complete (weight_mem h d r z).2 (diff E D z) (T.form y z)
  rw [kernel,comp]
  linarith only [hh,hn]

end Design
end ThreeSat.Split
