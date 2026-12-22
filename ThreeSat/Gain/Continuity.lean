module
public import ThreeSat.Limits.Signs
import all ThreeSat.Limits.Signs
public import ThreeSat.Law.Measure
import all ThreeSat.Law.Measure
@[expose] public section


/-! Continuity of information along a sequence of calibrated experiments.
The diagonal series bounds every nonnegative partial loss. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info


def budget (E : Experiment) := ∫ p, xGap p ∂E.law

theorem moment_cost (j : ℕ) (p : Info.Point) :
    x p^(j+1)/(j+1:ℝ) ≤ xGap p * (2 * weight j) := by
  have he := tangent (xr p).1 zero_le_one j
  have hh : (j+1:ℝ)*(x p^j*(1-x p)) ≤ 1 := by
    rw [pow_succ,one_pow] at he
    linarith only [he,mul_nonneg (pow_nonneg (xr p).1 j) (xr p).1]
  have hl : x p^(j+1) ≤ x p^j := pow_le_pow_of_le_one (xr p).1 (xr p).2.le (by omega)
  have hu : (j+2:ℝ)*(x p^(j+1)*(1-x p)) ≤ 2 := by
    have hc := mul_le_mul_of_nonneg_right hl (xp p).le
    have hv : 0 ≤ (j:ℝ)*(x p^j*(1-x p)) :=
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (xr p).1 _) (xp p).le)
    nlinarith only [hh,hv,mul_le_mul_of_nonneg_left hc (show 0 ≤ (j:ℝ)+2 by positivity)]
  unfold xGap weight
  field_simp [(xp p)]
  nlinarith only [hu]

def Converges (F : ℕ → Experiment) (E : Experiment) :=
  ∀ i j, Tendsto (fun n => (F n).c i j) atTop (𝓝 (E.c i j))

namespace Converges
variable {F : ℕ → Experiment} {E : Experiment} {B : ℝ} (h : Converges F E)
include h

theorem prior (j : ℕ) : Tendsto (fun n => (F n).b j) atTop (𝓝 (E.b j)) := by
  simpa only [Experiment.c_zero] using h 0 j

theorem calibration (hc : ∀ n, (F n).Calibrated) : E.Calibrated := by
  intro l
  exact tendsto_nhds_unique (h 1 l) ((h.prior _).congr' (Eventually.of_forall fun n => (hc n l).symm))

theorem base (hb : ∀ n, budget (F n) ≤ B) :
    Tendsto (fun n => (F n).base) atTop (𝓝 E.base) := by
  simp_rw [← fun G : Experiment => G.base_log.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound := fun j => B*(2*weight j))
    ((weight_sum.summable.mul_left 2).mul_left B)
  · exact fun i => (h.prior (i+1)).div_const _
  refine Eventually.of_forall fun n j => ?_
  have hi := ((F n).b_mean (j+1)).div (j+1:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (hi.nonneg (fun p =>
    div_nonneg (pow_nonneg (xr p).1 _) (by positivity)))]
  exact (hi.mono ((Mean.of_int (F n).finite).mul (2*weight j)) (moment_cost j)).trans
    (mul_le_mul_of_nonneg_right (hb n) (mul_nonneg (by norm_num) (weight_pos j).le))

theorem loss (hc : ∀ n, (F n).Calibrated) (hb : ∀ n, budget (F n) ≤ B) :
    Tendsto (fun n => (F n).loss) atTop (𝓝 E.loss) := by
  refine envelope_limit (a := fun n => (F n).remaining) (b := fun n => (F n).whole)
    (fun n i => ((F n).remaining_bounds (hc n) i).1)
    (fun n i => ((F n).remaining_bounds (hc n) i).2)
    (fun n => (F n).loss_series) (fun n => (F n).base_series)
    (fun i => ((h 1 i.2).sub (h (i.1+2) i.2)).const_mul (weight i.1))
    (fun i => ((h.prior (1+i.2)).sub (h.prior (i.1+2+i.2))).const_mul (weight i.1))
    E.loss_series E.base_series (h.base hb)

theorem gain (hc : ∀ n, (F n).Calibrated) (hb : ∀ n, budget (F n) ≤ B) :
    Tendsto (fun n => (F n).gain) atTop (𝓝 E.gain) := by
  simp only [Experiment.gain_eq]
  exact (h.base hb).sub (h.loss hc hb)

end Converges
end ThreeSat.Gain
