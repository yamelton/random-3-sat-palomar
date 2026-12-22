module
public import ThreeSat.Stability.Response
import all ThreeSat.Stability.Response
@[expose] public section


open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability

def plus (z : Joint) (t : ℝ) := inc (U z.2) (W z.2) (t*z.1)
def minus (z : Joint) (t : ℝ) := dec (U z.2) (t*z.1)
def leftCost (t : ℝ) (z : Joint) :=
  (z.1:ℝ)^2*plusGain (U z.2) (W z.2) (t*z.1)
def rightCost (t : ℝ) (z : Joint) :=
  (z.1:ℝ)^2*minusGain (U z.2) (t*z.1)

def swapSigns (z : Joint) := (z.1, z.2.swap)
def seriesCost (t : ℝ) (z : Joint) := leftCost t (swapSigns z) + rightCost t z

def pointI (t : ℝ) (z : Joint) :=
  (deriv (plus z) t)^2*h (plus z t) + (deriv (minus z) t)^2*h (minus z t)

theorem at_message {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) :
    t*(z.1:ℝ) ∈ Ico (0:ℝ) 1 := by rw [mul_comm]; exact mul_mem z.1.property ht

theorem pointI_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) :
    pointI t z = leftCost t z + rightCost t z := by
  have hc : HasDerivAt (fun x : ℝ => x*z.1) (z.1:ℝ) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (z.1:ℝ)
  have hp := ((legal z.2).inc_deriv (at_message ht z)).comp t hc
  have hm := ((legal z.2).dec_deriv (at_message ht z)).comp t hc
  rw [pointI,plus,minus]
  change deriv (inc (U z.2) (W z.2) ∘ (fun x => x*z.1)) t ^ 2 * _ +
    deriv (dec (U z.2) ∘ (fun x => x*z.1)) t ^ 2 * _ = _
  rw [hp.deriv,hm.deriv]
  unfold leftCost rightCost plusGain minusGain
  ring

theorem left_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) : 0 ≤ leftCost t z :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (h_pos ((legal z.2).inc_range (at_message ht z))).le)

theorem right_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) : 0 ≤ rightCost t z :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (h_pos ((legal z.2).dec_range (at_message ht z))).le)

@[fun_prop] theorem left_meas (t : ℝ) : Measurable (leftCost t) := by
  unfold leftCost plusGain plusSlope inc free h
  fun_prop

@[fun_prop] theorem right_meas (t : ℝ) : Measurable (rightCost t) := by
  unfold rightCost minusGain minusSlope dec h
  fun_prop

theorem series_rep {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : Joint) :
    HasSum (fun j => t^j * ((z.1:ℝ)^(j+2)*B j (U z.2) (W z.2))) (seriesCost t z) := by
  have he := ((legal z.2).B_sum (at_message ht z)).mul_left ((z.1:ℝ)^2)
  rw [mul_add] at he
  apply he.congr_fun
  intro j
  rw [pow_add,mul_pow]
  ring

end ThreeSat.Stability
