module
public import ThreeSat.Analytic.Major
import all ThreeSat.Analytic.Major
@[expose] public section


/-! Any certified list of upper bounds on real powers can be used
to reduce the mass lost in the second coordinate. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

open ThreeSat.Spectrum

def index (t : Rear) := ⌊2*t.val.re+1⌋₊
def rightCap (v : ℕ → ℝ) (t : Rear) := v (index t)

theorem index_tail (k : ℕ) (x : ℝ) : index (Spectrum.tail k x) = k := by
  change ⌊2*(((k:ℝ)-1)/2)+1⌋₊ = k
  rw [show 2*((k-1:ℝ)/2)+1=k by ring,Nat.floor_natCast]

theorem index_le (t : Rear) : (index t:ℝ)/2 ≤ t.val.re+1/2 := by
  have he : 0 ≤ 2*t.val.re+1 := by linarith [t.2]
  unfold index; linarith [Nat.floor_le he]

@[fun_prop] theorem index_m : Measurable index := by unfold index; fun_prop

theorem right_meas (v : ℕ → ℝ) : Measurable (rightCap v) :=
  (measurable_of_countable v).comp index_m

variable {E D : Experiment} {r : ℝ≥0} {A : Densities} {v : ℕ → ℝ} {b : ℝ}

theorem right_mean (h : Canonical A) (hn : ∀ i, 0 ≤ v i)
    (hs : HasSum (fun j => v j*Mesh.mass j) b) :
    Mean (bottomBand A).law (rightCap v) b := by
  have hw (k : ℕ) : Mean volume
      (fun x => (bottomBand A).weight k x * rightCap v ((bottomBand A).loc k x))
      (v k*Mesh.mass k) :=
    ((h.total k).scale (v k)).congr (fun x => by
      change _ = denominator A k x * v (index (Spectrum.tail k x))
      rw [h.rows,index_tail,mul_comm])
  have he := Modes.of_mean hw hs
  have hi := (bottomBand A).nonneg (right_meas v) (fun _ => hn _) he
  exact ⟨hi,(hasSum_integral_measure hi).unique ((bottomBand A).lift_sum (right_meas v) he)⟩

theorem prior_anti (E : Experiment) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    priorPower E b ≤ priorPower E a :=
  (prior_mean E (by linarith : -1 ≤ b)).mono (prior_mean E (by linarith : -1 ≤ a))
    (fun p => Real.rpow_le_rpow_of_exponent_ge (pre_ok p).1 (pre_ok p).2 hb)

def CoversPowers (E : Experiment) (r : ℝ≥0) (v : ℕ → ℝ) :=
  ∀ k : ℕ, exp (ceiling E r ((k:ℝ)/2)) ≤ v k

theorem CoversPowers.nn (h : CoversPowers E r v) (k : ℕ) : 0 ≤ v k :=
  (exp_pos _).le.trans (h _)

theorem CoversPowers.bound (h : CoversPowers E r v) (t : Rear) :
    actual E r t ≤ rightCap v t := by
  apply le_trans _ (h (index t))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (prior_anti _ (by positivity) (index_le _)) _) (by positivity))

theorem abscissa_ne {N : ℝ} (hn : 0 < N) (i : ℤ) : abscissa N i ≠ 0 := by
  apply div_ne_zero _ hn.ne'
  rcases lt_or_ge i 0 with h|h
  · have : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    linarith
  · have : 0 ≤ (i:ℝ) := by exact_mod_cast h
    linarith

theorem cover (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hs : Safe E r) (ha : Canonical A) {N : ℝ} (hn : 0 < N)
    (hv : CoversPowers E r v) (hb : HasSum (fun j => v j*Mesh.mass j) b) :
    Cover A N (liftAt E D r) (rightCap v) rowCap v capMass b := by
  refine ⟨rowCap_nn,hv.nn,fun i y => ?_,fun k x => by simp [rightCap,index_tail],
    fun y => hv.nn _,cap_sum,hb,right_mean ha hv.nn hb⟩
  rw [Mesh.s,capS,weightAt,weightAt,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((major h d hp hs ha i.1 (abscissa_ne hn i.2) y).trans
    (mul_le_mul_of_nonneg_left (hv.bound y) (mul_nonneg (rowCap_nn _) (density_nn _ _)))) hn.le

def chargeError (A : Densities) (N b : ℝ) (v : ℕ → ℝ) (S T : Finset Pick) :=
  Mesh.loss A N width capMass b (800000*toll width N) (33000*toll width N) rowCap v S T

theorem grid_bound (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hs : Safe E r) (ha : Canonical A) {N : ℝ} (hn : 0 < N)
    (hv : CoversPowers E r v) (hb : HasSum (fun j => v j*Mesh.mass j) b)
    (S T : Finset Pick) :
    (∫ z, liftAt E D r z ∂(frame A).law) ≤ kept A N (liftAt E D r) S T +
      chargeError A N b v S T :=
  (Match.of_prior h d hp hs).quadrature ha hn (cover h d hp hs ha hn hv hb) S T

end ThreeSat.Analytic
