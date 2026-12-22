module
public import ThreeSat.Bands.Axis
import all ThreeSat.Bands.Axis
@[expose] public section


/-! Explicit bounds on both edges of the shifted contours. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

variable {u : ℝ} (hu : |u| = width)

include hu in
theorem east_bound (j : ℕ) (t : Rear) (i : Index) (x : ℝ) :
    ‖realPart (east j t) i (Mesh.line u x)‖^2 * ‖divisor j x‖ ≤
      96 * frontBuffer i.1 (Spectrum.root j x) * ‖rear i.2 t‖^2 *
        ‖divisor j (Mesh.line u x)‖ := by
  apply real_bound _ _ _ _ (norm_nonneg _)
  intro v hv
  obtain ⟨ha,hb⟩ := east_pair j t x v
  have he : ‖divisor j (Mesh.line v x)‖ = ‖divisor j (Mesh.line u x)‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show v^2=u^2 by rw [← sq_abs v,hv,sq_abs]) with rfl|rfl
    · rfl
    have hh : Mesh.line (-u) x = conj (Mesh.line u x) := by simp [Mesh.line]
    rw [hh]
    have hs : divisor j (conj (Mesh.line u x)) = conj (divisor j (Mesh.line u x)) := by
      match j with
      | 0 | 1 | _+2 => simp [divisor,map_ofNat]
    rw [hs,Complex.norm_conj]
  have hw := shifted_front j i.1 x (hv.trans hu).le (b:= -(v:ℂ)) (Or.inr rfl)
  rw [he] at hw
  rw [term,ha,hb,norm_mul,mul_pow,mul_right_comm,mul_right_comm (96*_) _ ‖divisor _ _‖]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

include hu in
theorem north_bound (s : Front) (k : ℕ) (i : Index) (x : ℝ) :
    ‖realPart (north s k) i (Mesh.line u x)‖^2 * 1 ≤
      ‖front i.1 s‖^2 * rearBuffer i.2 (Spectrum.tail k x) * 1 := by
  apply real_bound _ _ _ _ zero_le_one
  intro v hv
  obtain ⟨ha,hb⟩ := north_pair s k x v
  have hw : ‖-(v:ℂ)‖ ≤ 1 := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,hv,hu]; norm_num [width]
  rw [term,ha,hb,norm_mul,mul_pow,mul_one,mul_one]
  exact mul_le_mul_of_nonneg_left (back_shift _ hw _) (sq_nonneg _)

variable {T : Design} {E D : Experiment} {r : ℝ≥0}

def budget (T : Design) (y : Vector) (f : Index → ℝ) :=
  200000000 * ((T.S.card:ℝ) * ∑ i ∈ T.S, f i * T.amps y i ^ 2)

theorem lift_bound (ht : T.τ ≤ 1/2) (h : Match E D r) (y : Vector) (m : Motion)
    (f : Index → ℝ) {z : ℂ} (hz : z ∈ strip width)
    {b c : ℝ} (hb : 0 ≤ b)
    (he : ∀ i, ‖realPart m i z‖^2 * b ≤ f i * c) :
    ‖lift T m E D r y z‖ * b ≤ budget T y f * c := by
  have hw := finite_square T.S (fun i => realPart m i z*T.amps y i)
  have hc : ‖2*extQ T m E D r z‖ ≤ 200000000 := by
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [ext_bound T ht m h hz]
  rw [lift,norm_mul,norm_pow,extend]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hw (sq_nonneg _) (by norm_num)) hb).trans
  unfold budget
  rw [mul_assoc,mul_assoc,mul_assoc 200000000 _ c,mul_assoc _ _ c]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_right_comm,
    mul_right_comm (f i)]
  exact mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)

def leftEnv (T : Design) (y : Vector) (t : Rear) (s : Front) :=
  budget T y (fun i => 96 * frontBuffer i.1 s * ‖rear i.2 t‖^2)
def rightEnv (T : Design) (y : Vector) (s : Front) (t : Rear) :=
  budget T y (fun i => ‖front i.1 s‖^2 * rearBuffer i.2 t)

theorem left_bound (ht : T.τ ≤ 1/2) (h : Match E D r) (y : Vector) (j : ℕ) (t : Rear)
    {u : ℝ} (hu : |u| = width) (x : ℝ) :
    ‖quotient j (lift T (east j t) E D r y) (Mesh.line u x)‖ * ‖divisor j x‖ ≤
      leftEnv T y t (Spectrum.root j x) := by
  have hh (hj : j=1) : lift T (east j t) E D r y 0 = 0 ∧ deriv (lift T (east j t) E D r y) 0 = 0 :=
    hj.symm ▸ lift_zero T t E D r y
  have hz : Mesh.line u x ≠ 0 := by
    intro he
    have hw := line_im u x
    rw [he,Complex.zero_im] at hw
    rw [← hw,abs_zero] at hu
    exact width_pos.ne hu
  have hd : 0 < ‖divisor j (Mesh.line u x)‖ := by
    apply norm_pos_iff.mpr
    match j with
    | 0 => exact divisor_nonzero (line_mem hu.le _)
    | 1 => simp [divisor,hz]
    | _+2 => simp [divisor]
  apply le_of_mul_le_mul_right _ hd
  rw [mul_right_comm,← norm_mul,quotient_identity hh (line_mem hu.le _) hz]
  exact lift_bound ht h y _ _ (line_mem hu.le _) (norm_nonneg _) (fun i => east_bound hu j t i x)

theorem right_bound (ht : T.τ ≤ 1/2) (h : Match E D r) (y : Vector) (s : Front) (k : ℕ)
    {u : ℝ} (hu : |u| = width) (x : ℝ) :
    ‖lift T (north s k) E D r y (Mesh.line u x)‖ ≤
      rightEnv T y s (Spectrum.tail k x) := by
  simpa only [mul_one] using! lift_bound ht h y (north s k)
    (fun i => ‖front i.1 s‖^2 * rearBuffer i.2 (Spectrum.tail k x)) (line_mem hu.le _)
    zero_le_one (c:=1) (fun i => north_bound hu s k i x)

end ThreeSat.Bands
