module
public import ThreeSat.Bands.Growth
import all ThreeSat.Bands.Growth
public import ThreeSat.Bands.Ratio
import all ThreeSat.Bands.Ratio
@[expose] public section


/-! Continuation of the real square and cancellation in the
singular mode. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

theorem east_pair (j : ℕ) (t : Rear) (x u : ℝ) :
    (east j t).A (Mesh.line u x) = (Spectrum.root j x).val+ -(u:ℂ) ∧
    (east j t).B (Mesh.line u x) = t.val := by
  constructor <;> apply Complex.ext <;>
    simp [Motion.A,Motion.B,east,Spectrum.root,Spectrum.node,line_re,line_im]

theorem north_pair (s : Front) (k : ℕ) (x u : ℝ) :
    (north s k).A (Mesh.line u x) = s.val ∧
    (north s k).B (Mesh.line u x) = (Spectrum.tail k x).val+ -(u:ℂ) := by
  constructor <;> apply Complex.ext <;>
    simp [Motion.A,Motion.B,north,Spectrum.tail,Spectrum.node,line_re,line_im]

theorem mirror_term (m : Motion) (i : Index) (x u : ℝ) :
    term m.mirror i (Mesh.line u x) = conj (term m i (Mesh.line (-u) x)) := by
  have he : conj (Mesh.line (-u) x) = Mesh.line u x := by simp [Mesh.line]
  have ha : m.mirror.A (Mesh.line u x) = conj (m.A (Mesh.line (-u) x)) := by
    simp [Motion.A,Motion.mirror,he]
  have hb : m.mirror.B (Mesh.line u x) = conj (m.B (Mesh.line (-u) x)) := by
    simp [Motion.B,Motion.mirror,he]
  simp only [term,ha,hb,coeff_sym,map_mul]

theorem real_val (m : Motion) (i : Index) (x : ℝ) :
    realPart m i x = ((term m i x).re:ℂ) := by
  have hh := mirror_term m i x 0
  rw [neg_zero,line_zero] at hh
  rw [realPart,hh,Complex.add_conj]
  push_cast; ring

theorem extend_val (T : Design) (m : Motion) (y : Vector) (x : ℝ) (s : Front) (t : Rear)
    (hs : m.A x = s.val) (ht : m.B x = t.val) :
    extend T m y x = T.form y (s,t) := by
  simp only [extend,real_val,term,hs,ht,Design.form,poly,unitCol,col,front,rear,
    Complex.ofReal_sum,Complex.ofReal_mul]

theorem lift_east (T : Design) (j : ℕ) (t : Rear) (E D : Experiment) (r : ℝ≥0)
    (y : Vector) (x : ℝ) :
    lift T (east j t) E D r y x = part T E D r y (Spectrum.root j x,t) := by
  have he := east_pair j t x 0
  simp only [line_zero,Complex.ofReal_zero,neg_zero,add_zero] at he
  rw [lift,extend_val T _ _ _ _ _ he.1 he.2]
  simp only [extQ,avgQ,east_val,part,price,minor,chordWeight]
  push_cast
  rfl

theorem lift_north (T : Design) (s : Front) (k : ℕ) (E D : Experiment) (r : ℝ≥0)
    (y : Vector) (x : ℝ) :
    lift T (north s k) E D r y x = part T E D r y (s,Spectrum.tail k x) := by
  have he := north_pair s k x 0
  simp only [line_zero,Complex.ofReal_zero,neg_zero,add_zero] at he
  rw [lift,extend_val T _ _ _ _ _ he.1 he.2]
  simp only [extQ,avgQ,north_val,part,price,minor,chordWeight]
  push_cast
  rfl

theorem lift_zero (T : Design) (t : Rear) (E D : Experiment) (r : ℝ≥0) (y : Vector) :
    lift T (east 1 t) E D r y 0 = 0 ∧ deriv (lift T (east 1 t) E D r y) 0 = 0 := by
  have hh : (east 1 t).A 0 = 1 := by
    apply Complex.ext <;> norm_num [Motion.A,east,Spectrum.root,Spectrum.node]
  have he : extend T (east 1 t) y 0 = 0 := by
    have hz (i : Index) : realPart (east 1 t) i 0 = 0 := by
      have hw := real_val (east 1 t) i 0
      simpa [term,hh,coeff_factor] using hw
    simp [extend,hz]
  have hu := ((extend_control T (east 1 t) y).diff.differentiableAt width_mem).hasDerivAt
  have hq := ((ext_diff T (east 1 t) E D r).differentiableAt width_mem).hasDerivAt
  refine ⟨by simp [lift,he],?_⟩
  apply HasDerivAt.deriv
  convert! (hq.const_mul 2).mul (hu.pow 2) using 1
  simp [he]

theorem real_bound (m : Motion) (i : Index) (x u : ℝ) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : ℝ, |v|=|u| → ‖term m i (Mesh.line v x)‖^2 * b ≤ a) :
    ‖realPart m i (Mesh.line u x)‖^2 * b ≤ a := by
  rw [realPart,mirror_term,norm_div,Complex.norm_ofNat]
  have hd := norm_add_le (term m i (Mesh.line u x)) (conj (term m i (Mesh.line (-u) x)))
  rw [Complex.norm_conj] at hd
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hd (by norm_num)) 2) hb).trans ?_
  have hw := mul_nonneg (sq_nonneg (‖term m i (Mesh.line u x)‖-
    ‖term m i (Mesh.line (-u) x)‖)) hb
  linarith only [hw,h u rfl,h (-u) (abs_neg u)]

end ThreeSat.Bands
