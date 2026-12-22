module
public import ThreeSat.Bands.Cubic
import all ThreeSat.Bands.Cubic
@[expose] public section


/-! Closure of analytic functions of polynomial growth under the
operations used to form a column and its real part. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

structure Controlled (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (strip width)
  grows : Growth width f

namespace Controlled
variable {f g : ℂ → ℂ}

theorem const (a : ℂ) : Controlled (fun _ => a) :=
  ⟨differentiableOn_const _,Growth.bound (M := ‖a‖) fun _ _ => le_rfl⟩

theorem id : Controlled (fun z => z) := by
  refine ⟨differentiableOn_id,1,1,le_rfl.trans (by norm_num),fun z hz => ?_⟩
  have he := Complex.norm_le_abs_re_add_abs_im z
  have hw := show |z.im| ≤ 9/20 from hz
  rw [one_mul,pow_one]
  have hh := sq_nonneg (|z.re|-1/2)
  rw [sub_sq,sq_abs] at hh
  linarith only [he,hw,hh]

theorem add (h : Controlled f) (j : Controlled g) : Controlled (fun z => f z+g z) := by
  obtain ⟨a,A,hA,ha⟩ := h.grows
  obtain ⟨b,B,hB,hb⟩ := j.grows
  refine ⟨h.diff.add j.diff,a+b,A+B,add_nonneg hA hB,fun z hz => ?_⟩
  rw [add_mul]
  have hu : 1 ≤ 1+z.re^2 := le_add_of_nonneg_right (sq_nonneg _)
  apply (norm_add_le _ _).trans
  exact add_le_add ((ha z hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu (Nat.le_add_right _ _)) hA))
    ((hb z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_add_left _ _)) hB))

theorem mul (h : Controlled f) (j : Controlled g) : Controlled (fun z => f z*g z) := by
  obtain ⟨a,A,hA,ha⟩ := h.grows
  obtain ⟨b,B,hB,hb⟩ := j.grows
  refine ⟨h.diff.mul j.diff,a+b,A*B,mul_nonneg hA hB,fun z hz => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm A]
  exact mul_le_mul (ha z hz) (hb z hz) (norm_nonneg _) (by positivity)

theorem sub (h : Controlled f) (j : Controlled g) : Controlled (fun z => f z-g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((const (-1)).mul j)
theorem div (h : Controlled f) (a : ℂ) : Controlled (fun z => f z/a) := by
  simpa only [div_eq_mul_inv] using h.mul (const a⁻¹)

theorem polynomial (h : Controlled f) (n : ℕ) :
    Controlled (fun z => coeff (f z) n) := by
  induction n with
  | zero => exact const 1
  | succ n ih =>
    simp only [coeff]
    exact (ih.mul ((const _).sub h)).div _

theorem sum {J : Type} (S : Finset J) (a : J → ℂ → ℂ) (ha : ∀ i, Controlled (a i)) :
    Controlled (fun z => ∑ i ∈ S, a i z) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert i S hi ih => simp only [sum_insert hi]; exact (ha i).add ih

theorem quot (j : ℕ) (h : Controlled f) (he : j=1 → f 0 = 0 ∧ deriv f 0 = 0) :
    Controlled (quotient j f) := by
  have hd := quotient_diff j h.diff
  have hs : Metric.closedBall (0:ℂ) width ⊆ strip width := by
    intro w hw
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    exact (Complex.abs_im_le_norm w).trans hw
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:ℂ) width).exists_bound_of_continuousOn
    (hd.continuousOn.mono hs)
  obtain ⟨k,B,hB,hb⟩ := h.grows
  refine ⟨hd,k,max c (6*B),le_max_of_le_right (by positivity),fun z hz => ?_⟩
  rcases le_total ‖z‖ width with hw|hw
  · have hh := hc z (by simpa using hw)
    exact (hh.trans (le_max_left _ _)).trans (le_mul_of_one_le_right
      ((norm_nonneg _).trans (hh.trans (le_max_left _ _)))
      (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))))
  apply (quotient_bound he hz hw).trans
  exact (mul_le_mul_of_nonneg_left (hb z hz) (by norm_num : (0:ℝ) ≤ 6)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Controlled

def term (m : Motion) (i : Index) (z : ℂ) :=
  coeff (m.A z) (i.1+2)*coeff (m.B z) i.2
def realPart (m : Motion) (i : Index) (z : ℂ) :=
  (term m i z+term m.mirror i z)/2
def extend (T : Design) (m : Motion) (y : Vector) (z : ℂ) :=
  ∑ i ∈ T.S, realPart m i z*T.amps y i
def lift (T : Design) (m : Motion) (E D : Experiment) (r : ℝ≥0) (y : Vector) (z : ℂ) :=
  2*extQ T m E D r z*extend T m y z^2

theorem term_control (m : Motion) (i : Index) : Controlled (term m i) := by
  have ha (a : ℂ) (c : ℝ) : Controlled (fun z => a+c*z*I) :=
    (Controlled.const a).add (((Controlled.const c).mul Controlled.id).mul (Controlled.const I))
  exact ((ha m.a m.c).polynomial _).mul ((ha m.b m.e).polynomial _)

theorem extend_control (T : Design) (m : Motion) (y : Vector) : Controlled (extend T m y) :=
  Controlled.sum T.S (fun i z => realPart m i z*T.amps y i) fun i =>
    (((term_control m i).add (term_control m.mirror i)).div 2).mul (Controlled.const _)

theorem lift_control {T : Design} (ht : T.τ ≤ 1/2) (m : Motion)
    {E D : Experiment} {r : ℝ≥0} (h : Match E D r) (y : Vector) :
    Controlled (lift T m E D r y) := by
  have he : Controlled (extQ T m E D r) :=
    ⟨ext_diff _ _ _ _ _,Growth.bound (M := 100000000) (fun _ => ext_bound _ ht _ h)⟩
  have hu := extend_control T m y
  unfold lift; simp only [sq]
  exact ((Controlled.const 2).mul he).mul (hu.mul hu)

end ThreeSat.Bands

