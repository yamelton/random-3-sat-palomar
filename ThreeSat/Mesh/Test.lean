module
public import ThreeSat.Mesh.Canonical
import all ThreeSat.Mesh.Canonical
@[expose] public section


/-! Quadrature on a single row of either of the two Mellin measures.
The value at frequency zero can be assigned arbitrarily. -/
open MeasureTheory Set Real Finset Filter Asymptotics
open scoped FourierTransform ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mesh

open ThreeSat.Spectrum

def Test (d : ℝ) (g : ℝ → ℝ) (v : ℂ → ℂ) (M : ℝ) :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (strip d) ∧ Growth d f ∧
    (∀ x : ℝ, x ≠ 0 → f x * v x = (g x:ℂ)) ∧
    (∀ u : ℝ, |u| = d → ∀ x : ℝ, ‖f (line u x)‖ ≤ M)

variable {A : Densities} {D d M : ℝ} {g : ℝ → ℝ} {n : ℕ}

theorem Growth.scale {f : ℂ → ℂ} (h : Growth d f) (c : ℝ) :
    Growth d (fun z => c * f z) := by
  obtain ⟨k,C,hC,h⟩ := h
  exact ⟨k,|c| * C,by positivity,fun z hz => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg _)⟩

theorem toll_nn (hd : 0 < d) (hD : 0 < D) : 0 ≤ toll d D := by
  have he : 0 < 1-exp (-2*π*(D*d)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by rw [neg_mul,neg_mul]; exact neg_neg_of_pos (by positivity)))
  unfold toll drop; positivity

theorem divisor_real (n : ℕ) {x : ℝ} (hx : x ≠ 0) : divisor n x ≠ 0 := by
  match n with
  | 0 =>
    simp only [divisor]
    exact_mod_cast (show (1:ℝ)+4*x^2 ≠ 0 by positivity)
  | 1 => simp [divisor,hx]
  | _+2 => simp [divisor]

variable (h : Canonical A) (hd : 0 < d) (hu : d ≤ 9/20) (hD : 0 < D)
include h hd hu hD

theorem Canonical.bottom_rule (n : ℕ) (ht : Test d g (fun _ => 1) M) :
    Rule D (fun x => denominator A n x*g x) (toll d D*(mass n*M)) := by
  obtain ⟨f,hf,hg,he,hb⟩ := ht
  have hw := (h.total n).mul M
  rw [← hw.eq]
  exact close_rule hd hu hD hf hg (fun x hx => by
    simpa [kernel_val,h.rows,Complex.ofReal_mul] using
      congrArg (fun z => (density n x:ℂ)*z) (he x hx)) hw.integrable hb

theorem Canonical.top_rule (ht : Test d g (divisor n) M) :
    Rule D (fun x => numerator A n x*g x) (toll d D*(outer n*M)) := by
  obtain ⟨f,hf,hg,he,hb⟩ := ht
  have hw := (h.total (mode n)).mul (scale n*M)
  rw [outer,mul_comm (scale n),mul_assoc (mass _),← hw.eq]
  refine close_rule hd hu hD (hf.const_mul (scale n:ℂ)) (hg.scale _) ?_
    hw.integrable (fun u he x => ?_)
  · intro x hx
    rw [kernel_val,Complex.ofReal_mul,← he x hx]
    linear_combination -f x * h.top n hx
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]
    exact mul_le_mul_of_nonneg_left (hb _ he _) (scale_pos _).le

theorem Canonical.unit_rule (n : ℕ) : Rule D (density n) (toll d D*mass n) := by
  have ht : Test d (fun _ => 1) (fun _ => 1) 1 :=
    ⟨fun _ => 1,differentiableOn_const _,Growth.bound (M:=1) (by simp),by simp,by simp⟩
  simpa only [h.rows,mul_one] using h.bottom_rule hd hu hD n ht

end ThreeSat.Mesh
