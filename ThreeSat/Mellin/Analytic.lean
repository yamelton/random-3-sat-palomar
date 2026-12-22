module
public import ThreeSat.Mellin.Transform
import all ThreeSat.Mellin.Transform
public import ThreeSat.Mellin.Remainder
import all ThreeSat.Mellin.Remainder
@[expose] public section


/-! Any product with at least two centered numerator factors has
zero integral in the first variable. Multiplicativity reduces the
higher powers to the two-factor identity. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


namespace Frame
variable (F : Frame)

theorem multiple (E D : Experiment) (t : Rear) (n : ℕ) :
    Integrable (fun s => osc E s t ^ (n+1)*osc D s t) F.σ ∧
    (∫ s, osc E s t ^ (n+1)*osc D s t ∂F.σ) = 0 := by
  induction n generalizing D with
  | zero => simpa only [zero_add,pow_one] using F.prod_cancel E D t
  | succ n ih =>
    have h₀ := ih (merge E D)
    have h₁ := ih E
    have h₂ := ih D
    have he (s : Front) :
        osc E s t ^ (n+1+1)*osc D s t =
        osc E s t ^ (n+1)*osc (merge E D) s t -
          osc E s t ^ (n+1)*osc E s t * out D unit t -
          osc E s t ^ (n+1)*osc D s t * out E unit t := by
      rw [pow_succ _ (n+1),mul_assoc,osc_merge]
      ring
    simp_rw [he]
    have ha := h₁.1.mul_const (out D unit t)
    have hb := h₂.1.mul_const (out E unit t)
    refine ⟨(h₀.1.sub ha).sub hb,?_⟩
    rw [integral_sub (h₀.1.sub' ha) hb,integral_sub h₀.1 ha,
      integral_mul_const,integral_mul_const,h₀.2,h₁.2,h₂.2]
    ring

theorem powers_zero (E : Experiment) (t : Rear) (c : ℂ) (n : ℕ) :
    (∫ s, (c*osc E s t)^(n+2) ∂F.σ) = 0 := by
  simp_rw [mul_pow,pow_succ (osc E _ _) (n+1)]
  rw [integral_const_mul,(F.multiple E E t n).2,mul_zero]

end Frame

theorem abs_square_mul {S : Type} [MeasurableSpace S] {μ : Measure S} {f : S → ℂ}
    (hi : Integrable (fun z => f z * f z) μ) (c : ℂ) :
    Integrable (fun z => ‖c*f z‖^2) μ := by
  simp only [norm_mul,mul_pow]
  apply Integrable.const_mul
  simpa only [norm_mul,sq] using hi.norm

theorem rest_osc (F : Frame) (E : Experiment) (t : Rear) (c : ℂ) :
    Integrable (fun s => rest (c*osc E s t)) F.σ ∧
    (∫ s, rest (c*osc E s t) ∂F.σ) = 0 := by
  have hm : Measurable (fun s => c*osc E s t) :=
    by
      apply Measurable.const_mul
      simp_rw [osc_eq]
      have hw : Measurable (fun z : Front × Point => signal z.1 t z.2) := by
        unfold signal atom wave; fun_prop
      exact (hw.stronglyMeasurable.integral_prod_right' (ν := E.law)).measurable
  have hi := abs_square_mul (f := fun s => osc E s t) (F.prod_cancel E E t).1 c
  have hb (s : Front) : ‖c*osc E s t‖ ≤ ‖c‖*(2*(∫ p, xGap p ∂E.law)) :=
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (osc_bound E s t) (norm_nonneg _))
  exact ⟨rest_int hm hi hb,rest_zero hm hi hb (F.powers_zero _ _ _)⟩

end ThreeSat.Mellin
