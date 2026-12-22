module
public import ThreeSat.Spectrum.Regular
import all ThreeSat.Spectrum.Regular
public import ThreeSat.Spectrum.Rectangle
import all ThreeSat.Spectrum.Rectangle
@[expose] public section


open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


def low (t : ℝ) (x : ℝ) := wave (node (-1/2) t) x
def tensor (t : ℝ) (z : ℝ × ℝ) := low t z.1 * conj (low t z.2)

theorem low_int {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : Integrable (low t) (cut a) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    (intervalIntegral.intervalIntegrable_cpow' (r:=node (-1/2) t) (by dsimp [node]; norm_num))

theorem low_eval {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (∫ x, low t x ∂cut a) = wave (node (1/2) t) a / (node (1/2) t) := by
  have hn : node (1/2) t ≠ 0 := by
    intro e
    norm_num [node] at e
    have := congrArg Complex.re e
    norm_num at this
  unfold cut low wave
  rw [← intervalIntegral.integral_of_le ha, integral_cpow (Or.inl (by dsimp [node]; norm_num)),
    show node (-1/2) t + 1 = node (1/2) t by apply Complex.ext <;> simp [node]; ring,
    Complex.ofReal_zero,Complex.zero_cpow hn,sub_zero]

theorem tensor_eval {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    (∫ z, mode (-1/2) z.1 z.2 t ∂rect a b) = mode (1/2) a b t/(1/4+t^2) := by
  have hc : Integrable (fun x => conj (low t x)) (cut b) :=
    (low_int hb t).norm.mono' (Measurable.aestronglyMeasurable (by unfold low wave; fun_prop))
      (ae_of_all _ fun _ => (Complex.norm_conj _).le)
  have hi : Integrable (tensor t) (rect a b) := (low_int ha t).mul_prod hc
  have he : (∫ z, mode (-1/2) z.1 z.2 t ∂rect a b) = (∫ z, tensor t z ∂rect a b).re :=
    integral_re hi
  rw [he]
  unfold tensor rect
  rw [integral_prod_mul (low t) (fun x => conj (low t x)),
    integral_conj,low_eval ha,low_eval hb,map_div₀,div_mul_div_comm,Complex.mul_conj,
    Complex.div_ofReal_re]
  congr 1
  simp [Complex.normSq_apply,node]; ring

theorem low_norm {x : ℝ} (hx : 0 < x) (t : ℝ) : ‖low t x‖ = ‖low 0 x‖ := by
  simp [low,wave,Complex.norm_cpow_eq_rpow_re_of_pos hx,node]

end ThreeSat.Spectrum
