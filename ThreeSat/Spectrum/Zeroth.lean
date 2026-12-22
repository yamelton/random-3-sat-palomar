module
public import ThreeSat.Spectrum.Primitive
import all ThreeSat.Spectrum.Primitive
@[expose] public section


open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


def sheet (D : Densities) (t : ℝ) (z : ℝ × ℝ) :=
  D.ρ 1 t/4 * mode (-1/2) z.1 z.2 t

variable (D : Densities)
theorem sheet_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (Function.uncurry (sheet D)) (volume.prod (rect a b)) := by
  have hi : Integrable (fun z => ‖low 0 z.1‖*‖low 0 z.2‖) (rect a b) :=
    (low_int ha.le 0).norm.mul_prod (low_int hb.le 0).norm
  have hg := ((D.integ 0).div_const 4).mul_prod hi
  refine hg.mono' ?_ ?_
  · have hm := D.meas 1
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry sheet mode wave
    fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (rect_pos a b)] with u h
  change ‖D.ρ 1 u.1/4 * mode (-1/2) u.2.1 u.2.2 u.1‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (D.pos 1 u.1) (by norm_num))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (D.pos _ _) (by norm_num))
  change |(low u.1 u.2.1 * conj (low u.1 u.2.2)).re| ≤ _
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,low_norm h.1,low_norm h.2]

theorem sheet_inner {z : ℝ × ℝ} (h : 0 < z.1 ∧ 0 < z.2) :
    (∫ t, sheet D t z) = (z.1+z.2)⁻¹ := by
  simpa [sheet,denominator,side] using (side_mean D h.1 h.2 0).eq

theorem sheet_outer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (∫ z, sheet D t z ∂rect a b) = numerator D 0 t * mode (1/2) a b t := by
  unfold sheet
  rw [integral_const_mul,tensor_eval ha.le hb.le,numerator]
  field_simp

theorem zeroth_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Mean volume (fun t => numerator D 0 t * mode (1/2) a b t) (Λ (a+b)-Λ a-Λ b) := by
  have hi := sheet_int D ha hb
  have he : (fun z => ∫ t, sheet D t z) =ᵐ[rect a b] (fun z => (z.1+z.2)⁻¹) :=
    (rect_pos a b).mono fun _ h => sheet_inner D h
  simp_rw [← sheet_outer D ha hb]
  exact ⟨hi.integral_prod_left,(integral_integral_swap hi).trans <|
    (integral_congr_ae he).trans (rect_eval ha hb (hi.integral_prod_right.congr he))⟩

end ThreeSat.Spectrum
