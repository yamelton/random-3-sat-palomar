module
public import ThreeSat.Spectrum.Density
import all ThreeSat.Spectrum.Density
@[expose] public section


/-! Mode zero is the double primitive, with zero boundary conditions,
of the Cauchy kernel on the positive quadrant. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


def Λ (x : ℝ) : ℝ := x*log x
def cut (a : ℝ) := volume.restrict (Ioc 0 a)
def rect (a b : ℝ) := (cut a).prod (cut b)

instance cut_finite (a : ℝ) : IsFiniteMeasure (cut a) := by
  unfold cut
  infer_instance
instance rect_finite (a b : ℝ) : IsFiniteMeasure (rect a b) := by
  unfold rect
  infer_instance

theorem cut_mem (a : ℝ) : ∀ᵐ x ∂cut a, x ∈ Ioc 0 a :=
  ae_restrict_mem measurableSet_Ioc

theorem rect_pos (a b : ℝ) : ∀ᵐ z ∂rect a b, 0 < z.1 ∧ 0 < z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (cut_mem a)).and
    (Measure.quasiMeasurePreserving_snd.ae (cut_mem b)) |>.mono fun _ h => ⟨h.1.1,h.2.1⟩

theorem inv_inner {b u : ℝ} (hb : 0 ≤ b) (hu : 0 < u) :
    (∫ v, (u+v)⁻¹ ∂cut b) = log (b+u) - log u := by
  unfold cut
  rw [← intervalIntegral.integral_of_le hb,intervalIntegral.integral_comp_add_left
    (fun x : ℝ => x⁻¹) u,add_zero,add_comm u b,integral_inv,
    log_div (add_pos_of_nonneg_of_pos hb hu).ne' hu.ne']
  rw [uIcc_of_le (le_add_of_nonneg_left hb)]
  exact fun h => hu.not_ge h.1

theorem rect_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : Integrable (fun z => (z.1+z.2)⁻¹) (rect a b)) :
    (∫ z, (z.1+z.2)⁻¹ ∂rect a b) = Λ (a+b)-Λ a-Λ b := by
  rw [rect,integral_prod _ hi]
  have he : (∫ u, ∫ v, (u+v)⁻¹ ∂cut b ∂cut a) = ∫ u, log (b+u) - log u ∂cut a :=
    integral_congr_ae ((cut_mem a).mono fun _ h => inv_inner hb.le h.1)
  have hl : IntervalIntegrable (fun x => log (b+x)) volume 0 a := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a:=b+0) (b:=b+a)).comp_add_left b
  rw [he,cut,← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_sub hl intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_comp_add_left log b,integral_log,integral_log,add_zero,add_comm b a]
  unfold Λ
  ring

end ThreeSat.Spectrum
