module
public import ThreeSat.Spectrum.Modes
import all ThreeSat.Spectrum.Modes
@[expose] public section


/-! Assemble a countable family of weighted frequency lines. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


structure Band (S : Type) [MeasurableSpace S] where
  loc : ℕ → ℝ → S
  weight : ℕ → ℝ → ℝ
  loc_m : ∀ n, Measurable (loc n)
  weight_m : ∀ n, Measurable (weight n)
  pos : ∀ n t, 0 ≤ weight n t
  even : ∀ n t, weight n (-t) = weight n t

variable {S : Type} [MeasurableSpace S]

theorem integrable_nonneg_sum {μ : ℕ → Measure S} {f : S → ℝ} (hm : Measurable f)
    (hp : ∀ u, 0 ≤ f u) (hi : ∀ n, Integrable f (μ n)) {x : ℝ}
    (hs : HasSum (fun n => ∫ u, f u ∂μ n) x) :
    Integrable f (Measure.sum μ) := by
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr ?_⟩
  rw [lintegral_sum_measure]
  have he (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ hp)
  simp_rw [← he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg hp) hs.summable]
  exact ENNReal.ofReal_lt_top

namespace Band
variable (B : Band S)

def w (n : ℕ) (t : ℝ) : ℝ≥0 := ⟨B.weight n t,B.pos n t⟩
theorem w_m (n : ℕ) : Measurable (B.w n) := (B.weight_m n).subtype_mk

def row (n : ℕ) := Measure.map (B.loc n) (volume.withDensity (fun t => ↑(B.w n t)))
def law := Measure.sum B.row

instance row_sf (n : ℕ) : SFinite (B.row n) := by
  unfold row
  infer_instance

instance law_sf : SFinite B.law := by
  unfold law
  infer_instance

theorem row_int (n : ℕ) {f : S → ℝ} (hm : Measurable f)
    (hi : Integrable (fun t => B.weight n t * f (B.loc n t))) :
    Integrable f (B.row n) := by
  unfold row
  rw [integrable_map_measure hm.aestronglyMeasurable (B.loc_m n).aemeasurable,
    integrable_withDensity_iff_integrable_smul (B.w_m n)]
  exact hi

theorem row_eval (n : ℕ) {f : S → ℝ} (hm : Measurable f) :
    (∫ u, f u ∂B.row n) = ∫ t, B.weight n t * f (B.loc n t) := by
  rw [row,integral_map (B.loc_m n).aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (B.w_m n)]
  rfl

theorem lift_sum {f : S → ℝ} (hm : Measurable f) {x : ℝ}
    (hs : Modes (fun n t => B.weight n t * f (B.loc n t)) x) :
    HasSum (fun n => ∫ u, f u ∂B.row n) x :=
  hs.sum.congr_fun (fun n => B.row_eval n hm)

theorem nonneg {f : S → ℝ} (hm : Measurable f) (hp : ∀ u, 0 ≤ f u) {x : ℝ}
    (hs : Modes (fun n t => B.weight n t * f (B.loc n t)) x) :
    Integrable f B.law :=
  integrable_nonneg_sum hm hp (fun n => B.row_int n hm (hs.integ n)) (B.lift_sum hm hs)

theorem symm {f : S → ℂ} (hm : Measurable f) (hi : Integrable f B.law)
    (hf : ∀ n t, f (B.loc n (-t)) = conj (f (B.loc n t))) :
    conj (∫ u, f u ∂B.law) = ∫ u, f u ∂B.law := by
  have he (n : ℕ) : conj (∫ u, f u ∂B.row n) = ∫ u, f u ∂B.row n := by
    rw [row,integral_map (B.loc_m n).aemeasurable hm.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul (B.w_m n),← integral_conj]
    have hx : (fun t => conj (B.w n t • f (B.loc n t))) =
        (fun t => B.w n (-t) • f (B.loc n (-t))) := by
      funext t
      rw [hf]
      have hw : B.w n (-t) = B.w n t := Subtype.ext (B.even n t)
      rw [hw]
      change conj (B.weight n t • f (B.loc n t)) = B.weight n t • conj (f (B.loc n t))
      simp [Complex.real_smul]
    rw [hx]
    exact integral_neg_eq_self (fun t => B.w n t • f (B.loc n t)) volume
  have hs := hasSum_integral_measure (μ:=B.row) hi
  exact (hs.map (starRingEnd ℂ) Complex.continuous_conj).unique (hs.congr_fun he)

theorem eval {f : S → ℂ} (hm : Measurable f) (hi : Integrable f B.law)
    (hf : ∀ n t, f (B.loc n (-t)) = conj (f (B.loc n t))) {x : ℝ}
    (hs : Modes (fun n t => B.weight n t * (f (B.loc n t)).re) x) :
    (∫ u, f u ∂B.law) = (x:ℂ) := by
  apply Complex.ext
  · have hh := B.lift_sum (Complex.measurable_re.comp hm) hs
    exact (integral_re hi).symm.trans ((hasSum_integral_measure hi.re).unique hh)
  · exact Complex.conj_eq_iff_im.mp (B.symm hm hi hf)

end Band

end ThreeSat.Spectrum
