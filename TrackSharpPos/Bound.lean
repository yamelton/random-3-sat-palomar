module
public import ThreeSat.Curvature.Wave
import all ThreeSat.Curvature.Wave
@[expose] public section


/-! Two-sided curvature control of the real transform. A positive
front mode admits the height exponent 2/3 directly. -/
open MeasureTheory Set Real Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace TrackSharpPos
open ThreeSat ThreeSat.Mellin
open ThreeSat.Coordinate ThreeSat.Analytic ThreeSat.Blind
open ThreeSat.Curvature

theorem upper_wave (s : Front) (b : ℂ) {q p v : ℝ} (hq : 0 < q) (hu : q < 1)
    (ha : q ≤ s.val.re) (hp : p ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    Curvature.value s b v - Curvature.value s b p - slopeV s b p*(v-p) ≤
      coeff s / (q*(1-q)) * ‖b‖ * loss q v p := by
  refine Curvature.below (h:=curve s b) ?_ ?_ ?_ hq ?_ hp hv
  · intro y hy
    have hc := (Complex.continuousAt_cpow_const_of_re_pos
      (z:=(y:ℂ)) (Or.inl hy.1) (front_pos s)).comp
      (Complex.continuous_ofReal.continuousAt (x:=y))
    exact (Complex.continuous_re.continuousAt.comp (hc.mul continuousAt_const)).continuousWithinAt
  · intro y hy
    have hh := ((((hasDerivAt_id' (y:ℂ)).cpow_const
      (c:=s.val) (Complex.ofReal_mem_slitPlane.mpr hy.1))).mul_const b).real_of_complex
    simpa only [mul_one] using! hh
  · intro y hy
    have hh := ((((hasDerivAt_id' (y:ℂ)).cpow_const
      (c:=s.val-1) (Complex.ofReal_mem_slitPlane.mpr hy.1)).const_mul s.val).mul_const b).real_of_complex
    unfold slopeV
    simpa only [mul_one,show s.val-1-1=s.val-2 by ring,mul_assoc,curve,wave] using hh
  intro y hy
  rw [curve]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,wave,Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
  have hw := Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le
    (show q-2 ≤ (s.val-2).re by simpa using ha)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (norm_nonneg (s.val*(s.val-1)))) (norm_nonneg b)).trans_eq
  have hc : 0 < 1-q := sub_pos.mpr hu
  unfold coeff
  field_simp

theorem abs_wave (s : Front) (b : ℂ) {q p v : ℝ} (hq : 0 < q) (hu : q < 1)
    (ha : q ≤ s.val.re) (hp : p ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    |Curvature.value s b v - Curvature.value s b p - slopeV s b p*(v-p)| ≤
      coeff s / (q*(1-q)) * ‖b‖ * loss q v p := by
  refine abs_le.mpr ⟨?_,upper_wave s b hq hu ha hp hv⟩
  have he := upper_wave s (-b) hq hu ha hp hv
  simp only [Curvature.value,slopeV,mul_neg,Complex.neg_re,norm_neg] at he ⊢
  linarith only [he]

open ThreeSat.Thin

/-- The diagonal value and the first-order term have exact means.
    The same nonnegative remainder controls either sign. -/
theorem abs_out {E : Experiment} (h : E.Calibrated) {q c : ℝ} (hq : 0 < q)
    (hu : q < 1) (hc : Mean E.law (Curvature.charge q) c)
    {s : Front} (ha : q ≤ s.val.re) (t : Rear) :
    |(out E s t).re - (out (diag E) s t).re| ≤ coeff s / (q*(1-q)) * c := by
  let k := coeff s / (q*(1-q))
  have hk : 0 ≤ k := div_nonneg (norm_nonneg _) (mul_pos hq (sub_pos.mpr hu)).le
  have he (p : Point) :
      |Curvature.value s (wave t.val (pre p)) (post p) -
        Curvature.value s (wave t.val (pre p)) (pre p) +
        (X p-x p)*slopeV s (wave t.val (pre p)) (pre p)| ≤
        k * Curvature.charge q p := by
    have hh := abs_wave s (wave t.val (pre p)) hq hu ha (pre_ok p) (post_ok p)
    rw [show post p - pre p = -(X p-x p) by unfold post pre; ring,
      mul_neg,sub_neg_eq_add,mul_comm (slopeV _ _ _)] at hh
    apply hh.trans
    have hz := loss_nonneg hq hu.le (pre_ok p) (post_ok p)
    rw [Curvature.charge,mul_comm (loss _ _ _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (second_test t p) hk) hz
  have hw := ((value_mean E s t).sub (reset_mean (E:=E)
    (by unfold Curvature.value wave; fun_prop) (value_mean (diag E) s t))).add (slope_mean h s t)
  rw [← add_zero ((out E s t).re - _)]
  refine abs_le.mpr ⟨neg_le.mp ?_,hw.mono (hc.scale k)
    (fun p => (le_abs_self _).trans (he p))⟩
  simpa only [neg_one_mul] using (hw.scale (-1)).mono (hc.scale k)
    (fun p => by rw [neg_one_mul]; exact (neg_le_abs _).trans (he p))

theorem level_charge {E : Experiment} {r : ℝ≥0} (h : E.Calibrated) {q c : ℝ}
    (hq : 0 < q) (hu : q < 1) (hc : Mean E.law (Curvature.charge q) c)
    {s : Front} (ha : q ≤ s.val.re) (t : Rear) :
    |level E r s t - level (diag E) r s t| ≤ 2*(r:ℝ)*(coeff s / (q*(1-q)) * c) := by
  rw [level,level,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_out h hq hu hc ha t) (by positivity)

theorem level_bound {E : Experiment} {r : ℝ≥0} {δ : ℝ} (h : E.Calibrated)
    (hr : 2*(r:ℝ) ≤ 13) (hs : shortfall E ≤ δ) {s : Front} (ha : ζ ≤ s.val.re)
    (t : Rear) :
    |level E r s t - level (diag E) r s t| ≤ (39*δ/2)*coeff s := by
  apply (level_charge (r:=r) h (by norm_num [ζ] : 0 < ζ)
    (by norm_num [ζ]) (Curvature.short_mean h) ha t).trans
  calc
    _ = (2*(r:ℝ)*shortfall E) * (3/2*coeff s) := by unfold ζ; ring
    _ ≤ (13*δ) * (3/2*coeff s) := mul_le_mul_of_nonneg_right
      (mul_le_mul hr hs (short_nn h) (by norm_num)) (by unfold coeff; positivity)
    _ = _ := by ring

/-- All positive modes have real part at least one, so the charge at
    the height exponent applies without a prior-tail correction. -/
theorem positive {E : Experiment} {r : ℝ≥0} {δ : ℝ} (h : E.Calibrated)
    (hr : 2*(r:ℝ) ≤ 13) (hs : shortfall E.warning ≤ δ) {a : ℕ} (ha : 0 < a)
    (x : ℝ) (t : Rear) :
    |level E.warning r (Spectrum.root a x) t -
      level (diag E).warning r (Spectrum.root a x) t| ≤
      (39*δ/2)*coeff (Spectrum.root a x) := by
  rw [diag_warning]
  apply level_bound (h.power 1) hr hs _ t
  change (2:ℝ)/3 ≤ ((a:ℝ)+1)/2
  have hn : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  linarith only [hn]

theorem positive_of_height {E : Experiment} {r : ℝ≥0} {h₀ : ℝ} (h : E.Calibrated)
    (hr : 2*(r:ℝ) ≤ 13) (hd : H (diag E.warning) ≤ 19908512/10^8)
    (he : h₀/10^8 ≤ H E.warning) {a : ℕ} (ha : 0 < a) (x : ℝ) (t : Rear) :
    |level E.warning r (Spectrum.root a x) t -
      level (diag E).warning r (Spectrum.root a x) t| ≤
      (39*((19908512-h₀)/10^8)/2)*coeff (Spectrum.root a x) := by
  refine positive h hr ?_ ha x t
  unfold shortfall
  linarith only [hd,he]

#print axioms TrackSharpPos.positive_of_height
end TrackSharpPos
