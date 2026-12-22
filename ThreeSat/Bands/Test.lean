module
public import ThreeSat.Bands.Costs
import all ThreeSat.Bands.Costs
@[expose] public section


/-! The three sampling inequalities needed for the finite form.
Only lower sums for nonnegative integrands occur. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

variable {A : Densities} {N : ℝ} (ha : Canonical A) (hn : 0 < N)
    {T : Design} (ht : T.τ ≤ 1/2) {E D : Experiment} {r : ℝ≥0}
    (h : Match E D r) (hc : E.Calibrated) (hd : D.Calibrated) (y : Vector)

include ha hn ht h hc hd

theorem col_rule (t : Rear) (S : Finset Pick) :
    ∑ i ∈ S, Mesh.s A N i * part T E D r y (rowS N i,t) ≤
      (∫ s, part T E D r y (s,t) ∂(topBand A).law) + toll width N * bL T y t := by
  have he : ∀ j, ∃ v : ℂ → ℂ, Controlled v ∧
      (∀ x : ℝ, x ≠ 0 → v x * divisor j x = part T E D r y (Spectrum.root j x,t)) ∧
      ∀ u : ℝ, |u| = width → ∀ x : ℝ,
      ‖v (Mesh.line u x)‖ * ‖divisor j x‖ ≤ leftEnv T y t (Spectrum.root j x) := by
    intro j
    have hz (hj : j=1) :
        lift T (east j t) E D r y 0 = 0 ∧ deriv (lift T (east j t) E D r y) 0 = 0 :=
      hj.symm ▸ lift_zero T t E D r y
    refine ⟨_,(lift_control ht (east j t) h y).quot j hz,fun x hx => ?_,
      fun _ hu => left_bound ht h y j t hu⟩
    rw [quotient_identity hz (by simpa [strip] using width_pos.le) (Complex.ofReal_ne_zero.mpr hx),
      lift_east]
  have hw := left_rule ha hn (g:=fun s => part T E D r y (s,t))
    ((part_meas T _ _ _ _).comp (measurable_id.prodMk measurable_const))
    (col_int T y (frame A) hc hd r t) (leftEnv_meas T y t) (left_mean T y (frame A) t) he
  have hh := hw.lower (fun i => div_nonneg
    (mul_nonneg ((topBand A).pos _ _) (part_between T hc hd r y _).1) hn.le) S
  rw [Mesh.weighted] at hh
  exact hh

theorem row_rule {s : Front} (hs : Integrable (fun t => part T E D r y (s,t)) (bottomBand A).law)
    (U : Finset Pick) :
    ∑ i ∈ U, Mesh.t A N i * part T E D r y (s,rowT N i) ≤
      (∫ t, part T E D r y (s,t) ∂(bottomBand A).law) + toll width N * bR T y s := by
  have hw := right_rule ha hn (g:=fun t => part T E D r y (s,t))
    ((part_meas T _ _ _ _).comp (measurable_const.prodMk measurable_id)) hs
    (rightEnv_meas T y s) (right_mean T y (frame A) s)
    (fun k => ⟨_,lift_control ht (north s k) h y,lift_north T s k E D r y,
      fun _ hu => right_bound ht h y s k hu⟩)
  have hh := hw.lower (fun i => div_nonneg
    (mul_nonneg ((bottomBand A).pos _ _) (part_between T hc hd r y _).1) hn.le) U
  rw [Mesh.weighted] at hh
  exact hh

omit ht h hc hd in
theorem rear_samples (m : ℕ) (U : Finset Pick) :
    ∑ i ∈ U, Mesh.t A N i * ‖rear m (rowT N i)‖^2 ≤
      1 + toll width N * ((m:ℝ)+1)^2 := by
  have he (k : ℕ) : ∃ v : ℂ → ℂ, Controlled v ∧
      (∀ x : ℝ, v x = ((‖rear m (Spectrum.tail k x)‖^2:ℝ):ℂ)) ∧
      ∀ u : ℝ, |u| = width → ∀ x : ℝ,
      ‖v (Mesh.line u x)‖ ≤ rearBuffer m (Spectrum.tail k x) := by
    let a (z : ℂ) := ((Spectrum.tail k 0).val+z*I)
    have ha : Controlled a :=
      (Controlled.const _).add (Controlled.id.mul (Controlled.const I))
    have hb : Controlled (fun z => a (-z)) := by
      simpa only [neg_one_mul] using (Controlled.const (Spectrum.tail k 0).val).add
        (((Controlled.const (-1)).mul Controlled.id).mul (Controlled.const I))
    have hz (x u : ℝ) : a (Mesh.line u x) = (Spectrum.tail k x).val+ -(u:ℂ) := by
      apply Complex.ext <;> simp [a,Spectrum.tail,Spectrum.node,line_re,line_im]
    have hn (x u : ℝ) : a (-Mesh.line u x) = conj ((Spectrum.tail k x).val+(u:ℂ)) := by
      apply Complex.ext <;> simp [a,Spectrum.tail,Spectrum.node,line_re,line_im]
    refine ⟨_,(ha.polynomial m).mul (hb.polynomial m),fun x => ?_,fun u hu x => ?_⟩
    · have h0 := hz x 0
      have h1 := hn x 0
      simp only [line_zero,Complex.ofReal_zero,neg_zero,add_zero] at h0 h1
      rw [h0,h1,coeff_sym,Complex.mul_conj,Complex.normSq_eq_norm_sq]; rfl
    rw [norm_mul,hz,hn,coeff_sym,Complex.norm_conj]
    have hu' : ‖(u:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,hu]; norm_num [width]
    have hu'' : ‖-(u:ℂ)‖ ≤ 1 := by rwa [norm_neg]
    nlinarith only [back_shift (Spectrum.tail k x) hu' m,back_shift (Spectrum.tail k x) hu'' m,
      sq_nonneg (‖coeff ((Spectrum.tail k x).val+ -(u:ℂ)) m‖-
        ‖coeff ((Spectrum.tail k x).val+(u:ℂ)) m‖)]
  have hw := right_rule ha hn (g:=fun t => ‖rear m t‖^2) ((rear_meas _).norm.pow_const _)
    (rear_mean (frame A) m).integrable (rearBuffer_meas _) (rearBuffer_mean (frame A) m) he
  have hh := hw.lower (fun i => div_nonneg
    (mul_nonneg ((bottomBand A).pos _ _) (sq_nonneg _)) hn.le) U
  erw [Mesh.weighted,(rear_mean (frame A) m).eq] at hh
  exact hh

end ThreeSat.Bands
