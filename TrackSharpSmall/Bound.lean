module
public import ThreeSat.Analytic.Central
import all ThreeSat.Analytic.Central
public import ThreeSat.Tint.Anchor
import all ThreeSat.Tint.Anchor
@[expose] public section


/-! Height bounds for the difference from the hard anchor.
    The oscillation separates into a radial loss and a phase loss.
    At positive modes both are paid by the information coordinate. -/
open MeasureTheory Set Real Filter
open scoped NNReal Classical Topology
noncomputable section

namespace TrackSharpSmall
open ThreeSat ThreeSat.Info ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open ThreeSat.Polarized
open Complex (I)

theorem power_tangent {v : ℝ} (hv : 0 < v) (a : ℝ) :
    v*(Real.log v*(a-1)+1) ≤ v^a := by
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log v*(a-1))) hv.le).trans_eq
  rw [Real.rpow_def_of_pos hv,mul_sub,mul_one,Real.exp_sub,Real.exp_log hv]
  field_simp

theorem log_bound {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    v * |Real.log v| ≤ benefit v := by
  rcases hv.1.eq_or_lt with hz|hp
  · simp only [← hz,zero_mul]
    exact (benefit_mem ⟨le_rfl,zero_le_one⟩).1
  rw [abs_of_nonpos (Real.log_nonpos hv.1 hv.2),benefit,ζ]
  linarith only [power_tangent hp ((2:ℝ)/3)]

/-- Use a complex unit vector for the phase of the wave. The radial
    contribution then has coefficient one, and the phase is multiplied by v. -/
theorem atom_split (s : Front) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ‖atom s v‖ ≤ |v^s.val.re-v| + |s.val.im| *benefit v := by
  rcases hv.1.eq_or_lt with hz|hp
  · rw [← hz,atom,wave_zero,Complex.ofReal_zero,sub_zero,norm_zero]
    exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (benefit_mem ⟨le_rfl,zero_le_one⟩).1)
  let u := Complex.exp ((Real.log v * s.val.im : ℝ) * I)
  have he : wave s.val v = (v^s.val.re:ℝ) * u := by
    rw [wave_exp hp,Real.rpow_def_of_pos hp,Complex.ofReal_exp]
    unfold u
    rw [← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_mul]
    congr 1
    rw [mul_assoc,← mul_add,Complex.re_add_im]
  have hw : atom s v = (((v^s.val.re-v:ℝ):ℂ)*u) + v*(u-1) := by
    rw [atom,he,Complex.ofReal_sub]
    ring
  rw [hw]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_of_nonneg hp.le,
    show ‖u‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left (Analytic.phase _) hp.le).trans
  rw [abs_mul,← mul_assoc,mul_comm _ |s.val.im|]
  exact mul_le_mul_of_nonneg_left (log_bound hv) (abs_nonneg _)

theorem atom_one {s : Front} (hs : 1 ≤ s.val.re) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ‖atom s v‖ ≤ (s.val.re-1+|s.val.im|)*benefit v := by
  rcases hv.1.eq_or_lt with hz|hp
  · rw [← hz,atom,wave_zero,Complex.ofReal_zero,sub_zero,norm_zero]
    exact mul_nonneg (add_nonneg (sub_nonneg.mpr hs) (abs_nonneg _))
      (benefit_mem ⟨le_rfl,zero_le_one⟩).1
  apply (atom_split s hv).trans
  rw [add_mul]
  apply add_le_add_right
  have hw := Real.rpow_le_rpow_of_exponent_ge hp hv.2 hs
  rw [Real.rpow_one] at hw
  rw [abs_of_nonpos (sub_nonpos.mpr hw)]
  have he := mul_le_mul_of_nonneg_left (log_bound hv) (sub_nonneg.mpr hs)
  rw [abs_of_nonpos (Real.log_nonpos hv.1 hv.2)] at he
  linarith only [he,power_tangent hp s.val.re]

theorem osc_half (E : Experiment) {s : Front} (hs : s.val.re = 1/2) (t : Rear) :
    ‖osc E s t‖ ≤ height E + |s.val.im| * H E := by
  rw [osc_eq]
  have hm := (soft_mean E).add ((meanH E).scale |s.val.im|)
  refine (norm_integral_le_integral_norm _).trans
    ((Mean.of_int (signal_int E s t).norm).mono hm fun p => ?_)
  have ha := atom_split s (post_ok p)
  rw [hs,← Real.sqrt_eq_rpow,abs_of_nonneg (soft_pos p)] at ha
  change ‖Mellin.signal s t p‖ ≤ soft p + |s.val.im| * pointH p
  rw [Mellin.signal,norm_mul]
  apply (mul_le_mul ha (rear_sqrt p t) (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq
  rw [add_mul,mul_assoc]
  rfl

theorem osc_one (E : Experiment) {s : Front} (hs : 1 ≤ s.val.re) (t : Rear) :
    ‖osc E s t‖ ≤ (s.val.re-1+|s.val.im|) * H E := by
  rw [osc_eq]
  have hm := (meanH E).scale (s.val.re-1+|s.val.im|)
  refine (norm_integral_le_integral_norm _).trans
    ((Mean.of_int (signal_int E s t).norm).mono hm fun p => ?_)
  have ha := atom_one hs (post_ok p)
  change ‖Mellin.signal s t p‖ ≤ (s.val.re-1+|s.val.im|)*pointH p
  rw [Mellin.signal,norm_mul]
  apply (mul_le_mul ha (rear_sqrt p t) (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq
  rw [mul_assoc]
  rfl

theorem hard_level {E : Experiment} {r : ℝ≥0} (hc : E.Calibrated)
    (hr : 2*(r:ℝ) ≤ 13) (s : Front) (t : Rear) :
    |level E.warning r s t - level (Tint.anchor E true).warning r s t| ≤
      13 * ‖osc E.warning s t‖ := by
  have he : level E.warning r s t - level (Tint.anchor E true).warning r s t =
      2*(r:ℝ)*(osc E.warning s t).re := by
    simp only [level,osc,Tint.anchor,if_true,Tint.hard_out hc,Complex.sub_re]
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(r:ℝ))]
  exact mul_le_mul hr (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)

/-- A bound for the hard-anchor comparison in the low bands.
    The mass correction occurs only on the mode with real part 1/2. -/
theorem small {E : Experiment} {r : ℝ≥0} {h : ℝ} (hc : E.Calibrated)
    (hr : 2*(r:ℝ) ≤ 13) (hm : Coordinate.mass E.warning ≤ 2547/10^4)
    (hh : Coordinate.H E.warning ≤ h) (a : ℕ) (x : ℝ) (t : Rear) :
    |level E.warning r (Spectrum.root a x) t -
      level (Tint.anchor E true).warning r (Spectrum.root a x) t| ≤
      13 * (if a=0 then h*(1+|x|)+12735/10^7 else h*(((a:ℝ)-1)/2+|x|)) := by
  apply (hard_level hc hr _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 13)
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl]
    apply (osc_half E.warning (s:=Spectrum.root 0 x) ?_ t).trans
    · change height E.warning + |x| * H E.warning ≤ _
      have ht := Coordinate.bound (show E.warning.Calibrated from hc.power 1)
      linarith only [ht,hm,hh,mul_le_mul_of_nonneg_left hh (abs_nonneg x)]
    · change ((0:ℕ)+1:ℝ)/2 = (1:ℝ)/2
      norm_num
  rw [if_neg ha]
  have hn : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from Nat.pos_of_ne_zero ha)
  have he : 1 ≤ (Spectrum.root a x).val.re := by
    change 1 ≤ ((a:ℝ)+1)/2
    linarith only [hn]
  apply (osc_one E.warning he t).trans
  apply (mul_le_mul_of_nonneg_left hh (add_nonneg (sub_nonneg.mpr he) (abs_nonneg _))).trans_eq
  change (((a:ℝ)+1)/2-1+|x|)*h = _
  ring

#print axioms TrackSharpSmall.small
end TrackSharpSmall
