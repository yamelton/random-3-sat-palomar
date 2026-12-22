module
public import TrackMidpoint.Charge21
import all TrackMidpoint.Charge21
public import TrackSharpPos.Bound
import all TrackSharpPos.Bound
@[expose] public section


/-! The zeroth front mode uses the square-root charge. The mean is
controlled by a height shortfall and the square of the 61st prior moment. -/
open MeasureTheory Set Real Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace TrackSharpZero
open ThreeSat ThreeSat.Mellin ThreeSat.Thin
open ThreeSat.Coordinate ThreeSat.Analytic ThreeSat.Blind
open ThreeSat.Curvature

theorem zero {E : Experiment} {r : ℝ≥0} {δ : ℝ} (h : E.Calibrated)
    (hp : Curvature.Prior E) (hr : 2*(r:ℝ) ≤ 13) (hs : shortfall E.warning ≤ δ)
    (x : ℝ) (t : Rear) :
    |level E.warning r (Spectrum.root 0 x) t -
      level (diag E).warning r (Spectrum.root 0 x) t| ≤
      (52*(43*δ/60+(6576879/10^9)^2))*coeff (Spectrum.root 0 x) := by
  obtain ⟨c,hc,hm⟩ := Bypass21.charge_bound h
  have hn := (E.b_mean 61).nonneg fun p => pow_nonneg (xr p).1 _
  have hb := pow_le_pow_left₀ hn (hp 61 (by decide)) 2
  rw [show Curvature.B 61 = 6576879 by decide] at hb
  unfold Curvature.up at hb
  have hi : c ≤ 43*δ/60+(6576879/10^9)^2 := by
    norm_num at hb ⊢
    linarith only [hc,hs,hb]
  have hc' : 0 ≤ c := hm.nonneg (charge_nn (by norm_num) (by norm_num))
  have ha : 1/2 ≤ (Spectrum.root 0 x).val.re := by
    change (1:ℝ)/2 ≤ ((0:ℕ)+1 : ℝ)/2
    norm_num
  rw [diag_warning]
  apply (TrackSharpPos.level_charge (r:=r) (E:=E.warning) (h.power 1)
    (by norm_num) (by norm_num) hm ha t).trans
  calc
    _ = (2*(r:ℝ)*c) * (4*coeff (Spectrum.root 0 x)) := by ring
    _ ≤ (13*(43*δ/60+(6576879/10^9)^2)) * (4*coeff (Spectrum.root 0 x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hr hi hc' (by norm_num))
        (by unfold coeff; positivity)
    _ = _ := by ring

theorem zero_of_height {E : Experiment} {r : ℝ≥0} {h₀ : ℝ} (h : E.Calibrated)
    (hp : Curvature.Prior E) (hr : 2*(r:ℝ) ≤ 13)
    (hd : H (diag E.warning) ≤ 19908512/10^8)
    (he : h₀/10^8 ≤ H E.warning) (x : ℝ) (t : Rear) :
    |level E.warning r (Spectrum.root 0 x) t -
      level (diag E).warning r (Spectrum.root 0 x) t| ≤
      (52*(43*((19908512-h₀)/10^8)/60+(6576879/10^9)^2))*coeff (Spectrum.root 0 x) := by
  refine zero h hp hr ?_ x t
  unfold shortfall
  linarith only [hd,he]

#print axioms TrackSharpZero.zero_of_height
end TrackSharpZero
