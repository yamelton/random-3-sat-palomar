module
public import BypassFinite.Endpoint
import all BypassFinite.Endpoint
public import Bypass21.High
import all Bypass21.High
public import Bypass21.GridPassed
import all Bypass21.GridPassed
public import Bypass21.Upper
import all Bypass21.Upper
public import BypassLow.Transfer
import all BypassLow.Transfer
public import TrackStair.Ready
import all TrackStair.Ready
@[expose] public section


/-! The finite low estimate includes H = 21/1000. At its other end,
the last retained window includes H = 1981/10000. A shortfall of at
most 98512/10^8 is handled directly, including equality. -/
open Filter MeasureTheory Set ThreeSat ThreeSat.Link ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace BypassFast

open ThreeSat.Window in
structure Evidence : Prop where
  high : Bypass21.Tested
  b03 : TrackStair.Ready band03 input03
  b04 : TrackStair.Ready band04 input04
  b05 : TrackStair.Ready band05 input05
  b06 : TrackStair.Ready band06 input06
  b07 : TrackStair.Ready band07 input07
  b08 : TrackStair.Ready band08 input08
  b09 : TrackStair.Ready band09 input09
  b10 : TrackStair.Ready band10 input10
  b11 : TrackStair.Ready band11 input11
  b12 : TrackStair.Ready band12 input12
  b13 : TrackStair.Ready band13 input13
  b14 : TrackStair.Ready band14 input14
  b15 : TrackStair.Ready band15 input15
  b16 : TrackStair.Ready band16 input16
  b17 : TrackStair.Ready band17 input17
  b18 : TrackStair.Ready band18 input18
  b19 : TrackStair.Ready band19 input19
  b20 : TrackStair.Ready band20 input20

variable (proof : Evidence)
include proof

theorem coverage : Window.Proved 2100000 19810000 :=
  Window.join
    (Window.join
      (Window.join
        (Window.join
          (proof.b03.proved)
          (proof.b04.proved))
        (Window.join
          (proof.b05.proved)
          (proof.b06.proved)))
      (Window.join
        (Window.join
          (proof.b07.proved)
          (proof.b08.proved))
        (Window.join
          (proof.b09.proved)
          (Window.join
            (proof.b10.proved)
            (proof.b11.proved)))))
    (Window.join
      (Window.join
        (Window.join
          (proof.b12.proved)
          (proof.b13.proved))
        (Window.join
          (proof.b14.proved)
          (proof.b15.proved)))
      (Window.join
        (Window.join
          (proof.b16.proved)
          (proof.b17.proved))
        (Window.join
          (proof.b18.proved)
          (Window.join
            (proof.b19.proved)
            (proof.b20.proved)))))

variable {E : Experiment}

theorem middle (hp : E.prior = process.data.ν) (hc : E.Calibrated)
    (hlo : 21/1000 < Coordinate.H E.warning)
    (hhi : 98512/10^8 < Curvature.shortfall E.warning) :
    E.difference process.rate rSP ≤ -54/10^9 := by
  have hw := Link.context hp hc
  apply coverage proof hw
  refine ⟨?_, Bypass21.upper hw.data hhi⟩
  rw [Limit.atH_eq, Int.cast_ofNat]
  linarith only [hlo]

theorem difference (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.difference process.rate rSP ≤ -(8/10^6)*Gap.distance E^2 := by
  rcases le_or_gt (Coordinate.H E.warning) (21/1000) with hb|hb
  · exact BypassFinite.low021 hp h hb
  rcases le_or_gt (Curvature.shortfall E.warning) (98512/10^8) with ha|ha
  · exact Bypass21.high_of proof.high Bypass21.Grid.passed hp h ha
  linarith only [middle proof hp h hb ha, Gap.small hp h]

/-- The same all-law inequality suffices for the threshold argument. -/
theorem comparison : MomentComparison process rSP := by
  intro E hp h
  rw [← Experiment.difference_eq]
  exact (difference proof hp h).trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

theorem value (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.value process.rate rSP ≤ -(8/10^6)*Gap.distance E^2 :=
  BypassKit.value (difference proof) hp h

theorem equality (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.value process.rate rSP = 0 ↔
      (∀ᵐ p ∂E.law, X p = x p) ∨ (∀ᵐ p ∂E.law, X p = 0 ∨ X p = 1) :=
  BypassKit.equality (difference proof) hp h

theorem information_gap : Random3SAT.InformationGap :=
  BypassKit.information_gap (difference proof)

end BypassFast
