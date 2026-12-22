module
public import TrackReference.Norm
import all TrackReference.Norm
@[expose] public section


namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.FixedLog ThreeSat.Quadrature
set_option maxHeartbeats 0
set_option maxRecDepth 524288
set_option Elab.async false

theorem msgS : OnMsg (2^65) singlesA := checked_msg (by decide +kernel)
theorem msgQ : OnMsg (2^130) outRule := checked_msg (by decide +kernel)

theorem massA : mass singlesA = 36893488147419103232 := by decide +kernel
theorem massQ : mass outRule = 738110396089682612177306082201126050768863274165489788379443037013798771533495165044356425656336 := by
  decide +kernel

theorem passed110 : decide (normCheck outRule (singles atoms) = true) = true := by
  apply decide_eq_true
  change normCheck outRule singlesA = true
  unfold normCheck
  rw [pairNat_eq msgQ msgQ (by decide : 260 < 512) (by decide),
      pairNat_eq msgQ msgS (by decide : 195 < 512) (by decide),
      pairNat_eq msgS msgS (by decide : 130 < 512) (by decide),
      checkedU,checkedV,checkedW,massA,massQ]
  decide +kernel

#print axioms TrackReference.passed110
end TrackReference
