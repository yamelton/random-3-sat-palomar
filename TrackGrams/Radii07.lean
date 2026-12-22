module
public import TrackGrams.WinRadiusBuild
import all TrackGrams.WinRadiusBuild
public meta import TrackGrams.WinRadiusBuild
public import TrackReference.W07
import all TrackReference.W07
public meta import TrackReference.W07
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.radius "07" ThreeSat.Window.band07

namespace TrackHigh.W07
open ThreeSat Packet Cascade TrackPower.Window ThreeSat.Window

theorem radii_ok : RadiiOK (grid band07 input07) band07 rad :=
  TrackHigh.radii_ok TrackReference.W07.grid_ok (by decide) radTest

theorem rad_eq (j : ℕ) (hj : j < 91) :
    Linear.val (radii left right (grid band07 input07) band07) j = (rad j : ℤ) :=
  radii_ok.rad_eq j hj

theorem rad_bound (j : ℕ) : rad j < 2^52 := by
  change TrackPower.Dense.digit 52 radWord j < _
  rw [TrackPower.Dense.digit_eq]
  exact Nat.mod_lt _ (by decide)

theorem scales : Cascade.scales left right (grid band07 input07) band07
    (radii left right (grid band07 input07) band07) = true :=
  radii_ok.scales

theorem angle : Cascade.angle left right (grid band07 input07) band07 = true :=
  TrackHigh.angle_ok TrackReference.W07.grid_ok angleTest

#print axioms rad_eq
#print axioms scales
#print axioms angle
end TrackHigh.W07
