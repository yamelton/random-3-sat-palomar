module
public import TrackGrams.WinRadiusBuild
import all TrackGrams.WinRadiusBuild
public meta import TrackGrams.WinRadiusBuild
public import TrackReference.W14
import all TrackReference.W14
public meta import TrackReference.W14
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.radius "14" ThreeSat.Window.band14

namespace TrackHigh.W14
open ThreeSat Packet Cascade TrackPower.Window ThreeSat.Window

theorem radii_ok : RadiiOK (grid band14 input14) band14 rad :=
  TrackHigh.radii_ok TrackReference.W14.grid_ok (by decide) radTest

theorem rad_eq (j : ℕ) (hj : j < 91) :
    Linear.val (radii left right (grid band14 input14) band14) j = (rad j : ℤ) :=
  radii_ok.rad_eq j hj

theorem rad_bound (j : ℕ) : rad j < 2^52 := by
  change TrackPower.Dense.digit 52 radWord j < _
  rw [TrackPower.Dense.digit_eq]
  exact Nat.mod_lt _ (by decide)

theorem scales : Cascade.scales left right (grid band14 input14) band14
    (radii left right (grid band14 input14) band14) = true :=
  radii_ok.scales

theorem angle : Cascade.angle left right (grid band14 input14) band14 = true :=
  TrackHigh.angle_ok TrackReference.W14.grid_ok angleTest

#print axioms rad_eq
#print axioms scales
#print axioms angle
end TrackHigh.W14
