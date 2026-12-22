module
public import TrackGrams.WinRadiusBuild
import all TrackGrams.WinRadiusBuild
public meta import TrackGrams.WinRadiusBuild
public import TrackReference.W11
import all TrackReference.W11
public meta import TrackReference.W11
@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackHigh.Build.radius "11" ThreeSat.Window.band11

namespace TrackHigh.W11
open ThreeSat Packet Cascade TrackPower.Window ThreeSat.Window

theorem radii_ok : RadiiOK (grid band11 input11) band11 rad :=
  TrackHigh.radii_ok TrackReference.W11.grid_ok (by decide) radTest

theorem rad_eq (j : ℕ) (hj : j < 91) :
    Linear.val (radii left right (grid band11 input11) band11) j = (rad j : ℤ) :=
  radii_ok.rad_eq j hj

theorem rad_bound (j : ℕ) : rad j < 2^52 := by
  change TrackPower.Dense.digit 52 radWord j < _
  rw [TrackPower.Dense.digit_eq]
  exact Nat.mod_lt _ (by decide)

theorem scales : Cascade.scales left right (grid band11 input11) band11
    (radii left right (grid band11 input11) band11) = true :=
  radii_ok.scales

theorem angle : Cascade.angle left right (grid band11 input11) band11 = true :=
  TrackHigh.angle_ok TrackReference.W11.grid_ok angleTest

#print axioms rad_eq
#print axioms scales
#print axioms angle
end TrackHigh.W11
