module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W05
import all TrackReference.W05
public meta import TrackReference.W05
public import TrackStair.ZFinal05
import all TrackStair.ZFinal05
public meta import TrackStair.ZFinal05
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "05" band05 `TrackStair.WZ05 `TrackWindowScore.Z05


theorem Z05.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ05.dual)
    (ht : TotalsOK z.sum TrackStair.WZ05.vp TrackStair.WZ05.vn
      TrackStair.WZ05.a2 TrackStair.WZ05.b2 TrackStair.WZ05.e2) :
    endpoints (Value.score left right Seed.initial (grid band05 input05) band05 z) = Z05.interval :=
  TrackWindowScore.score_bounds band05 (G:=grid band05 input05) (z:=z)
    (x:=TrackReference.W05.x) (v:=TrackReference.W05.v) (g:=TrackReference.W05.d)
    (u:=TrackStair.WZ05.dual) TrackReference.W05.grid_ok hy
    (vp:=TrackStair.WZ05.vp) (vn:=TrackStair.WZ05.vn) (a2:=TrackStair.WZ05.a2)
    (b2:=TrackStair.WZ05.b2) (e2:=TrackStair.WZ05.e2) ht
    (rs:=Z05.rows) Z05.verified Z05.interval.eq

theorem Z05.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ05.dual)
    (ht : TotalsOK z.sum TrackStair.WZ05.vp TrackStair.WZ05.vn
      TrackStair.WZ05.a2 TrackStair.WZ05.b2 TrackStair.WZ05.e2) :
    decide ((Value.score left right Seed.initial (grid band05 input05) band05 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z05.interval_eq z hy ht) Z05.passed

#print axioms TrackWindowScore.Z05.interval_eq
#print axioms TrackWindowScore.Z05.conditional
end TrackWindowScore
