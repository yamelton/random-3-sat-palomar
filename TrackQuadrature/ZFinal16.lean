module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W16
import all TrackReference.W16
public meta import TrackReference.W16
public import TrackStair.ZFinal16
import all TrackStair.ZFinal16
public meta import TrackStair.ZFinal16
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "16" band16 `TrackStair.WZ16 `TrackWindowScore.Z16


theorem Z16.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ16.dual)
    (ht : TotalsOK z.sum TrackStair.WZ16.vp TrackStair.WZ16.vn
      TrackStair.WZ16.a2 TrackStair.WZ16.b2 TrackStair.WZ16.e2) :
    endpoints (Value.score left right Seed.initial (grid band16 input16) band16 z) = Z16.interval :=
  TrackWindowScore.score_bounds band16 (G:=grid band16 input16) (z:=z)
    (x:=TrackReference.W16.x) (v:=TrackReference.W16.v) (g:=TrackReference.W16.d)
    (u:=TrackStair.WZ16.dual) TrackReference.W16.grid_ok hy
    (vp:=TrackStair.WZ16.vp) (vn:=TrackStair.WZ16.vn) (a2:=TrackStair.WZ16.a2)
    (b2:=TrackStair.WZ16.b2) (e2:=TrackStair.WZ16.e2) ht
    (rs:=Z16.rows) Z16.verified Z16.interval.eq

theorem Z16.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ16.dual)
    (ht : TotalsOK z.sum TrackStair.WZ16.vp TrackStair.WZ16.vn
      TrackStair.WZ16.a2 TrackStair.WZ16.b2 TrackStair.WZ16.e2) :
    decide ((Value.score left right Seed.initial (grid band16 input16) band16 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z16.interval_eq z hy ht) Z16.passed

#print axioms TrackWindowScore.Z16.interval_eq
#print axioms TrackWindowScore.Z16.conditional
end TrackWindowScore
