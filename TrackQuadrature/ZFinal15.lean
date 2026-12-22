module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W15
import all TrackReference.W15
public meta import TrackReference.W15
public import TrackStair.ZFinal15
import all TrackStair.ZFinal15
public meta import TrackStair.ZFinal15
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "15" band15 `TrackStair.WZ15 `TrackWindowScore.Z15


theorem Z15.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ15.dual)
    (ht : TotalsOK z.sum TrackStair.WZ15.vp TrackStair.WZ15.vn
      TrackStair.WZ15.a2 TrackStair.WZ15.b2 TrackStair.WZ15.e2) :
    endpoints (Value.score left right Seed.initial (grid band15 input15) band15 z) = Z15.interval :=
  TrackWindowScore.score_bounds band15 (G:=grid band15 input15) (z:=z)
    (x:=TrackReference.W15.x) (v:=TrackReference.W15.v) (g:=TrackReference.W15.d)
    (u:=TrackStair.WZ15.dual) TrackReference.W15.grid_ok hy
    (vp:=TrackStair.WZ15.vp) (vn:=TrackStair.WZ15.vn) (a2:=TrackStair.WZ15.a2)
    (b2:=TrackStair.WZ15.b2) (e2:=TrackStair.WZ15.e2) ht
    (rs:=Z15.rows) Z15.verified Z15.interval.eq

theorem Z15.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ15.dual)
    (ht : TotalsOK z.sum TrackStair.WZ15.vp TrackStair.WZ15.vn
      TrackStair.WZ15.a2 TrackStair.WZ15.b2 TrackStair.WZ15.e2) :
    decide ((Value.score left right Seed.initial (grid band15 input15) band15 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z15.interval_eq z hy ht) Z15.passed

#print axioms TrackWindowScore.Z15.interval_eq
#print axioms TrackWindowScore.Z15.conditional
end TrackWindowScore
