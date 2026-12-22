module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W18
import all TrackReference.W18
public meta import TrackReference.W18
public import TrackStair.ZFinal18
import all TrackStair.ZFinal18
public meta import TrackStair.ZFinal18
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "18" band18 `TrackStair.WZ18 `TrackWindowScore.Z18


theorem Z18.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ18.dual)
    (ht : TotalsOK z.sum TrackStair.WZ18.vp TrackStair.WZ18.vn
      TrackStair.WZ18.a2 TrackStair.WZ18.b2 TrackStair.WZ18.e2) :
    endpoints (Value.score left right Seed.initial (grid band18 input18) band18 z) = Z18.interval :=
  TrackWindowScore.score_bounds band18 (G:=grid band18 input18) (z:=z)
    (x:=TrackReference.W18.x) (v:=TrackReference.W18.v) (g:=TrackReference.W18.d)
    (u:=TrackStair.WZ18.dual) TrackReference.W18.grid_ok hy
    (vp:=TrackStair.WZ18.vp) (vn:=TrackStair.WZ18.vn) (a2:=TrackStair.WZ18.a2)
    (b2:=TrackStair.WZ18.b2) (e2:=TrackStair.WZ18.e2) ht
    (rs:=Z18.rows) Z18.verified Z18.interval.eq

theorem Z18.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ18.dual)
    (ht : TotalsOK z.sum TrackStair.WZ18.vp TrackStair.WZ18.vn
      TrackStair.WZ18.a2 TrackStair.WZ18.b2 TrackStair.WZ18.e2) :
    decide ((Value.score left right Seed.initial (grid band18 input18) band18 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z18.interval_eq z hy ht) Z18.passed

#print axioms TrackWindowScore.Z18.interval_eq
#print axioms TrackWindowScore.Z18.conditional
end TrackWindowScore
