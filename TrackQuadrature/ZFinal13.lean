module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W13
import all TrackReference.W13
public meta import TrackReference.W13
public import TrackStair.ZFinal13
import all TrackStair.ZFinal13
public meta import TrackStair.ZFinal13
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "13" band13 `TrackStair.WZ13 `TrackWindowScore.Z13


theorem Z13.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ13.dual)
    (ht : TotalsOK z.sum TrackStair.WZ13.vp TrackStair.WZ13.vn
      TrackStair.WZ13.a2 TrackStair.WZ13.b2 TrackStair.WZ13.e2) :
    endpoints (Value.score left right Seed.initial (grid band13 input13) band13 z) = Z13.interval :=
  TrackWindowScore.score_bounds band13 (G:=grid band13 input13) (z:=z)
    (x:=TrackReference.W13.x) (v:=TrackReference.W13.v) (g:=TrackReference.W13.d)
    (u:=TrackStair.WZ13.dual) TrackReference.W13.grid_ok hy
    (vp:=TrackStair.WZ13.vp) (vn:=TrackStair.WZ13.vn) (a2:=TrackStair.WZ13.a2)
    (b2:=TrackStair.WZ13.b2) (e2:=TrackStair.WZ13.e2) ht
    (rs:=Z13.rows) Z13.verified Z13.interval.eq

theorem Z13.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ13.dual)
    (ht : TotalsOK z.sum TrackStair.WZ13.vp TrackStair.WZ13.vn
      TrackStair.WZ13.a2 TrackStair.WZ13.b2 TrackStair.WZ13.e2) :
    decide ((Value.score left right Seed.initial (grid band13 input13) band13 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z13.interval_eq z hy ht) Z13.passed

#print axioms TrackWindowScore.Z13.interval_eq
#print axioms TrackWindowScore.Z13.conditional
end TrackWindowScore
