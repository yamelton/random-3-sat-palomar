module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W20
import all TrackReference.W20
public meta import TrackReference.W20
public import TrackStair.ZFinal20
import all TrackStair.ZFinal20
public meta import TrackStair.ZFinal20
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "20" band20 `TrackStair.WZ20 `TrackWindowScore.Z20


theorem Z20.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ20.dual)
    (ht : TotalsOK z.sum TrackStair.WZ20.vp TrackStair.WZ20.vn
      TrackStair.WZ20.a2 TrackStair.WZ20.b2 TrackStair.WZ20.e2) :
    endpoints (Value.score left right Seed.initial (grid band20 input20) band20 z) = Z20.interval :=
  TrackWindowScore.score_bounds band20 (G:=grid band20 input20) (z:=z)
    (x:=TrackReference.W20.x) (v:=TrackReference.W20.v) (g:=TrackReference.W20.d)
    (u:=TrackStair.WZ20.dual) TrackReference.W20.grid_ok hy
    (vp:=TrackStair.WZ20.vp) (vn:=TrackStair.WZ20.vn) (a2:=TrackStair.WZ20.a2)
    (b2:=TrackStair.WZ20.b2) (e2:=TrackStair.WZ20.e2) ht
    (rs:=Z20.rows) Z20.verified Z20.interval.eq

theorem Z20.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ20.dual)
    (ht : TotalsOK z.sum TrackStair.WZ20.vp TrackStair.WZ20.vn
      TrackStair.WZ20.a2 TrackStair.WZ20.b2 TrackStair.WZ20.e2) :
    decide ((Value.score left right Seed.initial (grid band20 input20) band20 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z20.interval_eq z hy ht) Z20.passed

#print axioms TrackWindowScore.Z20.interval_eq
#print axioms TrackWindowScore.Z20.conditional
end TrackWindowScore
