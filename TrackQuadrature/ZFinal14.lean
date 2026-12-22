module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W14
import all TrackReference.W14
public meta import TrackReference.W14
public import TrackStair.ZFinal14
import all TrackStair.ZFinal14
public meta import TrackStair.ZFinal14
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "14" band14 `TrackStair.WZ14 `TrackWindowScore.Z14


theorem Z14.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ14.dual)
    (ht : TotalsOK z.sum TrackStair.WZ14.vp TrackStair.WZ14.vn
      TrackStair.WZ14.a2 TrackStair.WZ14.b2 TrackStair.WZ14.e2) :
    endpoints (Value.score left right Seed.initial (grid band14 input14) band14 z) = Z14.interval :=
  TrackWindowScore.score_bounds band14 (G:=grid band14 input14) (z:=z)
    (x:=TrackReference.W14.x) (v:=TrackReference.W14.v) (g:=TrackReference.W14.d)
    (u:=TrackStair.WZ14.dual) TrackReference.W14.grid_ok hy
    (vp:=TrackStair.WZ14.vp) (vn:=TrackStair.WZ14.vn) (a2:=TrackStair.WZ14.a2)
    (b2:=TrackStair.WZ14.b2) (e2:=TrackStair.WZ14.e2) ht
    (rs:=Z14.rows) Z14.verified Z14.interval.eq

theorem Z14.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ14.dual)
    (ht : TotalsOK z.sum TrackStair.WZ14.vp TrackStair.WZ14.vn
      TrackStair.WZ14.a2 TrackStair.WZ14.b2 TrackStair.WZ14.e2) :
    decide ((Value.score left right Seed.initial (grid band14 input14) band14 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z14.interval_eq z hy ht) Z14.passed

#print axioms TrackWindowScore.Z14.interval_eq
#print axioms TrackWindowScore.Z14.conditional
end TrackWindowScore
