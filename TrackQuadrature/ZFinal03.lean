module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W03
import all TrackReference.W03
public meta import TrackReference.W03
public import TrackStair.ZFinal03
import all TrackStair.ZFinal03
public meta import TrackStair.ZFinal03
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "03" band03 `TrackStair.WZ03 `TrackWindowScore.Z03


theorem Z03.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ03.dual)
    (ht : TotalsOK z.sum TrackStair.WZ03.vp TrackStair.WZ03.vn
      TrackStair.WZ03.a2 TrackStair.WZ03.b2 TrackStair.WZ03.e2) :
    endpoints (Value.score left right Seed.initial (grid band03 input03) band03 z) = Z03.interval :=
  TrackWindowScore.score_bounds band03 (G:=grid band03 input03) (z:=z)
    (x:=TrackReference.W03.x) (v:=TrackReference.W03.v) (g:=TrackReference.W03.d)
    (u:=TrackStair.WZ03.dual) TrackReference.W03.grid_ok hy
    (vp:=TrackStair.WZ03.vp) (vn:=TrackStair.WZ03.vn) (a2:=TrackStair.WZ03.a2)
    (b2:=TrackStair.WZ03.b2) (e2:=TrackStair.WZ03.e2) ht
    (rs:=Z03.rows) Z03.verified Z03.interval.eq

theorem Z03.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ03.dual)
    (ht : TotalsOK z.sum TrackStair.WZ03.vp TrackStair.WZ03.vn
      TrackStair.WZ03.a2 TrackStair.WZ03.b2 TrackStair.WZ03.e2) :
    decide ((Value.score left right Seed.initial (grid band03 input03) band03 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z03.interval_eq z hy ht) Z03.passed

#print axioms TrackWindowScore.Z03.interval_eq
#print axioms TrackWindowScore.Z03.conditional
end TrackWindowScore
