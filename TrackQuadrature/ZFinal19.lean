module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W19
import all TrackReference.W19
public meta import TrackReference.W19
public import TrackStair.ZFinal19
import all TrackStair.ZFinal19
public meta import TrackStair.ZFinal19
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "19" band19 `TrackStair.WZ19 `TrackWindowScore.Z19


theorem Z19.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ19.dual)
    (ht : TotalsOK z.sum TrackStair.WZ19.vp TrackStair.WZ19.vn
      TrackStair.WZ19.a2 TrackStair.WZ19.b2 TrackStair.WZ19.e2) :
    endpoints (Value.score left right Seed.initial (grid band19 input19) band19 z) = Z19.interval :=
  TrackWindowScore.score_bounds band19 (G:=grid band19 input19) (z:=z)
    (x:=TrackReference.W19.x) (v:=TrackReference.W19.v) (g:=TrackReference.W19.d)
    (u:=TrackStair.WZ19.dual) TrackReference.W19.grid_ok hy
    (vp:=TrackStair.WZ19.vp) (vn:=TrackStair.WZ19.vn) (a2:=TrackStair.WZ19.a2)
    (b2:=TrackStair.WZ19.b2) (e2:=TrackStair.WZ19.e2) ht
    (rs:=Z19.rows) Z19.verified Z19.interval.eq

theorem Z19.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ19.dual)
    (ht : TotalsOK z.sum TrackStair.WZ19.vp TrackStair.WZ19.vn
      TrackStair.WZ19.a2 TrackStair.WZ19.b2 TrackStair.WZ19.e2) :
    decide ((Value.score left right Seed.initial (grid band19 input19) band19 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z19.interval_eq z hy ht) Z19.passed

#print axioms TrackWindowScore.Z19.interval_eq
#print axioms TrackWindowScore.Z19.conditional
end TrackWindowScore
