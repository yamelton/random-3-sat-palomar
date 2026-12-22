module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W10
import all TrackReference.W10
public meta import TrackReference.W10
public import TrackStair.ZFinal10
import all TrackStair.ZFinal10
public meta import TrackStair.ZFinal10
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "10" band10 `TrackStair.WZ10 `TrackWindowScore.Z10


theorem Z10.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ10.dual)
    (ht : TotalsOK z.sum TrackStair.WZ10.vp TrackStair.WZ10.vn
      TrackStair.WZ10.a2 TrackStair.WZ10.b2 TrackStair.WZ10.e2) :
    endpoints (Value.score left right Seed.initial (grid band10 input10) band10 z) = Z10.interval :=
  TrackWindowScore.score_bounds band10 (G:=grid band10 input10) (z:=z)
    (x:=TrackReference.W10.x) (v:=TrackReference.W10.v) (g:=TrackReference.W10.d)
    (u:=TrackStair.WZ10.dual) TrackReference.W10.grid_ok hy
    (vp:=TrackStair.WZ10.vp) (vn:=TrackStair.WZ10.vn) (a2:=TrackStair.WZ10.a2)
    (b2:=TrackStair.WZ10.b2) (e2:=TrackStair.WZ10.e2) ht
    (rs:=Z10.rows) Z10.verified Z10.interval.eq

theorem Z10.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ10.dual)
    (ht : TotalsOK z.sum TrackStair.WZ10.vp TrackStair.WZ10.vn
      TrackStair.WZ10.a2 TrackStair.WZ10.b2 TrackStair.WZ10.e2) :
    decide ((Value.score left right Seed.initial (grid band10 input10) band10 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z10.interval_eq z hy ht) Z10.passed

#print axioms TrackWindowScore.Z10.interval_eq
#print axioms TrackWindowScore.Z10.conditional
end TrackWindowScore
