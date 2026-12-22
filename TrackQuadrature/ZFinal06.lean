module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W06
import all TrackReference.W06
public meta import TrackReference.W06
public import TrackStair.ZFinal06
import all TrackStair.ZFinal06
public meta import TrackStair.ZFinal06
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "06" band06 `TrackStair.WZ06 `TrackWindowScore.Z06


theorem Z06.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ06.dual)
    (ht : TotalsOK z.sum TrackStair.WZ06.vp TrackStair.WZ06.vn
      TrackStair.WZ06.a2 TrackStair.WZ06.b2 TrackStair.WZ06.e2) :
    endpoints (Value.score left right Seed.initial (grid band06 input06) band06 z) = Z06.interval :=
  TrackWindowScore.score_bounds band06 (G:=grid band06 input06) (z:=z)
    (x:=TrackReference.W06.x) (v:=TrackReference.W06.v) (g:=TrackReference.W06.d)
    (u:=TrackStair.WZ06.dual) TrackReference.W06.grid_ok hy
    (vp:=TrackStair.WZ06.vp) (vn:=TrackStair.WZ06.vn) (a2:=TrackStair.WZ06.a2)
    (b2:=TrackStair.WZ06.b2) (e2:=TrackStair.WZ06.e2) ht
    (rs:=Z06.rows) Z06.verified Z06.interval.eq

theorem Z06.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ06.dual)
    (ht : TotalsOK z.sum TrackStair.WZ06.vp TrackStair.WZ06.vn
      TrackStair.WZ06.a2 TrackStair.WZ06.b2 TrackStair.WZ06.e2) :
    decide ((Value.score left right Seed.initial (grid band06 input06) band06 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z06.interval_eq z hy ht) Z06.passed

#print axioms TrackWindowScore.Z06.interval_eq
#print axioms TrackWindowScore.Z06.conditional
end TrackWindowScore
