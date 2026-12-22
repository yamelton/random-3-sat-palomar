module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W12
import all TrackReference.W12
public meta import TrackReference.W12
public import TrackStair.ZFinal12
import all TrackStair.ZFinal12
public meta import TrackStair.ZFinal12
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "12" band12 `TrackStair.WZ12 `TrackWindowScore.Z12


theorem Z12.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ12.dual)
    (ht : TotalsOK z.sum TrackStair.WZ12.vp TrackStair.WZ12.vn
      TrackStair.WZ12.a2 TrackStair.WZ12.b2 TrackStair.WZ12.e2) :
    endpoints (Value.score left right Seed.initial (grid band12 input12) band12 z) = Z12.interval :=
  TrackWindowScore.score_bounds band12 (G:=grid band12 input12) (z:=z)
    (x:=TrackReference.W12.x) (v:=TrackReference.W12.v) (g:=TrackReference.W12.d)
    (u:=TrackStair.WZ12.dual) TrackReference.W12.grid_ok hy
    (vp:=TrackStair.WZ12.vp) (vn:=TrackStair.WZ12.vn) (a2:=TrackStair.WZ12.a2)
    (b2:=TrackStair.WZ12.b2) (e2:=TrackStair.WZ12.e2) ht
    (rs:=Z12.rows) Z12.verified Z12.interval.eq

theorem Z12.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ12.dual)
    (ht : TotalsOK z.sum TrackStair.WZ12.vp TrackStair.WZ12.vn
      TrackStair.WZ12.a2 TrackStair.WZ12.b2 TrackStair.WZ12.e2) :
    decide ((Value.score left right Seed.initial (grid band12 input12) band12 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z12.interval_eq z hy ht) Z12.passed

#print axioms TrackWindowScore.Z12.interval_eq
#print axioms TrackWindowScore.Z12.conditional
end TrackWindowScore
