module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W17
import all TrackReference.W17
public meta import TrackReference.W17
public import TrackStair.ZFinal17
import all TrackStair.ZFinal17
public meta import TrackStair.ZFinal17
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "17" band17 `TrackStair.WZ17 `TrackWindowScore.Z17


theorem Z17.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ17.dual)
    (ht : TotalsOK z.sum TrackStair.WZ17.vp TrackStair.WZ17.vn
      TrackStair.WZ17.a2 TrackStair.WZ17.b2 TrackStair.WZ17.e2) :
    endpoints (Value.score left right Seed.initial (grid band17 input17) band17 z) = Z17.interval :=
  TrackWindowScore.score_bounds band17 (G:=grid band17 input17) (z:=z)
    (x:=TrackReference.W17.x) (v:=TrackReference.W17.v) (g:=TrackReference.W17.d)
    (u:=TrackStair.WZ17.dual) TrackReference.W17.grid_ok hy
    (vp:=TrackStair.WZ17.vp) (vn:=TrackStair.WZ17.vn) (a2:=TrackStair.WZ17.a2)
    (b2:=TrackStair.WZ17.b2) (e2:=TrackStair.WZ17.e2) ht
    (rs:=Z17.rows) Z17.verified Z17.interval.eq

theorem Z17.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ17.dual)
    (ht : TotalsOK z.sum TrackStair.WZ17.vp TrackStair.WZ17.vn
      TrackStair.WZ17.a2 TrackStair.WZ17.b2 TrackStair.WZ17.e2) :
    decide ((Value.score left right Seed.initial (grid band17 input17) band17 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z17.interval_eq z hy ht) Z17.passed

#print axioms TrackWindowScore.Z17.interval_eq
#print axioms TrackWindowScore.Z17.conditional
end TrackWindowScore
