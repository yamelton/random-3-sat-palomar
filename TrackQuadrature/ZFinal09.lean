module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W09
import all TrackReference.W09
public meta import TrackReference.W09
public import TrackStair.ZFinal09
import all TrackStair.ZFinal09
public meta import TrackStair.ZFinal09
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "09" band09 `TrackStair.WZ09 `TrackWindowScore.Z09


theorem Z09.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ09.dual)
    (ht : TotalsOK z.sum TrackStair.WZ09.vp TrackStair.WZ09.vn
      TrackStair.WZ09.a2 TrackStair.WZ09.b2 TrackStair.WZ09.e2) :
    endpoints (Value.score left right Seed.initial (grid band09 input09) band09 z) = Z09.interval :=
  TrackWindowScore.score_bounds band09 (G:=grid band09 input09) (z:=z)
    (x:=TrackReference.W09.x) (v:=TrackReference.W09.v) (g:=TrackReference.W09.d)
    (u:=TrackStair.WZ09.dual) TrackReference.W09.grid_ok hy
    (vp:=TrackStair.WZ09.vp) (vn:=TrackStair.WZ09.vn) (a2:=TrackStair.WZ09.a2)
    (b2:=TrackStair.WZ09.b2) (e2:=TrackStair.WZ09.e2) ht
    (rs:=Z09.rows) Z09.verified Z09.interval.eq

theorem Z09.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ09.dual)
    (ht : TotalsOK z.sum TrackStair.WZ09.vp TrackStair.WZ09.vn
      TrackStair.WZ09.a2 TrackStair.WZ09.b2 TrackStair.WZ09.e2) :
    decide ((Value.score left right Seed.initial (grid band09 input09) band09 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z09.interval_eq z hy ht) Z09.passed

#print axioms TrackWindowScore.Z09.interval_eq
#print axioms TrackWindowScore.Z09.conditional
end TrackWindowScore
