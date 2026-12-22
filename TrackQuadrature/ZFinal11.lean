module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W11
import all TrackReference.W11
public meta import TrackReference.W11
public import TrackStair.ZFinal11
import all TrackStair.ZFinal11
public meta import TrackStair.ZFinal11
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "11" band11 `TrackStair.WZ11 `TrackWindowScore.Z11


theorem Z11.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ11.dual)
    (ht : TotalsOK z.sum TrackStair.WZ11.vp TrackStair.WZ11.vn
      TrackStair.WZ11.a2 TrackStair.WZ11.b2 TrackStair.WZ11.e2) :
    endpoints (Value.score left right Seed.initial (grid band11 input11) band11 z) = Z11.interval :=
  TrackWindowScore.score_bounds band11 (G:=grid band11 input11) (z:=z)
    (x:=TrackReference.W11.x) (v:=TrackReference.W11.v) (g:=TrackReference.W11.d)
    (u:=TrackStair.WZ11.dual) TrackReference.W11.grid_ok hy
    (vp:=TrackStair.WZ11.vp) (vn:=TrackStair.WZ11.vn) (a2:=TrackStair.WZ11.a2)
    (b2:=TrackStair.WZ11.b2) (e2:=TrackStair.WZ11.e2) ht
    (rs:=Z11.rows) Z11.verified Z11.interval.eq

theorem Z11.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ11.dual)
    (ht : TotalsOK z.sum TrackStair.WZ11.vp TrackStair.WZ11.vn
      TrackStair.WZ11.a2 TrackStair.WZ11.b2 TrackStair.WZ11.e2) :
    decide ((Value.score left right Seed.initial (grid band11 input11) band11 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z11.interval_eq z hy ht) Z11.passed

#print axioms TrackWindowScore.Z11.interval_eq
#print axioms TrackWindowScore.Z11.conditional
end TrackWindowScore
