module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W07
import all TrackReference.W07
public meta import TrackReference.W07
public import TrackStair.ZFinal07
import all TrackStair.ZFinal07
public meta import TrackStair.ZFinal07
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "07" band07 `TrackStair.WZ07 `TrackWindowScore.Z07


theorem Z07.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ07.dual)
    (ht : TotalsOK z.sum TrackStair.WZ07.vp TrackStair.WZ07.vn
      TrackStair.WZ07.a2 TrackStair.WZ07.b2 TrackStair.WZ07.e2) :
    endpoints (Value.score left right Seed.initial (grid band07 input07) band07 z) = Z07.interval :=
  TrackWindowScore.score_bounds band07 (G:=grid band07 input07) (z:=z)
    (x:=TrackReference.W07.x) (v:=TrackReference.W07.v) (g:=TrackReference.W07.d)
    (u:=TrackStair.WZ07.dual) TrackReference.W07.grid_ok hy
    (vp:=TrackStair.WZ07.vp) (vn:=TrackStair.WZ07.vn) (a2:=TrackStair.WZ07.a2)
    (b2:=TrackStair.WZ07.b2) (e2:=TrackStair.WZ07.e2) ht
    (rs:=Z07.rows) Z07.verified Z07.interval.eq

theorem Z07.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ07.dual)
    (ht : TotalsOK z.sum TrackStair.WZ07.vp TrackStair.WZ07.vn
      TrackStair.WZ07.a2 TrackStair.WZ07.b2 TrackStair.WZ07.e2) :
    decide ((Value.score left right Seed.initial (grid band07 input07) band07 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z07.interval_eq z hy ht) Z07.passed

#print axioms TrackWindowScore.Z07.interval_eq
#print axioms TrackWindowScore.Z07.conditional
end TrackWindowScore
