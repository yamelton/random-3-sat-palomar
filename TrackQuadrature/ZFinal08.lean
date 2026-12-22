module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W08
import all TrackReference.W08
public meta import TrackReference.W08
public import TrackStair.ZFinal08
import all TrackStair.ZFinal08
public meta import TrackStair.ZFinal08
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "08" band08 `TrackStair.WZ08 `TrackWindowScore.Z08


theorem Z08.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ08.dual)
    (ht : TotalsOK z.sum TrackStair.WZ08.vp TrackStair.WZ08.vn
      TrackStair.WZ08.a2 TrackStair.WZ08.b2 TrackStair.WZ08.e2) :
    endpoints (Value.score left right Seed.initial (grid band08 input08) band08 z) = Z08.interval :=
  TrackWindowScore.score_bounds band08 (G:=grid band08 input08) (z:=z)
    (x:=TrackReference.W08.x) (v:=TrackReference.W08.v) (g:=TrackReference.W08.d)
    (u:=TrackStair.WZ08.dual) TrackReference.W08.grid_ok hy
    (vp:=TrackStair.WZ08.vp) (vn:=TrackStair.WZ08.vn) (a2:=TrackStair.WZ08.a2)
    (b2:=TrackStair.WZ08.b2) (e2:=TrackStair.WZ08.e2) ht
    (rs:=Z08.rows) Z08.verified Z08.interval.eq

theorem Z08.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ08.dual)
    (ht : TotalsOK z.sum TrackStair.WZ08.vp TrackStair.WZ08.vn
      TrackStair.WZ08.a2 TrackStair.WZ08.b2 TrackStair.WZ08.e2) :
    decide ((Value.score left right Seed.initial (grid band08 input08) band08 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z08.interval_eq z hy ht) Z08.passed

#print axioms TrackWindowScore.Z08.interval_eq
#print axioms TrackWindowScore.Z08.conditional
end TrackWindowScore
