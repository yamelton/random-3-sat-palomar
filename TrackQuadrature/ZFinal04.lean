module
public import TrackQuadrature.StairBounds
import all TrackQuadrature.StairBounds
public meta import TrackQuadrature.StairBounds
public import TrackReference.W04
import all TrackReference.W04
public meta import TrackReference.W04
public import TrackStair.ZFinal04
import all TrackStair.ZFinal04
public meta import TrackStair.ZFinal04
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure ThreeSat.Window TrackPower.Window
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd Lean.Elab.Command.liftCoreM do
  Compiler.Stair.verifyBounds "04" band04 `TrackStair.WZ04 `TrackWindowScore.Z04


theorem Z04.interval_eq (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ04.dual)
    (ht : TotalsOK z.sum TrackStair.WZ04.vp TrackStair.WZ04.vn
      TrackStair.WZ04.a2 TrackStair.WZ04.b2 TrackStair.WZ04.e2) :
    endpoints (Value.score left right Seed.initial (grid band04 input04) band04 z) = Z04.interval :=
  TrackWindowScore.score_bounds band04 (G:=grid band04 input04) (z:=z)
    (x:=TrackReference.W04.x) (v:=TrackReference.W04.v) (g:=TrackReference.W04.d)
    (u:=TrackStair.WZ04.dual) TrackReference.W04.grid_ok hy
    (vp:=TrackStair.WZ04.vp) (vn:=TrackStair.WZ04.vn) (a2:=TrackStair.WZ04.a2)
    (b2:=TrackStair.WZ04.b2) (e2:=TrackStair.WZ04.e2) ht
    (rs:=Z04.rows) Z04.verified Z04.interval.eq

theorem Z04.conditional (z : Slope.Result)
    (hy : DualOK z.dual TrackStair.WZ04.dual)
    (ht : TotalsOK z.sum TrackStair.WZ04.vp TrackStair.WZ04.vn
      TrackStair.WZ04.a2 TrackStair.WZ04.b2 TrackStair.WZ04.e2) :
    decide ((Value.score left right Seed.initial (grid band04 input04) band04 z).hi * 10^9 ≤ -54*D)=true :=
  upper_of_bounds (Z04.interval_eq z hy ht) Z04.passed

#print axioms TrackWindowScore.Z04.interval_eq
#print axioms TrackWindowScore.Z04.conditional
end TrackWindowScore
