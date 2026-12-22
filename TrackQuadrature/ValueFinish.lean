module
public import TrackQuadrature.ValueSum
import all TrackQuadrature.ValueSum
@[expose] public section


namespace TrackWindowScore
open ThreeSat Packet Enclosure Cascade TrackPower.Window
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

private def side (b : Band) (v : Box) :=
  Value.tilt b*v+(Value.angle b*squareBox v).div 4

private def sides (b : Band) (x : Box) :=
  Value.larger (side b (Box.rat b.h0 Limit.span-Value.Hd-x))
    (side b (Box.rat b.h1 Limit.span+Value.Hd-x))

def finish (b : Band) (q : Slope.Totals) (t : Value.Term) :=
  let a := Prior.root (Value.precise q.a (Radar.S^2))
  let e := Prior.root (Value.precise q.e (Slope.E0^2))
  let delta := Prior.root (Value.precise q.b (Slope.B0^2))
  let value := Value.precise q.v Slope.V0
  let extra := Value.Ed*(a+Value.Ed.div 2)+delta*(e+Value.Ed)
  let g := Prior.root t.squared + Box.rat 102 100 * (Value.Ed+delta)
  value + extra + Value.omitted b + Phase.rateBox *
    (t.linear + (squareBox g).quot (Value.eps b) + sides b t.height - t.cost)

theorem finish_eq (b : Band) (q : Slope.Totals) (t : Value.Term) :
    finish b q t=Value.finish b q t := by
  simp only [finish,Value.finish,Value.both,Value.one,sides,side,pow_two]

def test (b : Band) (vp vn a2 b2 e2 : ℕ) (rs : List Answer) :=
  let q : Slope.Totals := ⟨(vp:ℤ)-vn,a2,b2,e2⟩
  let t := (rs.foldl Answer.add Answer.zero).val
  decide ((finish b q t).hi * 10^9 ≤ -54*D)

theorem accepted (b : Band) {G : Limit.Grid} {z : Slope.Result}
    {x v g u : Mat} (hg : GridOK G x v g) (hy : DualOK z.dual u)
    {vp vn a2 b2 e2 : ℕ} (ht : TotalsOK z.sum vp vn a2 b2 e2)
    {rs : List Answer} (h : Table b x v g u rs) (passes : test b vp vn a2 b2 e2 rs=true) :
    decide ((Value.score left right ThreeSat.Window.Seed.initial G b z).hi * 10^9 ≤ -54*D)=true := by
  unfold TotalsOK at ht
  rw [Value.score,summary b hg hy h,ht,←finish_eq]
  exact passes

#print axioms TrackWindowScore.accepted
end TrackWindowScore
