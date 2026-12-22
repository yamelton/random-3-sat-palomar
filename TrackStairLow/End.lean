module
public import TrackStairLow.Forms
import all TrackStairLow.Forms
public import TrackStairLow.Sample
import all TrackStairLow.Sample
public import TrackStairValue.End
import all TrackStairValue.End
public import ThreeSat.Windows.Certificate
import all ThreeSat.Windows.Certificate
@[expose] public section


/-! A window proof from a masked linear score and the full rectangular
price bound. Omitted samples are paid for by the staircase coverage. -/
namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackStair Enclosure
open TrackPower.Window (PricesOK grid shifts Words)
open ThreeSat.Info ThreeSat.Tree ThreeSat.Coordinate ThreeSat.Tint
open scoped NNReal
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable (b : Band) (X : Limit.Inputs) (m : Widths) (q : Words)
    (he : ThreeSat.Window.early left right frontData rearData b
      (grid b X) (shifts (grid b X) b) = true)
    (hw : ∀ i < b.r, m i ≤ b.s)
    (hc : TrackStairGrid.covers frontData rearData b.r m b.omitted = true)
    (hp : PricesOK (result b (shifts (grid b X) b) m q).prices b.r b.s (quoted q))
    (hv : decide ((Value.score left right ThreeSat.Window.Seed.initial (grid b X) b
      (result b (shifts (grid b X) b) m q)).hi * 10^9 ≤ -54*D) = true)
    (ht : Verified b X q)
include he hw hc hp hv ht

theorem proved_of_sound (ha : Midpoint.Sound true frontData)
    (hb : Midpoint.Sound false rearData) : ThreeSat.Window.Proved b.h0 b.h1 := by
  intro E J α context hi
  letI : J.data.Bounds := context.bounds
  obtain ⟨M,hm⟩ := context.canonical
  have a := context.data
  have he' := he
  simp only [ThreeSat.Window.early,Bool.and_eq_true] at he'
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := he'
  have config' := Cascade.config h₁
  obtain ⟨hr,hu,_⟩ := of_decide_eq_true h₂
  have hβ := Cascade.bounded a.phase.rate
  have hg := a.good hi.1 X h₃
  have hh := a.gas h₄ hi.2
  have hq : TrackStair.Bounded b q := fun i hi j hj => (hp i hi j hj).2
  have hx := TrackStairLow.restrict (b:=b) hw hq
    (Slope.sample_ok ha.valid hb.valid hr hu context.table a.cal
      (hβ.trans Cascade.max_le) hh b.pol b.zone (shifts (grid b X) b))
  have hm' := Cascade.matrix_bound ha.valid hb.valid hr hu config' hg (ht hp) hx.price hβ
  exact TrackStairValue.ends a hm ha hb hc context.rate context.balanced
    (TrackStairValue.sufficient config' a hg ha.valid hb.valid hr hu hi h₅ hx hm'
      (of_decide_eq_true hv))

#print axioms proved_of_sound

/-- The selected charts are the original midpoint arrays. The final
dependency conversion supplies their audited soundness proofs. -/
theorem proved : ThreeSat.Window.Proved b.h0 b.h1 :=
  proved_of_sound b X m q he hw hc hp hv ht Midpoint.front_sound Midpoint.rear_sound

end TrackStairLow
