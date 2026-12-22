module
public import TrackStairLow.End
import all TrackStairLow.End
public import TrackMidpoint.Coverage
import all TrackMidpoint.Coverage
public import TrackSharpFront.Table
import all TrackSharpFront.Table
public import TrackSharpValue.Bound
import all TrackSharpValue.Bound
public import TrackSharpValue.End
import all TrackSharpValue.End
public import TrackSharpSum.Grid
import all TrackSharpSum.Grid
public import TrackSharpPos.Roof
import all TrackSharpPos.Roof
@[expose] public section


/-! The retained matrix remains the full, nonnegative quadratic
majorant. The omitted mesh entries are charged using the sharp bound
for the relevant anchor on the whole closed interval. -/
namespace TrackStairLow
open ThreeSat Packet Radar Cascade TrackStair Enclosure
open TrackPower.Window (PricesOK grid shifts Words)
open ThreeSat.Info ThreeSat.Tree ThreeSat.Coordinate ThreeSat.Tint
open scoped NNReal
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def endpoint (b : Band) : ℕ := if b.pol then b.h1.toNat else (Limit.loss b.h0).toNat

private theorem lifted (h : ℤ) : Limit.atH h ≤ (h.toNat:ℝ) / 10^8 := by
  rw [Limit.atH_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat h) (by norm_num)

theorem control_bound {E : Experiment} {b : Band}
    (hm : Coordinate.mass E.warning ≤ 2547/10^4)
    (hc : Curvature.Prior E)
    (hs : Curvature.shortfall E.warning ≤ Limit.atH (Limit.loss b.h0))
    (hi : Coordinate.H E.warning ≤ Limit.atH b.h1) :
    TrackSharpValue.Control E b.pol ((endpoint b:ℝ)/10^8) := by
  unfold TrackSharpValue.Control endpoint
  split
  · exact ⟨hm,hi.trans (lifted _)⟩
  exact ⟨hc,hs.trans (lifted _)⟩

/-- This application uses the inherited estimates for the numerical
prior. Their dependencies are converted in the final assembly. -/
theorem control {E : Experiment} {J : Process} {α : ℝ} {b : Band}
    (c : ThreeSat.Window.Context E J α)
    (hi : Coordinate.H E.warning ∈ Set.Icc (Limit.atH b.h0) (Limit.atH b.h1)) :
    TrackSharpValue.Control E b.pol ((endpoint b:ℝ)/10^8) := by
  have a := c.data
  refine control_bound (Prior.mass_limit a.prior a.table a.paid) a.caps ?_ hi.2
  rw [Limit.loss_eq]
  exact a.loss hi.1

variable (b : Band) (X : Limit.Inputs) (m : Widths) (q : Words)
    (he : ThreeSat.Window.early left right frontData rearData b
      (grid b X) (shifts (grid b X) b) = true)
    (hw : ∀ i < b.r, m i ≤ b.s)
    (hp : PricesOK (result b (shifts (grid b X) b) m q).prices b.r b.s (quoted q))
    (hv : decide ((Value.score left right ThreeSat.Window.Seed.initial (grid b X) b
      (result b (shifts (grid b X) b) m q)).hi * 10^9 ≤ -54*D) = true)
    (ht : Verified b X q)
    {R0 R1 : ℕ → ℤ}
    (hR : TrackSharpSum.RearTable rearData TrackSharpSum.V R0 R1)
    (hc : TrackSharpSum.Budget b.r m b.omitted (TrackSharpFront.f0 b.pol (endpoint b))
      (TrackSharpFront.f1 b.pol (endpoint b)) R0 R1)
include he hw hp hv ht hR hc

theorem sharp_of_sound (ha : Midpoint.Sound true frontData)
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
  have hs := Analytic.safe_warning a.prior (hβ.trans (by rw [Cascade.max_eq]; norm_num [Stability.β]))
  have hmode (j : ℕ) (hj : j < 11200) : (beam rearData j).key.1 ≤ 40 :=
    (Radar.fits_ok (Radar.fit hb.valid.shape (by rw [TrackMidpoint.rear_size]; exact hj))).1
  have hroof := TrackSharpPos.roof (E:=E) context.table hs.rate
  have hpoint := TrackSharpValue.pointwise (A:=frontData) (B:=rearData) (n:=3400)
    a.cal hs hroof hmode (control (b:=b) context hi)
  have hgrid := TrackSharpSum.grid hm ha hb TrackMidpoint.coversWidest a.cal
    (anchor_cal a.cal b.pol) (anchor_prior E b.pol).symm hs
    (TrackSharpFront.table b.pol (endpoint b)) hR TrackSharpSum.V_nonneg hc hpoint
  exact TrackSharpValue.ends a hm hgrid context.rate context.balanced
    (TrackStairValue.sufficient config' a hg ha.valid hb.valid hr hu hi h₅ hx hm'
      (of_decide_eq_true hv))

#print axioms control_bound
#print axioms control
#print axioms sharp_of_sound

/-- Apply the audited midpoint soundness results at final assembly. -/
theorem sharp : ThreeSat.Window.Proved b.h0 b.h1 :=
  sharp_of_sound b X m q he hw hp hv ht hR hc Midpoint.front_sound Midpoint.rear_sound

end TrackStairLow
