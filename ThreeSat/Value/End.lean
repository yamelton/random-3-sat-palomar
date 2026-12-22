module
public import ThreeSat.Value.Pay
import all ThreeSat.Value.Pay
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Value

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind
open ThreeSat.Cascade (Band)


variable {E : Experiment} {J : Process} {P : Prior.PriorTable}
    {G : Limit.Grid} {b : Band} {A B : Chart} {X : Slope.Sheet}
    {M : Densities} {α : ℝ}

def excess (A B : Chart) (b : Band) (E : Experiment) (ρ : ℝ≥0) :=
  Euclid.total b.r b.s (Midpoint.sampleGap A B E (target E b) ρ) +
    omitted' b - (2*(ρ:ℝ))*Packet.cost (C E) (C (target E b))

def MatrixBound (A B : Chart) (b : Band) (E : Experiment) (G : Limit.Grid) (ρ : ℝ≥0)
    (Q : Mat) :=
  2*(2*(ρ:ℝ))*Slope.energyQ b.r b.s Q (U A B (u E G)) ≤
    (1-b.ε)*normD E G ^ 2+b.θ*angleD E G ^ 2

def levelError (P : Prior.PriorTable) (G : Limit.Grid) (b : Band) :=
  Roll.shiftArr left right P G b.pol

theorem sufficient [J.data.Bounds] (h : Cascade.Config b) (a : Limit.Data E J P)
    (w : Limit.Good E G) (ha : Valid true A) (hb : Valid false B)
    (hr : b.r ≤ A.size) (hs : b.s ≤ B.size)
    (hi : Coordinate.H E.warning ∈ Icc b.low b.high)
    (hv : Roll.shiftTest left right (levelError P G b) = true)
    (hx : Slope.Accurate A B b.r b.s E (target E b) J.rate
      (Roll.image A B b.s (Roll.first (levelError P G b))) X)
    (hm : MatrixBound A B b E G J.rate (Slope.field X Slope.cq))
    (ht : (score left right P G b (Slope.sheet A B left.size right.size b.r b.s X)).hi * 10^9 ≤ -54 * Enclosure.D) :
    excess A B b E J.rate ≤ -54/10^9 := by
  obtain ⟨l,v,hd,he⟩ := paid_score h a w ha hr ht
  have hc := hx.sample (u_image w ha hb hr hs)
    (Roll.roll_cap ha hb hr hs a ((Cascade.bounded a.phase.rate).trans Cascade.max_le) hv)
  exact scalar_end (by positivity : 0 ≤ 2*(J.rate:ℝ)) h.pos hc
    (cost_bound w (target E b)) hd hm (angle_bound h a.cal a.prior hi G) he

theorem ends [J.data.Bounds] (a : Limit.Data E J P) (hg : Canonical M)
    (ha : Midpoint.Sound true A) (hb : Midpoint.Sound false B)
    (hc : Midpoint.covers A B b.r b.s b.omitted = true)
    (hρ : (J.rate:ℝ) = 3*α/2) (hα : Info.Balanced J α)
    (he : excess A B b E J.rate ≤ -54/10^9) :
    E.difference J.rate α ≤ -54/10^9 := by
  have hr := Cascade.bounded a.phase.rate
  have hs := safe_warning a.prior (hr.trans (by rw [Cascade.max_eq]; norm_num [Stability.β]))
  have hp := anchor_prior E b.pol
  have ht := Midpoint.grid hg ha hb hc a.cal (anchor_cal a.cal b.pol) hp.symm hs
  have hw := (abs_le.mp (Packet.cost_error a.cal (anchor_cal a.cal b.pol)
    a.prior (hp.trans a.prior))).2
  rw [Tint.identity (frame M) a.cal a.prior hρ hα b.pol]
  unfold excess target omitted' at he
  linarith only [he,ht,mul_le_mul_of_nonneg_left hw
    (show (0:ℝ) ≤ 2*(J.rate:ℝ) by positivity),hs.rate]

end ThreeSat.Value
