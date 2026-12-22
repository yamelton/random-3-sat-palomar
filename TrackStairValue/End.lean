module
public import TrackStairValue.Spec
import all TrackStairValue.Spec
public import TrackStairGrid.Grid
import all TrackStairGrid.Grid
public import ThreeSat.Value.End
import all ThreeSat.Value.End
@[expose] public section


/-! Extend each row by zero to use the original rectangular norm and
duality estimates. The inactive part contributes only nonnegative terms. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace TrackStairValue
open ThreeSat ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal
open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Mesh
open ThreeSat.Tint hiding Chart
open ThreeSat.Euclid (Cap)
set_option maxHeartbeats 420000
set_option maxRecDepth 8192


theorem extend {r s : ℕ} {m : ℕ → ℕ} (hw : ∀ i < r, m i ≤ s) (f : Mat) :
    TrackStairGrid.total r m f =
      Euclid.total r s (fun i j => if j < m i then f i j else 0) := by
  unfold TrackStairGrid.total Euclid.total
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = ∑ j ∈ range (m i), (if j < m i then f i j else 0) := by
      exact sum_congr rfl fun j hj => (if_pos (mem_range.mp hj)).symm
    _ = _ := sum_subset (range_mono (hw i (mem_range.mp hi))) fun j _ hj =>
      if_neg (fun ht => hj (mem_range.mpr ht))

theorem Accurate.sample {E H : Experiment} {ρ : ℝ≥0} {A B : Chart} {r s : ℕ}
    {m : ℕ → ℕ} {X : Slope.Sheet} {z : Mat} (h : Accurate A B r s m E H ρ z X)
    {u : Mat} {M : ℝ} (hc : Cap r s (U A B u) M)
    (hd : Cap r s (Roll.residue A B E H ρ z u) Roll.Ed) :
    TrackStairGrid.total r m (Midpoint.sampleGap A B E H ρ) ≤
      Slope.side r s X Roll.Ed +
      (2*(ρ:ℝ))*Euclid.dot left.size right.size (Slope.inverse A B r s X) u +
      ((2*(ρ:ℝ))^2/2)*Slope.energyQ r s (Slope.field X Slope.cq) (U A B u) +
      (2*(ρ:ℝ))*(Roll.Ed+Euclid.radius r s (Slope.field X Slope.cb))*M := by
  unfold Slope.inverse
  rw [extend h.width,← duality]
  apply Slope.estimate (by positivity) hc hd
  intro i hi j hj
  by_cases hm : j < m i
  · rw [if_pos hm]
    have he := h.active i hi j hm
    exact Slope.local_estimate he.dom (by positivity) he.nonneg
      (he.cost _ (by unfold Roll.residue; ring))
  · obtain ⟨q,_,he⟩ := h.inactive i hi j hj (le_of_not_gt hm)
    have hq := (h.price i hi j hj).1
    rw [Slope.field,he] at hq
    simp only [if_neg hm,Slope.field,he,Slope.ca,Slope.cb,Slope.cv,lift,
      Int.cast_zero,zero_div,zero_mul,mul_zero,add_zero,zero_add]
    positivity

#print axioms Accurate.sample

/-! Transfer the nonrectangular sample bound to the same score and
experiment difference as in the rectangular window argument. -/

open ThreeSat.Blind
open ThreeSat.Cascade (Band)
open ThreeSat.Value hiding excess sufficient ends

variable {E : Experiment} {J : Process} {P : Prior.PriorTable}
    {G : Limit.Grid} {b : Band} {m : ℕ → ℕ} {A B : Chart} {X : Slope.Sheet}
    {M : Densities} {α : ℝ}

def excess (A B : Chart) (b : Band) (m : ℕ → ℕ) (E : Experiment) (ρ : ℝ≥0) :=
  TrackStairGrid.total b.r m (Midpoint.sampleGap A B E (Value.target E b) ρ) +
    omitted' b - (2*(ρ:ℝ))*Packet.cost (C E) (C (Value.target E b))

theorem sufficient [J.data.Bounds] (h : Cascade.Config b) (a : Limit.Data E J P)
    (w : Limit.Good E G) (ha : Valid true A) (hb : Valid false B)
    (hr : b.r ≤ A.size) (hs : b.s ≤ B.size)
    (hi : Coordinate.H E.warning ∈ Icc b.low b.high)
    (hv : Roll.shiftTest left right (levelError P G b) = true)
    (hx : TrackStairValue.Accurate A B b.r b.s m E (Value.target E b) J.rate
      (Roll.image A B b.s (Roll.first (levelError P G b))) X)
    (hm : MatrixBound A B b E G J.rate (Slope.field X Slope.cq))
    (ht : (score left right P G b (Slope.sheet A B left.size right.size b.r b.s X)).hi *
      10^9 ≤ -54 * Enclosure.D) :
    excess A B b m E J.rate ≤ -54/10^9 := by
  obtain ⟨l,v,hd,he⟩ := paid_score h a w ha hr ht
  have hc := hx.sample (u_image w ha hb hr hs)
    (Roll.roll_cap ha hb hr hs a ((Cascade.bounded a.phase.rate).trans Cascade.max_le) hv)
  exact scalar_end (by positivity : 0 ≤ 2*(J.rate:ℝ)) h.pos hc
    (cost_bound w (Value.target E b)) hd hm (angle_bound h a.cal a.prior hi G) he

theorem ends [J.data.Bounds] (a : Limit.Data E J P) (hg : Canonical M)
    (ha : Midpoint.Sound true A) (hb : Midpoint.Sound false B)
    (hc : TrackStairGrid.covers A B b.r m b.omitted = true)
    (hρ : (J.rate:ℝ) = 3*α/2) (hα : Info.Balanced J α)
    (he : excess A B b m E J.rate ≤ -54/10^9) :
    E.difference J.rate α ≤ -54/10^9 := by
  have hr := Cascade.bounded a.phase.rate
  have hs := safe_warning a.prior (hr.trans (by rw [Cascade.max_eq]; norm_num [Stability.β]))
  have hp := anchor_prior E b.pol
  have ht := TrackStairGrid.grid hg ha hb hc a.cal (anchor_cal a.cal b.pol) hp.symm hs
  have hw := (abs_le.mp (Packet.cost_error a.cal (anchor_cal a.cal b.pol)
    a.prior (hp.trans a.prior))).2
  rw [Tint.identity (frame M) a.cal a.prior hρ hα b.pol]
  unfold excess Value.target omitted' at he
  linarith only [he,ht,mul_le_mul_of_nonneg_left hw
    (show (0:ℝ) ≤ 2*(J.rate:ℝ) by positivity),hs.rate]

#print axioms sufficient
#print axioms ends
end TrackStairValue

