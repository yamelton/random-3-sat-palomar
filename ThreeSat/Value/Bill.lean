module
public import ThreeSat.Value.Height
import all ThreeSat.Value.Height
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


def omitted' (b : Band) := (b.omitted:ℝ)/10^12 + 16/10^9
def delta (b : Band) (X : Slope.Sheet) := Euclid.radius b.r b.s (Slope.field X Slope.cb)
def change (b : Band) (X : Slope.Sheet) (w : ℝ) :=
  w + 102/100*(Roll.Ed+delta b X)

def bill (b : Band) (β : ℝ) (X : Slope.Sheet) (l w c h : ℝ) :=
  Slope.side b.r b.s X Roll.Ed + omitted' b +
    β*(l + change b X w ^ 2/b.ε + extremes b h - c)

theorem precise_ok (x : ℤ) {d : ℤ} (h : 0 < (d:ℝ)) :
    Holds (precise x d) (lift x d) := Limit.lift_ok _ h

theorem scalar (x : ℤ) {k : ℕ} (h : 0 < k) :
    Holds (Box.rat x k) ((x:ℝ)/k) := by
  simpa only [Int.cast_natCast] using rat x (show (0:ℤ)<k by exact_mod_cast h)

theorem Ed_ok : Holds Ed Roll.Ed := by
  simpa only [Ed,Roll.Ed,Int.cast_ofNat,Int.cast_pow] using
    rat 11 (show (0:ℤ)<10^7 by decide)

theorem omitted_ok (b : Band) : Holds (omitted b) (omitted' b) := by
  have he := (rat b.omitted (show (0:ℤ)<10^12 by decide)).add
    (rat 16 (show (0:ℤ)<10^9 by decide))
  simpa only [omitted,omitted',Int.cast_ofNat,Int.cast_pow] using he

theorem radius_ok {d x : ℤ} {r s : ℕ} {Y : Mat} (h : 0 < (d:ℝ))
    (he : lift x (d^2) = Euclid.energy r s Y) :
    Holds (Prior.root (precise x (d^2))) (Euclid.radius r s Y) := by
  refine Prior.root_ok (Euclid.rad _ _ _).pos ?_
  rw [Euclid.rsq,← he]
  exact precise_ok _ (by rw [Int.cast_pow]; positivity)

theorem bill_ok {b : Band} (h : Cascade.Config b) {β : ℝ} (hr : Holds Phase.rateBox β)
    (X : Slope.Sheet) {t : Term} {c q l w : ℝ}
    (hc : Holds t.cost c) (hq : Holds t.height q)
    (hl : Holds t.linear l) (hw : Holds (Prior.root t.squared) w) :
    Holds (finish b (Slope.totals b.r b.s X) t) (bill b β X l w c q) := by
  have ha := radius_ok S_pos (Slope.exact_a b.r b.s X)
  have he := radius_ok Slope.Epos (Slope.exact_e b.r b.s X)
  have hd := radius_ok Slope.Bpos (Slope.exact_b b.r b.s X)
  have hv := precise_ok (Slope.totals b.r b.s X).v Slope.Vpos
  rw [Slope.exact_v] at hv
  have h₁ := Ed_ok.div (show (0:ℤ)<2 by decide)
  rw [Int.cast_ofNat] at h₁
  have h₂ := rat 102 (show (0:ℤ)<100 by decide)
  rw [Int.cast_ofNat,Int.cast_ofNat] at h₂
  have hx := (Ed_ok.mul (ha.add h₁)).add (hd.mul (he.add Ed_ok))
  have hg := hw.add (h₂.mul (Ed_ok.add hd))
  have hh := hr.mul (((hl.add ((hg.pow 2).quot (eps_ok b) h.denom)).add (both_ok b hq)).sub hc)
  unfold bill Slope.side
  rw [add_assoc (Euclid.total ..)]
  exact ((hv.add hx).add (omitted_ok b)).add hh

end ThreeSat.Value

