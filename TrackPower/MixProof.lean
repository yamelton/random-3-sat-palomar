module
public import TrackPower.PointData
import all TrackPower.PointData
public import TrackSlope.Dual
import all TrackSlope.Dual
public import TrackMidpoint.RearColumns
import all TrackMidpoint.RearColumns
@[expose] public section


/-! Combining the packed sums. The final division for each output uses
the sum of the actual column prefix and the exact sum of row coefficients. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability Cascade
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def removeAt (s : ℕ) (x : Bag) (j : ℕ) (b : Bool) (y : ℕ) :=
  TrackSlope.Dual.unbias s (x.word b) x.atot y j

noncomputable def decoded (s : ℕ) (u : ℕ → Bag) (i j : ℕ) (b : Bool) :=
  removeAt s (u i) j b (((rearColumns j).get b).take s).total

noncomputable def mixed (s : ℕ) (u : ℕ → Bag) (r j : ℕ) (v : Duet) :=
  tapeOK (Tape.make (fun i => decoded s u i j false) 12 0 r) v.1 &&
  tapeOK (Tape.make (fun i => decoded s u i j true) 12 0 r) v.2

def Mixed (s : ℕ) (u : ℕ → Bag) (r j : ℕ) (v : Duet) := mixed s u r j v = true

theorem mix_table (s : ℕ) (u : ℕ → Bag) (r : ℕ) (t : ℕ → Duet)
    (h : Index.Segment (Mixed s u r) 0 91 t) : MixOK r (decoded s u) t := by
  intro j hj
  have he := Bool.and_eq_true_iff.mp (show mixed s u r j (t j) = true from Index.atIndex h j hj)
  exact ⟨tapeOK_eq he.1,tapeOK_eq he.2⟩

theorem unbias {s : ℕ} {x : Bag} {f : ℕ → Slope.Cell}
    (hv : Bag.Valid rearData f 0 s x) (hb : x.bad = 0)
    (hs : s ≤ rearData.size) (hu : s ≤ 11200)
    (j : ℕ) (hj : j < 91) (b : Bool) :
    let d := Roll.transposeRow 91 (tab s (fun l => (f l).a)) (Roll.transpose rearData s 91)
    (removeAt s x j b (((rearColumns j).get b).take s).total).val =
      Linear.val (if b then d.2 else d.1) j := by
  obtain ⟨_,ha⟩ := hv.acc
  have h (l : ℕ) (hl : l < s) : -(2^50) ≤ (f l).a ∧ (f l).a ≤ 2^50 := by
    simpa only [Nat.zero_add] using ((ha hb).bound l hl).2.2
  exact TrackSlope.Dual.unbias_eq (f:=f) rear_columns hs hu hj b h
    (hv.read hb hu b j hj) (hv.total hb)

end TrackPower.Window
