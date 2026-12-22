module
public import TrackPower.MixProof
import all TrackPower.MixProof
public import TrackPower.Rule
import all TrackPower.Rule
public import TrackMidpoint.FrontChecks
import all TrackMidpoint.FrontChecks
@[expose] public section


/-! Interpretation of the row certificates in terms of the exact
arrays used by Window.analyse. In particular the index order agrees
with the two transposes, including on the band boundaries. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint Cascade Finset
open TrackSlope (Acc)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def physical (b : Band) (F : Phase.Table) (k : ℕ) :=
  Slope.group 91 b.s (arr b.s (value b F k)) (Roll.transpose rearData b.s 91)

theorem view_eq (b : Band) (F : Phase.Table) :
    view b F = Slope.answer frontData 166 91 b.r (arr b.r (physical b F)) := by
  rw [view,ThreeSat.Window.analyse,ThreeSat.Window.rows,lengths.1,lengths.2]
  rfl

theorem Bag.Valid.arr {A : Chart} {f : ℕ → Slope.Cell} {n : ℕ} {x : Bag}
    (h : Bag.Valid A f 0 n x) : Bag.Valid A (Radar.get (Radar.arr n f)) 0 n x := by
  obtain ⟨w,hw⟩ := h.acc
  refine ⟨⟨w,hw.arr⟩,?_⟩
  intro hz b
  have he : Bag.sumAt A (Radar.get (Radar.arr n f)) 0 n b = Bag.sumAt A f 0 n b := by
    funext j
    apply sum_congr rfl
    intro l hl
    simp only [Acc.alpha,Nat.zero_add,peek _ (mem_range.mp hl)]
  rw [he]
  exact h.packed hz b

namespace Span
variable {b : Band} {F : Phase.Table} {x : ℕ → Bag}

theorem at_row (h : Span b F x 0 b.r) {k : ℕ} (hk : k < b.r) :
    Each b F k (x k) := h k (Nat.zero_le _) (by simpa)

theorem prices (h : Span b F x 0 b.r) :
    PricesOK (view b F).prices b.r b.s (fun i j => Dense.digit 32 (x i).q j) := by
  intro i hi j hj
  rw [view_eq,Slope.answer,peek _ hi,peek _ hi]
  obtain ⟨hv,hb⟩ := h.at_row hi
  obtain ⟨_,ha⟩ := hv.acc
  exact ha.arr.group_prices hb 91 _ j hj

theorem total_row (h : Span b F x 0 b.r) (i : ℕ) (hi : i < b.r) :
    TotalsOK (physical b F i).sum (x i).vp (x i).vn (x i).a2 (x i).b2 (x i).e2 := by
  obtain ⟨hv,hb⟩ := h.at_row hi
  obtain ⟨_,ha⟩ := hv.acc
  exact ha.arr.group_totals hb 91 _

theorem lines (h : Span b F x 0 b.r) (hs : b.s ≤ 11200) :
    DualLines (fun i => (Radar.get (arr b.r (physical b F)) i).dual)
      b.r (decoded b.s x) := by
  intro i hi j hj z
  have he : b.s ≤ rearData.size := by rw [rear_size];exact hs
  obtain ⟨hv,hb⟩ := h.at_row hi
  have hu := unbias hv.arr hb he hs j hj z
  dsimp only [Both]
  rw [peek _ hi]
  cases z <;> exact hu

theorem finish {C : ℕ → Cols.Pair} {t : ℕ → Duet} {z : Mat}
    (h : Span b F x 0 b.r) (hc : Cols.Correct 166 frontData C)
    (hr : 0 < b.r) (hu : b.r ≤ 2600) (hs : b.s ≤ 11200)
    (ht : MixOK b.r (decoded b.s x) t) (hz : FinalOK C b.r t z) : DualOK (view b F).dual z := by
  rw [view_eq]
  have ha : b.r ≤ frontData.size := by rw [front_size];omega
  exact dual_ok hc hr hu ha (h.lines hs) ht hz

end Span
end TrackPower.Window

