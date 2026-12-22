module
public import TrackPower.PointData
import all TrackPower.PointData
public import TrackSlope.Compute
import all TrackSlope.Compute
public import TrackMidpoint.RearChecks
import all TrackMidpoint.RearChecks
@[expose] public section


/-! Independent row proofs and their assembly. A segment can be split at
any front index without changing the table used by the remaining proof. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint Cascade
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem certifyBand (b : Band) (F : Phase.Table) (base active : ℕ) (t : Inlet)
    (g : Evaluator) (c : Columns)
    (hc : BundleOK F c) (ht : TrackSlope.ValidRoofs b.gas base active)
    (hs : Nat.ble b.s 11200 = true)
    (he : t = inputTape c) (hp : Program 0 b.s g) : Prepared b F base active t g :=
  prepareBand b F base active t g c hc ⟨TrackSlope.tables,TrackSlope.fixed_eq,ht⟩
    (by rw [rear_size];exact Nat.le_of_ble_eq_true hs) he hp

def Span (b : Band) (F : Phase.Table) (x : ℕ → Bag) (i n : ℕ) :=
  ∀ k, i ≤ k → k < i+n → Each b F k (x k)

theorem oneRow (b : Band) (F : Phase.Table) (x : ℕ → Bag) (i : ℕ)
    (h : Each b F i (x i)) : Span b F x i 1 := by
  intro k hk hk'
  obtain rfl : k = i := by omega
  exact h

theorem moreRows (b : Band) (F : Phase.Table) (x : ℕ → Bag) (i n m : ℕ)
    (ha : Span b F x i n) (hb : Span b F x (i+n) m) : Span b F x i (n+m) := by
  intro k hl hu
  by_cases hk : k < i+n
  · exact ha k hl hk
  · exact hb k (by omega) (by omega)

end TrackPower.Window

