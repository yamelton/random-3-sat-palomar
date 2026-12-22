module
public import TrackPower.Actual
import all TrackPower.Actual
@[expose] public section


/-! A tally certificate keeps the positive and negative sums separate
until the final subtraction. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint Cascade Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def addSteps (n : ℕ) (g : ℕ → ℕ) := Nat.rec (motive:=fun _ => ℕ) 0 (fun k a => Nat.add a (g k)) n

theorem addSteps_eq (n : ℕ) (g : ℕ → ℕ) : (addSteps n g : ℤ) = ∑ i ∈ range n, (g i:ℤ) := by
  induction n with
  | zero => rw [sum_range_zero];rfl
  | succ n ih =>
    change ((addSteps n g + g n:ℕ):ℤ) = _
    rw [sum_range_succ,Int.natCast_add,ih]

theorem total_eq (n : ℕ) (g : ℕ → ℤ) : Radar.total n g = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp [Radar.total];rfl
  | succ n ih =>
    rw [Radar.total,Array.range_succ,Array.foldl_append,sum_range_succ,← ih]
    rfl

def countFields (n : ℕ) (x : ℕ → Bag) (vp vn a2 b2 e2 : ℕ) :=
  Nat.beq (addSteps n (fun i => (x i).vp)) vp &&
  Nat.beq (addSteps n (fun i => (x i).vn)) vn &&
  Nat.beq (addSteps n (fun i => (x i).a2)) a2 &&
  Nat.beq (addSteps n (fun i => (x i).b2)) b2 &&
  Nat.beq (addSteps n (fun i => (x i).e2)) e2

theorem Span.tally (b : Band) (F : Phase.Table) (x : ℕ → Bag) (vp vn a2 b2 e2 : ℕ)
    (h : Span b F x 0 b.r) (hn : countFields b.r x vp vn a2 b2 e2 = true) :
    TotalsOK (view b F).sum vp vn a2 b2 e2 := by
  simp only [countFields,Bool.and_eq_true,Nat.beq_eq] at hn
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hn
  rw [view_eq]
  simp only [TotalsOK,Slope.answer,Slope.tally,total_eq,addSteps_eq,← sum_sub_distrib,
    Slope.Totals.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> refine sum_congr rfl fun i hi => ?_
  all_goals
    have := h.total_row i (mem_range.mp hi)
    rw [peek _ (mem_range.mp hi),show (physical b F i).sum = _ from this]

end TrackPower.Window

