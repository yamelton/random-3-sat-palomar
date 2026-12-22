module
public import TrackStairGrid.Decoded
import all TrackStairGrid.Decoded
public import TrackStair.Proof
import all TrackStair.Proof
@[expose] public section


/-! A prefix certificate counts the nonzero addends and the two transpose
products in its row. Padding the rest of the row with zero coefficients
does not change either quantity, even when the padding prices are positive. -/
namespace TrackStair
open ThreeSat Packet Radar Linear Cascade TrackPower TrackPower.Window TrackMidpoint TrackBatch TrackStability Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option Elab.async false

variable {b : Band} {F : Phase.Table} {m : Widths} {q : Words} {x : ℕ → Bag}

theorem field (b : Band) (F : Phase.Table) (m : Widths) (q : Words) (i : ℕ)
    (hs : m i ≤ b.s) (f : Slope.Cell → ℤ) (hf : ∀ j, f (pad q i j) = 0) :
    Radar.total b.s (fun j => f (Radar.get (data b F m q i) j)) =
      Radar.total (m i) (fun j => f (value b F i j)) := by
  rw [TrackPower.Window.total_eq,TrackPower.Window.total_eq]
  symm
  apply shrink hs
  intro j hj
  rw [data_eq _ _ _ _ _ _ hj,cell]
  split
  · rfl
  · exact hf _

theorem Span.total_row (h : Span b F m q x 0 b.r) (i : ℕ) (hi : i < b.r) :
    TotalsOK (physical b F m q i).sum (x i).vp (x i).vn (x i).a2 (x i).b2 (x i).e2 := by
  obtain ⟨hv,hb,hs,_⟩ := h.at_row hi
  obtain ⟨_,ha⟩ := hv.acc
  have he : (physical b F m q i).sum =
      Slope.tally (m i) (fun j => Slope.addend (value b F i j)) := by
    simp only [physical,Slope.group,Slope.tally,Slope.addend,Slope.Totals.mk.injEq]
    exact ⟨field b F m q i hs Slope.Cell.v (fun _ => rfl),
      field b F m q i hs (fun y => y.a^2) (fun _ => by simp [pad]),
      field b F m q i hs (fun y => y.b^2) (fun _ => by simp [pad]),
      field b F m q i hs (fun y => y.e^2) (fun _ => by simp [pad])⟩
  rw [he]
  exact ha.totals hb

theorem Span.tally (b : Band) (F : Phase.Table) (m : Widths) (q : Words)
    (x : ℕ → Bag) (vp vn a2 b2 e2 : ℕ) (h : Span b F m q x 0 b.r)
    (hn : countFields b.r x vp vn a2 b2 e2 = true) :
    TotalsOK (result b F m q).sum vp vn a2 b2 e2 := by
  simp only [countFields,Bool.and_eq_true,Nat.beq_eq] at hn
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hn
  rw [result_eq]
  simp only [TotalsOK,Slope.answer,Slope.tally,TrackPower.Window.total_eq,addSteps_eq,
    ← sum_sub_distrib,Slope.Totals.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> refine sum_congr rfl fun i hi => ?_
  all_goals
    have := h.total_row i (mem_range.mp hi)
    rw [peek _ (mem_range.mp hi),show (physical b F m q i).sum = _ from this]

theorem Span.lines (h : Span b F m q x 0 b.r) (hs : b.s ≤ 11200) :
    DualLines (fun i => (Radar.get (arr b.r (physical b F m q)) i).dual)
      b.r (decoded m x) := by
  intro i hi j hj z
  obtain ⟨hv,hb,hm,_⟩ := h.at_row hi
  have he : m i ≤ rearData.size := by rw [rear_size]; exact hm.trans hs
  have hu := unbias hv hb he (hm.trans hs) j hj z
  have h₁ := TrackSlope.Dual.transpose_eq rearData 91 (m i) j (value b F i) z hj
  have h₂ := TrackSlope.Dual.transpose_eq rearData 91 b.s j (Radar.get (data b F m q i)) z hj
  have hw :
      (∑ l ∈ range (m i), (value b F i l).a * Linear.val (coord (beam rearData l) z) j) =
      (∑ l ∈ range b.s, (Radar.get (data b F m q i) l).a *
        Linear.val (coord (beam rearData l) z) j) := by
    apply shrink hm
    intro l hl
    rw [data_eq _ _ _ _ _ _ hl,cell]
    split <;> simp [pad]
  dsimp only at hu h₁ h₂
  rw [h₁,hw,← h₂] at hu
  dsimp only [Both]
  rw [peek _ hi]
  cases z <;> exact hu

theorem dualOK (b : Band) (F : Phase.Table) (m : Widths) (q : Words)
    (x : ℕ → Bag) (t : ℕ → Duet) (z : Mat) (h : Span b F m q x 0 b.r)
    (hd : (Nat.ble 1 b.r && Nat.ble b.r 2600 && Nat.ble b.s 11200) = true)
    (ht : MixOK b.r (decoded m x) t) (hz : FinalOK frontColumns b.r t z) :
    DualOK (result b F m q).dual z := by
  simp only [Bool.and_eq_true,Nat.ble_eq] at hd
  rw [result_eq]
  have ha : b.r ≤ frontData.size := by rw [front_size]; omega
  exact dual_ok front_columns hd.1.1 hd.1.2 ha (h.lines hd.2) ht hz

#print axioms TrackStair.Span.tally
#print axioms TrackStair.dualOK
end TrackStair
