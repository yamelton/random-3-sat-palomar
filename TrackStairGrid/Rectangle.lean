module
public import TrackStairGrid.Grid
import all TrackStairGrid.Grid
@[expose] public section


/-! A constant prefix recovers the original rectangular integral theorem.
    A single out-of-range or odd prefix prevents the Boolean from passing. -/
open Finset MeasureTheory
open scoped NNReal

namespace TrackStairGrid

open ThreeSat ThreeSat.Radar ThreeSat.Midpoint ThreeSat.Packet
open ThreeSat.Info ThreeSat.Mesh ThreeSat.Analytic ThreeSat.Mellin ThreeSat.Spectrum

variable {A B : Chart} {i n q : ℕ} {m : ℕ → ℕ} {G : Densities} {k : ℤ}

theorem constant_covers (hc : Midpoint.covers A B n q k = true) :
    covers A B n (fun _ => q) k = true := by
  obtain ⟨hn,hq,he,hu⟩ := of_decide_eq_true hc
  rw [covers,decide_eq_true_eq]
  refine ⟨hn,?_,?_⟩
  · simp only [rangeAll,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    exact fun _ _ => ⟨hq,he⟩
  · rw [Radar.total_eq,← sum_mul,← mul_assoc]
    rw [subtotal,Radar.total_eq] at hu
    exact hu

theorem bad_prefix (hi : i < n) (h : B.size < m i ∨ m i % 2 ≠ 0) :
    covers A B n m k = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨hm,he⟩ := prefix_ok hc hi
  exact h.elim (not_lt_of_ge hm) (fun u => u he)

theorem constant_grid (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hc : Midpoint.covers A B n q k = true) {E F : Experiment} {r : ℝ≥0}
    (h : E.Calibrated) (d : F.Calibrated) (hp : E.prior = F.prior)
    (hs : Safe E.warning r) :
    (∫ z, liftAt E.warning F.warning r z ∂(frame G).law) ≤
      Euclid.total n q (sampleGap A B E F r) + (k:ℝ)/10^12 :=
  grid hg ha hb (constant_covers hc) h d hp hs

#print axioms TrackStairGrid.constant_grid
end TrackStairGrid
