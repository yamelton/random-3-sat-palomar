module
public import TrackBatch.Tall
import all TrackBatch.Tall
public import TrackBatch.WeightedGenerator
import all TrackBatch.WeightedGenerator
@[expose] public section


/-! Individual column checks are linked before evaluating any of the
matrix-vector products. Both storage strategies export the same proof
of the exact signed entries. -/
namespace TrackBatch.Tall
open ThreeSat ThreeSat.Discount Finset Radix Lanes Weighted

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

noncomputable def Column (xs : List Data) (i z : Nat) := column xs i = z

def contents (cols : Nat → Nat) := (List.range G).map fun j => (mirror j,cols j)

theorem certified (X : Matrix) (M : Tape) (t : Nat) (xs : List Data) (cols : Nat → Nat)
    (hr : xs = rows X) (hc : Index.Segment (Column xs) 0 G cols)
    (ht : M = contents cols) (hn : totals xs = t) : Transposed X M t := by
  subst xs M t
  constructor
  · unfold contents tape
    apply List.map_congr_left
    intro j hj
    exact congrArg (fun z => (mirror j,z)) (show column (rows X) j = cols j from
      Index.atIndex hc j (List.mem_range.mp hj)).symm
  · rfl

theorem checked (X : Matrix) (M : Tape) (t : Nat) (u : WeightRows.Caps)
    (b c : Bool) (Y : Nat → Nat → Data) (m n : Nat) (z : Data)
    (hx : Index.Segment (WeightRows.RowSpec u) 0 G X) (h : Transposed X M t)
    (hy : Index.Segment (fun k => Index.Segment (Slices.Side false b c k) 0 22) 0 22 Y)
    (hm : Nat.ble m 21 = true) (hn : Nat.ble n 21 = true)
    (hc : test M t (Y m n) z = true) : Generation.Pair X Y m n z := by
  have h₁ : m < 22 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hm)
  have h₂ : n < 22 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hn)
  exact output (WeightRows.matches_of_segment hx) h (Index.atIndex (Index.atIndex hy m h₁) n h₂) hc

#print axioms TrackBatch.Tall.checked
end TrackBatch.Tall
