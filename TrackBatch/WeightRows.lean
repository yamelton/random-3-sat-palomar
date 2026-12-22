module
public import TrackBatch.WeightPrice
import all TrackBatch.WeightPrice
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! Row certificates for the price matrix, parameterized by a table
of cap numerals. Each row uses its exact displacement bound. -/
namespace TrackBatch.WeightRows
open ThreeSat ThreeSat.Discount ThreeSat.Phase Radix
set_option maxHeartbeats 20000
set_option Elab.async false
set_option maxRecDepth 8192

def row (f : Caps) (i j : Nat) : Int :=
  priceN f (move (coord i)).toNat i j

def RowSpec (f : Caps) (i : Nat) (z : Data) : Prop :=
  0 ≤ move (coord i) ∧ Represents false 96 G 0 bound z (row f i)

def stored (f : Caps) (v i : Nat) := chunks false 96 (priceN f v i) 12 G 0

def checkRow (f : Caps) (v i : Nat) (z : Data) :=
  let w := stored f v i
  Nat.beq z.word w.word && Nat.beq z.total w.total

theorem row_ok (f : Caps) (v i : Nat) (z : Data) (hv : move (coord i) = v)
    (ok : checkRow f v i z = true) : RowSpec f i z := by
  refine ⟨by rw [hv]; exact Int.ofNat_zero_le _, priceN f v i, ?_, ?_⟩
  · have he : stored f v i = packed false 96 G (priceN f v i) := by
      rw [stored,chunks_eq _ _ _ _ _ _ (by decide : G < 2^12)]
      simp only [Nat.zero_add]
    simp only [checkRow,he,Bool.and_eq_true,Nat.beq_eq] at ok
    rcases z with ⟨u,t⟩
    exact congrArg₂ Data.mk ok.1 ok.2
  · intro j _
    rw [row,hv,Int.toNat_natCast, Nat.cast_zero, add_zero]
    exact ⟨cut_bound _,rfl⟩

private theorem arr_get {α : Type} [Inhabited α] {i n : Nat} (f : Nat → α)
    (hi : i < n) : lookup (arr n f) i = f i := by
  simp [lookup,arr,Array.getD,hi]

theorem price_correct {f : Caps} {T : ExpGrid} (hc : ∀ j k, read T j k = (f j k:Int))
    {i : Nat} {z : Data} (hi : i < G) (h : RowSpec f i z) (j : Nat) :
    row f i j = price T moves i j := by
  have he : lookup moves i = move (coord i) :=
    arr_get (fun j => move (coord j)) hi
  exact price_eq hc (he.trans (Int.toNat_of_nonneg h.1).symm) j

def Matches (f : Caps) (X : Nat → Data) :=
  ∀ i < G, RowSpec f i (X i)

theorem matches_of_segment {f : Caps} {X : Nat → Data}
    (h : Index.Segment (RowSpec f) 0 G X) : Matches f X :=
  fun i hi => Index.atIndex h i hi

theorem row_bound (f : Caps) (i j : Nat) : |row f i j| ≤ bound := by
  unfold row
  rw [abs_of_nonneg (Int.ofNat_zero_le _)]
  exact Int.ofNat_le.mpr (cut_bound _)

end TrackBatch.WeightRows
