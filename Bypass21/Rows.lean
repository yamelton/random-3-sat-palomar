module
public import TrackMidpoint.Move21
import all TrackMidpoint.Move21
public import TrackBatch.WeightBands
import all TrackBatch.WeightBands
public import TrackBatch.TallAssembly
import all TrackBatch.TallAssembly
@[expose] public section


/-! Exact 96-bit price rows for the larger displacement. The product
and transposition programs use the same representation as before. -/
namespace Bypass21.Rows
open ThreeSat ThreeSat.Discount ThreeSat.Phase TrackBatch TrackBatch.Radix
open TrackBatch.WeightRows (Caps priceN checkBand stripes_stored cut_bound price_eq bound)
open Finset
set_option maxHeartbeats 90000
set_option maxRecDepth 8192

def row (f : Caps) (i j : Nat) : Int :=
  priceN f (Bypass21.move (coord i)).toNat i j

def RowSpec (f : Caps) (i : Nat) (z : Data) : Prop :=
  0 ≤ Bypass21.move (coord i) ∧ Represents false 96 G 0 bound z (row f i)

theorem band_ok (f : Caps) (v i : Nat) (z : Data) (hv : Bypass21.move (coord i) = v)
    (ok : checkBand f v i z = true) : RowSpec f i z := by
  refine ⟨by rw [hv]; exact Int.ofNat_zero_le _, priceN f v i, ?_, ?_⟩
  · have he : WeightRows.stored f v i = packed false 96 G (priceN f v i) := by
      rw [WeightRows.stored,chunks_eq _ _ _ _ _ _ (by decide : G < 2^12)]
      simp only [Nat.zero_add]
    simp only [checkBand,stripes_stored,he,Bool.and_eq_true,Nat.beq_eq] at ok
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
    row f i j = price T Bypass21.moves i j := by
  have he : lookup Bypass21.moves i = Bypass21.move (coord i) :=
    arr_get (fun j => Bypass21.move (coord j)) hi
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

open TrackBatch.Weighted (digit Output bias cap)

def amount (f : Caps) (b c : Bool) (m n i : Nat) :=
  ∑ j ∈ range G, row f i j * Slices.centered false b c m n j

def weighted (f : Caps) (b c : Bool) (m n i : Nat) :=
  amount f b c m n i / Discount.unit

private theorem abs_bound {b c : Bool} {m n : Nat} {y : Data}
    (hy : Slices.Side false b c m n y) (f : Caps) (i : Nat) :
    |amount f b c m n i| ≤ 18446744073709551616 := by
  have he : (bound:Int) * (2*Batch.S) = 18446744073709551616 := by decide +kernel
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy.norm (Int.ofNat_zero_le _))
  rw [mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (row_bound _ _ _) (abs_nonneg _)

private theorem round_eq {u v : Nat} {t : Int} (he : (u:Int) - v = t)
    (ht : |t| ≤ 18446744073709551616) :
    (u+bias*65536-v)/65536 ≤ cap ∧
    ((((u+bias*65536-v)/65536:Nat):Int)) = t/Discount.unit + bias := by
  have hb : bias = 2251799813685248 := by decide +kernel
  have hc : cap = 4503599627370496 := by decide +kernel
  have hu : Discount.unit = 65536 := by decide +kernel
  rw [abs_le] at ht
  rw [hu]
  omega

theorem digit_ok {f : Caps} {X : Nat → Data} (hX : Matches f X)
    {b c : Bool} {m n : Nat} {y : Data} (hy : Slices.Side false b c m n y)
    (i : Nat) (hi : i < G) :
    digit X y i ≤ cap ∧ (digit X y i:Int) = weighted f b c m n i + bias := by
  have hw : G*G*(bound*Slices.cap) < base 96 := by decide +kernel
  have hb : Represents true 96 G Slices.bias Slices.cap y
      (Slices.centered false b c m n) := hy.data
  have he := inner_eq (by decide +kernel : 0 < G) hw (hX i hi).2 hb
  change (((raw 96 G (X i).word y.word + G*(0*Slices.bias) : Nat):Int) -
    ((0*y.total + Slices.bias * (X i).total:Nat):Int)) = amount f b c m n i at he
  rw [Nat.zero_mul,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at he
  have hd : digit X y i =
      (raw 96 G (X i).word y.word + bias*65536 - Slices.bias*(X i).total)/65536 := by
    change (_ >>> 16 : Nat) = _
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  rw [hd]
  exact round_eq he (abs_bound hy f i)

theorem output_data {f : Caps} {X : Nat → Data} (hX : Matches f X)
    {b c : Bool} {m n : Nat} {y z : Data} (hy : Slices.Side false b c m n y)
    (hz : Output X y z) :
    Represents true 128 G bias cap z (weighted f b c m n) :=
  ⟨digit X y,hz,digit_ok hX hy⟩

#print axioms output_data
end Bypass21.Rows
