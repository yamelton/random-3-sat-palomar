module
public import TrackBatch.WeightRows
import all TrackBatch.WeightRows
public import TrackBatch.SliceCheck
import all TrackBatch.SliceCheck
@[expose] public section


/-! Exact multiplication of a packed small-side vector by the packed
price matrix. The existing l¹ certificate bounds every output digit,
including the offset before the signed division. -/
namespace TrackBatch.Weighted
open ThreeSat ThreeSat.Batch ThreeSat.Discount Finset Radix
open WeightRows

set_option maxHeartbeats 250000

def bias : Nat := 2^51
def cap : Nat := 2^52

def amount (f : Caps) (b c : Bool) (m n i : Nat) :=
  ∑ j ∈ range G, row f i j * Slices.centered false b c m n j

def weighted (f : Caps) (b c : Bool) (m n i : Nat) :=
  amount f b c m n i / Discount.unit

def digit (X : Nat → Data) (y : Data) (i : Nat) :=
  let v := X i
  Nat.shiftRight
    (Nat.sub (Nat.add (raw 96 G v.word y.word) (Nat.mul bias 65536))
      (Nat.mul Slices.bias v.total)) 16

def stored (X : Nat → Data) (y : Data) :=
  chunks true 128 (digit X y) 12 G 0

def check (X : Nat → Data) (y z : Data) :=
  let d := stored X y
  Nat.beq z.word d.word && Nat.beq z.total d.total

def Output (X : Nat → Data) (y z : Data) :=
  z = packed true 128 G (digit X y)

private theorem data_ext {u v : Data} (h : u.word = v.word ∧ u.total = v.total) : u = v := by
  rcases u with ⟨_,_⟩
  rcases v with ⟨_,_⟩
  exact congrArg₂ Data.mk h.1 h.2

theorem output_ok (X : Nat → Data) (y z : Data) (h : check X y z = true) :
    Output X y z := by
  have he : stored X y = packed true 128 G (digit X y) := by
    rw [stored,chunks_eq _ _ _ _ _ _ (by decide : G < 2^12)]
    simp only [Nat.zero_add]
  simp only [check,he,Bool.and_eq_true,Nat.beq_eq] at h
  exact data_ext h

private theorem abs_bound {b c : Bool} {m n : Nat} {y : Data}
    (hy : Slices.Side false b c m n y) (f : Caps) (i : Nat) :
    |amount f b c m n i| ≤ 18446744073709551616 := by
  have he : (bound:Int) * (2*S) = 18446744073709551616 := by decide +kernel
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

#print axioms TrackBatch.Weighted.output_data
end TrackBatch.Weighted
