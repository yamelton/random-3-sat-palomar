module
public import Bypass21.Rows
import all Bypass21.Rows
public import TrackBatch.TallCode
import all TrackBatch.TallCode
@[expose] public section


/-! The exact products of the changed price matrix with the already
verified short-side sample vectors. -/
namespace Bypass21.Columns
open ThreeSat ThreeSat.Discount Finset TrackBatch TrackBatch.Radix TrackBatch.Lanes
open TrackBatch.Weighted (digit Output bias cap)
open TrackBatch.Tall (Matrix Tape product component mirror back_component positive negative value
  Transposed rows project sumTape term tape_eq totals collect_eq back_eq mirrored test)
open Bypass21.Rows

set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {X : Matrix} {M : Tape} {t : Nat} {y z : Data} {u : WeightRows.Caps}
  {b c : Bool} {m n : Nat}

theorem product_eq (hX : Rows.Matches u X) (hy : Slices.Side false b c m n y)
    {i : Nat} (hi : i < G) : product X y i = raw 96 G (X i).word y.word := by
  have hv : Represents true 96 G Slices.bias Slices.cap y
      (Slices.centered false b c m n) := hy.data
  obtain ⟨f,hf,hs⟩ := (hX i hi).2
  obtain ⟨g,rfl,hg⟩ := hv
  unfold product component
  rw [hf]
  change (∑ j ∈ range G, lane 96 (backward 96 G g) (mirror j) * lane 96 (forward 96 G f) j) =
    raw 96 G (forward 96 G f) (backward 96 G g)
  rw [raw_eq (by decide +kernel) (by decide +kernel : G*G*(WeightRows.bound*Slices.cap) < base 96)
    (fun j hj => (hs j hj).1) (fun j hj => (hg j hj).1)]
  refine sum_congr rfl fun j hj => ?_
  have he := mem_range.mp hj
  rw [back_component (fun k hk => (hg k hk).1) he,
    lane_forward (fun k hk => lt_of_le_of_lt (hs k hk).1 (by decide +kernel)) j he,mul_comm]

theorem value_ok (hX : Rows.Matches u X) (hy : Slices.Side false b c m n y)
    {i : Nat} (hi : i < G) : negative X i ≤ positive X y i ∧ value X y i < base 128 ∧
      (value X y i >>> 16) &&& (2^112-1) = digit X y i := by
  have hsum : |amount u b c m n i| ≤ 18446744073709551616 := by
    have he : (WeightRows.bound:Int) * (2*Batch.S) = 18446744073709551616 := by decide +kernel
    rw [← he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy.norm (Int.ofNat_zero_le _))
    rw [mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Rows.row_bound _ _ _) (abs_nonneg _)
  have hv : Represents true 96 G Slices.bias Slices.cap y
      (Slices.centered false b c m n) := hy.data
  have hw : G*G*(WeightRows.bound*Slices.cap) < base 96 := by decide +kernel
  have he := inner_eq (by decide +kernel : 0 < G) hw (hX i hi).2 hv
  change (((raw 96 G (X i).word y.word + G*(0*Slices.bias) : Nat):Int) -
    ((0*y.total + Slices.bias * (X i).total:Nat):Int)) = amount u b c m n i at he
  rw [Nat.zero_mul,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,← product_eq hX hy hi] at he
  have ha : negative X i ≤ positive X y i ∧ value X y i < base 128 := by
    rw [abs_le] at hsum
    unfold value positive negative base
    rw [show bias = 2251799813685248 by decide +kernel]
    omega
  refine ⟨ha.1,ha.2,?_⟩
  have hd : digit X y i = value X y i >>> 16 := by
    unfold value positive negative
    rw [product_eq hX hy hi]
    rfl
  rw [← hd,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (digit_ok hX hy i hi).1 (by decide +kernel)

theorem project_eq (hX : Rows.Matches u X) (h : Transposed X M t)
    (hy : Slices.Side false b c m n y) :
    project M t y = backward 128 G (digit X y) := by
  change pick 128 G 16 112 (sumTape (term y) M + tiles 128 G (bias*65536) - Slices.bias*t) = _
  rw [tape_eq h y,h.mass,totals,rows,collect_eq,tiles_eq,Lanes.mul,Lanes.add,back_eq]
  change pick 128 G 16 112 (forward 128 G (fun i => positive X y (mirror i)) -
    forward 128 G (fun i => negative X (mirror i))) = _
  rw [Lanes.sub _ _ _ _ (fun i hi => (value_ok hX hy (mirrored hi)).1)]
  change pick 128 G 16 112 (forward 128 G (fun i => value X y (mirror i))) = _
  rw [pick_eq (by decide) (fun i hi => (value_ok hX hy (mirrored hi)).2.1)]
  exact forward_congr _ _ fun i hi => (value_ok hX hy (mirrored hi)).2.2

theorem mass_eq (hX : Rows.Matches u X) (hy : Slices.Side false b c m n y) :
    Wide.mass 128 (backward 128 G (digit X y)) = ∑ i ∈ range G, digit X y i := by
  rw [back_eq,Wide.mass_eq (by decide)]
  · exact sum_range_reflect _ _
  · calc
      _ ≤ ∑ _i ∈ range G, cap := sum_le_sum fun i hi => (digit_ok hX hy _ (mirrored (mem_range.mp hi))).1
      _ = G*cap := by simp
      _ < _ := by decide +kernel

theorem output (hX : Rows.Matches u X) (h : Transposed X M t)
    (hy : Slices.Side false b c m n y) (hc : test M t y z = true) : Output X y z := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq,project_eq hX h hy] at hc
  have ht := mass_eq hX hy
  rw [hc.1,hc.2] at ht
  cases z
  exact congrArg₂ Data.mk hc.1.symm ht

theorem checked (X : Matrix) (M : Tape) (t : Nat) (u : WeightRows.Caps)
    (b c : Bool) (Y : Nat → Nat → Data) (m n : Nat) (z : Data)
    (hx : Index.Segment (Rows.RowSpec u) 0 G X) (h : Transposed X M t)
    (hy : Index.Segment (fun k => Index.Segment (Slices.Side false b c k) 0 22) 0 22 Y)
    (hm : Nat.ble m 21 = true) (hn : Nat.ble n 21 = true)
    (hc : test M t (Y m n) z = true) : Weighted.Generation.Pair X Y m n z := by
  have h₁ : m < 22 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hm)
  have h₂ : n < 22 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hn)
  exact output (Rows.matches_of_segment hx) h (Index.atIndex (Index.atIndex hy m h₁) n h₂) hc

#print axioms checked
end Bypass21.Columns
