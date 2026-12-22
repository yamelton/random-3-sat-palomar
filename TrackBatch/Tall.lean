module
public import TrackBatch.Weighted
import all TrackBatch.Weighted
public import TrackBatch.WideNorm
import all TrackBatch.WideNorm
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section


/-! Transposing the matrix once allows every row of a matrix-vector
product to be updated by one simultaneous scalar multiplication. This
is equivalent to the exact coefficient extraction in Weighted. -/
namespace TrackBatch.Tall
open ThreeSat ThreeSat.Discount Finset Radix Lanes Weighted

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Matrix := Nat → Data
abbrev Cell := Nat × Nat
abbrev Tape := List Cell

def mirror (i : Nat) := Nat.sub 2892 i

def component (d : Data) (i : Nat) := lane 96 d.word i

noncomputable def collect {α : Type} (f : α → Nat) (xs : List α) :=
  List.rec (motive:=fun _ => Nat) 0 (fun x _ y => Nat.add (f x) (Nat.shiftLeft y 128)) xs

noncomputable def sumTape {α : Type} (f : α → Nat) (xs : List α) :=
  List.rec (motive:=fun _ => Nat) 0 (fun x _ y => Nat.add (f x) y) xs

def rows (X : Matrix) := (List.range G).map fun i => X (mirror i)

noncomputable def column (xs : List Data) (j : Nat) := collect (fun d => component d j) xs

noncomputable def tape (xs : List Data) :=
  (List.range G).map fun j => (mirror j,column xs j)

noncomputable def totals (xs : List Data) := collect Data.total xs

structure Transposed (X : Matrix) (M : Tape) (t : Nat) : Prop where
  desc : M = tape (rows X)
  mass : t = totals (rows X)

def term (y : Data) (c : Cell) := Nat.mul (component y c.1) c.2

noncomputable def project (M : Tape) (t : Nat) (y : Data) :=
  let p := Nat.add (sumTape (term y) M) (tiles 128 G (Nat.mul bias 65536))
  let q := Nat.mul Slices.bias t
  pick 128 G 16 112 (Nat.sub p q)

noncomputable def test (M : Tape) (t : Nat) (y z : Data) :=
  Nat.beq (project M t y) z.word && Nat.beq (Wide.mass 128 z.word) z.total

theorem collect_eq {α : Type} (f : α → Nat) (g : Nat → α) (n : Nat) :
    collect f ((List.range n).map g) = forward 128 n (fun i => f (g i)) := by
  induction n generalizing g with
  | zero => simp [collect,forward]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Lanes.split]
    change f (g 0) + (collect f ((List.range n).map (g ∘ Nat.succ)) <<< 128) = _
    rw [ih,Nat.shiftLeft_eq]
    rfl

theorem sum_eq {α : Type} (f : α → Nat) (g : Nat → α) (n : Nat) :
    sumTape f ((List.range n).map g) = ∑ i ∈ range n, f (g i) := by
  induction n generalizing g with
  | zero => simp [sumTape]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,sum_range_succ',add_comm]
    change f (g 0) + sumTape f ((List.range n).map (g ∘ Nat.succ)) = _
    rw [ih]
    rfl

variable {X : Matrix} {M : Tape} {t : Nat} {y z : Data} {u : WeightRows.Caps}
  {b c : Bool} {m n : Nat}

def product (X : Matrix) (y : Data) (i : Nat) :=
  ∑ j ∈ range G, component y (mirror j) * component (X i) j

theorem term_eq (y : Data) (i z : Nat) : term y (i,z) = component y i * z := rfl

theorem tape_eq (h : Transposed X M t) (y : Data) :
    sumTape (term y) M = forward 128 G (fun i => product X y (mirror i)) := by
  rw [h.desc,tape,sum_eq]
  simp only [term_eq,column,rows,collect_eq,Lanes.mul]
  unfold forward product
  simp only [sum_mul]
  rw [sum_comm]

theorem back_eq (w n : Nat) (f : Nat → Nat) :
    backward w n f = forward w n (fun i => f (n-1-i)) := by
  unfold backward
  rw [← sum_range_reflect]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    simp only [show n-1-(n-1-i) = i by omega]

theorem mirrored {i : Nat} (_hi : i < G) : mirror i < G := by
  change 2892-i < 2893
  omega

theorem involution {i : Nat} (hi : i < G) : mirror (mirror i) = i := by
  change i < 2893 at hi
  change 2892-(2892-i) = i
  omega

theorem back_component {f : Nat → Nat} (hf : ∀ i < G, f i ≤ Slices.cap)
    {i : Nat} (hi : i < G) :
    lane 96 (backward 96 G f) (mirror i) = f i := by
  rw [back_eq]
  change lane 96 (forward 96 G (fun j => f (mirror j))) (mirror i) = _
  rw [lane_forward (fun j hj => lt_of_le_of_lt (hf _ (mirrored hj)) (by decide +kernel))
    _ (mirrored hi)]
  exact congrArg f (involution hi)

theorem product_eq (hX : WeightRows.Matches u X) (hy : Slices.Side false b c m n y)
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

def positive (X : Matrix) (y : Data) (i : Nat) := product X y i + bias*65536

def negative (X : Matrix) (i : Nat) := Slices.bias*(X i).total

def value (X : Matrix) (y : Data) (i : Nat) := positive X y i - negative X i

theorem value_ok (hX : WeightRows.Matches u X) (hy : Slices.Side false b c m n y)
    {i : Nat} (hi : i < G) : negative X i ≤ positive X y i ∧ value X y i < base 128 ∧
      (value X y i >>> 16) &&& (2^112-1) = digit X y i := by
  have hsum : |amount u b c m n i| ≤ 18446744073709551616 := by
    have he : (WeightRows.bound:Int) * (2*Batch.S) = 18446744073709551616 := by decide +kernel
    rw [← he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy.norm (Int.ofNat_zero_le _))
    rw [mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (WeightRows.row_bound _ _ _) (abs_nonneg _)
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

theorem project_eq (hX : WeightRows.Matches u X) (h : Transposed X M t)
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

theorem mass_eq (hX : WeightRows.Matches u X) (hy : Slices.Side false b c m n y) :
    Wide.mass 128 (backward 128 G (digit X y)) = ∑ i ∈ range G, digit X y i := by
  rw [back_eq,Wide.mass_eq (by decide)]
  · exact sum_range_reflect _ _
  · calc
      _ ≤ ∑ _i ∈ range G, cap := sum_le_sum fun i hi => (digit_ok hX hy _ (mirrored (mem_range.mp hi))).1
      _ = G*cap := by simp
      _ < _ := by decide +kernel

theorem output (hX : WeightRows.Matches u X) (h : Transposed X M t)
    (hy : Slices.Side false b c m n y) (hc : test M t y z = true) : Output X y z := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq,project_eq hX h hy] at hc
  have ht := mass_eq hX hy
  rw [hc.1,hc.2] at ht
  cases z
  exact congrArg₂ Data.mk hc.1.symm ht

#print axioms TrackBatch.Tall.output
end TrackBatch.Tall
