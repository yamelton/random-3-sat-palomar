module
public import TrackBatch.GramBasis
import all TrackBatch.GramBasis
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
@[expose] public section


/-! Compact lower triangular proposals. A row is stored in both
directions for exact multiplication at the middle coefficient. Its
digits are bounded by construction, including zero padding. -/
namespace TrackBatch.Gram
open ThreeSat.Linear Radix

abbrev Matrix := Nat → Nat → Nat

def code : Nat := 9223372036854775808
def bias : Nat := 1073741824
def cap : Nat := 2147483648

def decode (H : Matrix) (i j : Nat) : Int := (H i j:Int) - code

structure Line where
  word : Nat
  rev : Nat
  total : Nat
  deriving Inhabited

abbrev Plan := Nat → Line

def digit (p : Plan) (i j : Nat) :=
  bif Nat.ble j i then
    Nat.land (Nat.shiftRight (p i).word (Nat.mul 96 j)) 2147483647
  else bias

def coeff (p : Plan) (i j : Nat) : Int := (digit p i j:Int) - bias

def front (p : Plan) (i : Nat) : Radix.Data :=
  ⟨(p i).word, (p i).total⟩

def back (p : Plan) (i : Nat) : Radix.Data :=
  ⟨(p i).rev, (p i).total⟩

def rowValid (n : Nat) (p : Plan) (i : Nat) : Bool :=
  let f := chunks false 96 (digit p i) 12 n 0
  let b := chunks true 96 (digit p i) 12 n 0
  Nat.beq (p i).word f.word && Nat.beq (p i).rev b.word &&
    Nat.beq (p i).total f.total

theorem digit_bound (p : Plan) (i j : Nat) : digit p i j < cap := by
  rw [digit]
  cases Nat.ble j i
  · exact show bias < cap by decide
  · change ((p i).word >>> (96*j)) &&& (2^31 - 1) < 2^31
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)

theorem coeff_upper (p : Plan) (i j : Nat) (h : i < j) : coeff p i j = 0 := by
  have hn : Nat.ble j i = false := by simp [← Bool.not_eq_true,h.not_ge]
  simp [coeff,digit,hn]

theorem coeff_wrap {a : Nat} (h : a < cap) :
    wrap ((a:Int)-bias) = (a:Int)-bias := by
  unfold cap at h
  unfold bias wrap
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

theorem rowValid_sound {n : Nat} {p : Plan} {i : Nat} (hn : n < 4096)
    (ok : rowValid n p i = true) :
    Represents false 96 n bias cap (front p i) (coeff p i) ∧
    Represents true 96 n bias cap (back p i) (coeff p i) := by
  have check (b : Bool) : chunks b 96 (digit p i) 12 n 0 =
      packed b 96 n (digit p i) := by
    rw [chunks_eq _ _ _ _ _ _ hn]
    simp only [Nat.zero_add]
  simp only [rowValid,check,Bool.and_eq_true,Nat.beq_eq] at ok
  have lower (j : Nat) (_ : j < n) :
      digit p i j ≤ cap ∧ (digit p i j:Int) = coeff p i j + bias :=
    ⟨(digit_bound _ _ _).le, (sub_add_cancel _ _).symm⟩
  have common : (packed true 96 n (digit p i)).total =
      (packed false 96 n (digit p i)).total := rfl
  refine ⟨⟨digit p i, ?_, lower⟩, ⟨digit p i, ?_, lower⟩⟩
  · unfold front
    rw [ok.1.1,ok.2]
  · unfold back
    rw [ok.1.2,ok.2,← common]

theorem packed_full {n : Nat} {p : Plan} {i j : Nat}
    (hn : 0 < n) (hu : n < 4096) (hi : rowValid n p i = true) (hj : rowValid n p j = true) :
    full n (coeff p) i j =
      (pos 96 n bias bias (front p i) (back p j) : Int) - neg bias bias (front p i) (back p j) := by
  have hw : n*n*(cap*cap) < base 96 := by
    calc
      _ ≤ 4096*4096*(cap*cap) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hu.le hu.le)
      _ < _ := by decide +kernel
  exact (inner_eq hn hw (rowValid_sound hu hi).1 (rowValid_sound hu hj).2).symm

end TrackBatch.Gram
