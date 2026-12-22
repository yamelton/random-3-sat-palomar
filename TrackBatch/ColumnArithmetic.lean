module
public import TrackBatch.ColumnProof
import all TrackBatch.ColumnProof
@[expose] public section


/-! Arithmetic with biased magnitudes. Both inputs to each multiplication
are known to belong to symmetric intervals. The bias is divisible by the
common fixed-point denominator. We can therefore perform one natural
subtraction and one exact right shift, even when the product is negative. -/
namespace TrackBatch.Columns
open ThreeSat ThreeSat.Enclosure
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def product (X Y u v : Nat) :=
  Nat.shiftRight
    (Nat.sub (Nat.add (Nat.mul u v) (Nat.mul 2 (Nat.mul X Y)))
      (Nat.add (Nat.mul Y u) (Nat.mul X v))) 260

def absDigit (X u : Nat) := Nat.add (Nat.sub u X) (Nat.sub X u)

def radius (X Y u v e f : Nat) :=
  Nat.add (Nat.shiftRight
    (Nat.add (Nat.mul (absDigit X u) f) (Nat.mul e (Nat.add (absDigit Y v) f))) 260) 2

theorem product_eq {x y : Box} {X Y E F u v k : Nat}
    (hx : Correct X E x u) (hy : Correct Y F y v)
    (hk : (X : Int)*Y = (k:Int)*D) :
    (product X Y u v : Int) = (x*y).mid + k := by
  let a := u*v + 2*(X*Y)
  let b := Y*u + X*v
  have he : (a:Int) - (b:Int) = x.mid*y.mid + (X:Int)*Y := by
    unfold a b
    push_cast
    rw [← hx.2.2.2.2, ← hy.2.2.2.2]
    ring
  have hb : b ≤ a := by
    apply Int.ofNat_le.mp
    rw [← sub_nonneg, he]
    have hab := mul_le_mul (abs_le.mpr ⟨hx.1,hx.2.1⟩) (abs_le.mpr ⟨hy.1,hy.2.1⟩)
      (abs_nonneg _) (Int.ofNat_zero_le _)
    rw [← abs_mul] at hab
    exact neg_le_iff_add_nonneg.mp (abs_le.mp hab).1
  change (((a-b) >>> 260 : Nat) : Int) = _
  rw [Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.ofNat_sub hb, he, hk]
  change (x.mid*y.mid + (k:Int)*D)/D = x.mid*y.mid/D + k
  exact Int.add_mul_ediv_right _ _ (by decide +kernel)

theorem absDigit_eq {x : Box} {X E u : Nat} (hx : Correct X E x u) :
    (absDigit X u : Int) = mag x.mid := by
  have hm := hx.2.2.2.2
  change ((u-X+(X-u) : Nat) : Int) = max x.mid (-x.mid)
  omega

theorem radius_eq {x y : Box} {X Y E F u v e f : Nat}
    (hx : Correct X E x u) (hy : Correct Y F y v)
    (he : x.err = e) (hf : y.err = f) :
    (radius X Y u v e f : Int) = (x*y).err := by
  change ((((absDigit X u*f + e*(absDigit Y v+f)) >>> 260) + 2 : Nat) : Int) = _
  rw [Nat.shiftRight_eq_div_pow]
  push_cast
  rw [absDigit_eq hx, absDigit_eq hy, ← he, ← hf]
  rfl

theorem unbias {z : Int} {L p q k : Nat} (hk : k ≠ 0)
    (h : (p:Int) - q = z + (L:Int)*k)
    (hp : 0 < (p-q)/k) :
    (((p-q)/k : Nat) : Int) = z/k + L := by
  have hq : q ≤ p := by
    have := Nat.div_le_self (p-q) k
    omega
  rw [Int.natCast_ediv, Int.ofNat_sub hq, h, Int.add_mul_ediv_right _ _ (by omega)]

end TrackBatch.Columns
