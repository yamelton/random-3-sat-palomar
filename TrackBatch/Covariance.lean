module
public import TrackBatch.Coordinates
import all TrackBatch.Coordinates
public import TrackBatch.Weighted
import all TrackBatch.Weighted
@[expose] public section


/-! Compact the 336 × 336 covariance tables in 128-bit lanes.
A common offset cancels in the four-term signed contraction. -/
namespace TrackBatch.Covariance
open ThreeSat ThreeSat.Batch ThreeSat.Discount Radix TrackPower

abbrev Table := Nat → Nat
abbrev Family := Nat → Nat → Data

def offset : Nat := 2^120

def rawValue (X Y : Data) :=
  Nat.sub (Nat.add (pos 128 G Slices.bias Weighted.bias X Y) offset)
    (neg Slices.bias Weighted.bias X Y)

def signedValue (A V : Family) (p q : Entry) :=
  inner 128 G Slices.bias Weighted.bias (A p.1 q.1) (V p.2 q.2)

def unsigned (A V : Family) (p q : Entry) := rawValue (A p.1 q.1) (V p.2 q.2)

def rowAt (A V : Family) (w i j : Nat) :=
  unsigned A V (Coordinates.key w i) (Coordinates.key w j)

def Row (A V : Family) (w i z : Nat) :=
  Dense.assemble 128 (rowAt A V w i) 336 0 = (z,true)

def cell (x : Table) (i j : Nat) := Dense.digit 128 (x i) j
def value (x : Table) (i j : Nat) := (cell x i j:Int) - offset

theorem raw_eq {x y : Data} (h : 0 < rawValue x y) :
    (rawValue x y:Int) - offset = inner 128 G Slices.bias Weighted.bias x y := by
  let p := pos 128 G Slices.bias Weighted.bias x y
  let q := neg Slices.bias Weighted.bias x y
  change 0 < p+offset-q at h
  change ((p+offset-q:Nat):Int)-offset = (p:Int)-q
  omega

theorem row_eq {A V : Family} {w i z : Nat} (h : Row A V w i z)
    (j : Nat) (hj : j < 336) :
    (Dense.digit 128 z j:Int) - offset =
      signedValue A V (Coordinates.key w i) (Coordinates.key w j) := by
  have hh : (Dense.assemble 128 (rowAt A V w i) 336 0).2 = true := by rw [h]
  have hd := Dense.extract hh j hj
  have hp := Dense.bounds hh j hj
  rw [h,Nat.zero_add] at hd
  rw [Nat.zero_add] at hp
  rw [hd]
  exact raw_eq hp.1

theorem table_eq {A V : Family} {w : Nat} {x : Table}
    (h : Index.Segment (Row A V w) 0 336 x) (i : Nat) (hi : i < 336)
    (j : Nat) (hj : j < 336) :
    value x i j = signedValue A V (Coordinates.key w i) (Coordinates.key w j) :=
  row_eq (Index.atIndex h _ hi) _ hj

def Signed (b c : Bool) (x : Table) :=
  let u := pass (weights (caps (Reference.marks Reference.atoms))) positions
    (chart true) (chart false) b c
  u.1 = true ∧ ∀ i < 336, ∀ j < 336, value x i j = Batch.get u.2 i j

end TrackBatch.Covariance
