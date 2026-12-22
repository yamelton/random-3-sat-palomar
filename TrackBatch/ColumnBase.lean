module
public import SatBatch
import all SatBatch
@[expose] public section


/-! Compact rows for the column cache. Each row represents source
and weighted real and imaginary parts. All four words use 280-bit
digits, with separate biases for source and weighted data. -/
namespace TrackBatch.Columns
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch

def xLimit : Nat := 2^275
def yLimit : Nat := 2^259
def exLimit : Nat := 2^36
def eyLimit : Nat := 2^189

def digit (r m : Nat) :=
  Nat.land (Nat.shiftRight r (Nat.mul 280 m)) (Nat.sub (Nat.pow 2 280) 1)

def encode (limit : Nat) (v : Box) := (v.mid + (limit : Int)).toNat

structure Row where
  xR : Nat
  xI : Nat
  yR : Nat
  yI : Nat

def Row.x (p : Row) (b : Bool) := bif b then p.xI else p.xR
def Row.y (p : Row) (b : Bool) := bif b then p.yI else p.yR

def tests (L E : Nat) (z : Box) (u : Nat) : Bool :=
  decide (-(L:Int) ≤ z.mid ∧ z.mid ≤ L ∧ 0 ≤ z.err ∧ z.err ≤ E ∧
          z.mid + (L:Int) = u)

def matchesAt (a : Bool) (p : Weights.Key) (w : Box) (r : Row) (m : Nat) : Bool :=
  let v := Weights.values a 20 p m
  tests xLimit exLimit v.re (digit r.xR m) &&
  tests xLimit exLimit v.im (digit r.xI m) &&
  tests yLimit eyLimit (w*v.re) (digit r.yR m) &&
  tests yLimit eyLimit (w*v.im) (digit r.yI m)

def matchesRow (a : Bool) (p : Weights.Key) (w : Box) (r : Row) : Bool :=
  (List.range (orders a)).all (matchesAt a p w r)

def row (a : Bool) (p : Weights.Key) : Row := Id.run do
  let w := Weights.wt a 20 p
  let mut u := Row.mk 0 0 0 0
  for m in [:orders a] do
    let x := Weights.values a 20 p m
    let put := fun z L v => z + (encode L v <<< (280*m))
    u := ⟨put u.xR xLimit x.re, put u.xI xLimit x.im,
          put u.yR yLimit (w*x.re), put u.yI yLimit (w*x.im)⟩
  return u

end TrackBatch.Columns
