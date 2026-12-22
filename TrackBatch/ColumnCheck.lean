module
public import TrackBatch.ColumnArithmetic
import all TrackBatch.ColumnArithmetic
@[expose] public section


namespace TrackBatch.Columns
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch

def offset : Nat := 2^290

structure Sample where
  r : Nat
  i : Nat
  e : Nat
  f : Nat

def errDigit (v m : Nat) :=
  Nat.land (Nat.shiftRight v (Nat.mul 40 m)) (Nat.sub (Nat.pow 2 40) 1)

def sample (z : CBox) : Sample :=
  ⟨encode xLimit z.re, encode xLimit z.im, z.re.err.toNat, z.im.err.toNat⟩

def exactSample (z : CBox) (u : Sample) : Bool :=
  tests xLimit exLimit z.re u.r && tests xLimit exLimit z.im u.i &&
    decide (z.re.err = u.e ∧ z.im.err = u.f)

def valid (l c : Nat) := Nat.ble 1 c && Nat.ble c (Nat.mul 2 l)

def accepted (t u : Sample) : Bool :=
  Nat.beq t.r u.r && Nat.beq t.i u.i && Nat.beq t.e u.e && Nat.beq t.f u.f &&
    valid xLimit u.r && valid xLimit u.i && Nat.ble u.e exLimit && Nat.ble u.f exLimit

def next (d : Nat) (u v : Sample) : Sample :=
  let p := product xLimit xLimit
  let e := radius xLimit xLimit
  let s := Nat.mul xLimit d
  let err := fun a b => Nat.add (Nat.div (Nat.add a b) d) 2
  ⟨Nat.div (Nat.sub (Nat.add (p u.r v.r) s) (p u.i v.i)) d,
   Nat.div (Nat.sub (Nat.add (Nat.add (p u.i v.r) (p u.r v.i)) s) (Nat.mul 2 offset)) d,
   err (e u.r v.r u.e v.e) (e u.i v.i u.f v.f),
   err (e u.i v.r u.f v.e) (e u.r v.i u.e v.f)⟩

def weighted (x e u f y : Nat) : Bool :=
  Nat.beq (Nat.sub (Nat.add (product xLimit xLimit x u) yLimit) offset) y &&
    valid yLimit y && Nat.ble (radius xLimit xLimit x u e f) eyLimit

def checkWeight (w : Box) : Bool :=
  tests xLimit xLimit w (encode xLimit w) && decide (w.err = w.err.toNat)

def factor (z : CBox) (k : Nat) : CBox := (⟨Box.int k,0⟩ : CBox) - z

def adjust (z : Sample) (k : Nat) : Sample :=
  ⟨Nat.add z.r (Nat.mul (Nat.pow 2 260) k), z.i, z.e, z.f⟩

def transition (z : Sample) (k : Nat) (v t : Sample) :=
  let u := adjust z k
  valid xLimit u.r && accepted (next (Nat.add k 1) u v) t

structure Radii where
  r : Nat
  i : Nat

def read (r : Row) (e : Radii) (m : Nat) : Sample :=
  ⟨digit r.xR m,digit r.xI m,errDigit e.r m,errDigit e.i m⟩

def stepOK (a : Bool) (p : Weights.Key) (w : Box) (r : Row) (e : Radii) (m : Nat) :=
  let t := read r e m
  let x := encode xLimit w
  let ok := bif Nat.beq m 0 then exactSample (Weights.values a 20 p 0) t else
    transition (sample (-(Weights.node a 20 p))) (bif a then Nat.add m 1 else Nat.sub m 1)
      (read r e (Nat.sub m 1)) t
  ok && weighted x w.err.toNat t.r t.e (digit r.yR m) &&
        weighted x w.err.toNat t.i t.f (digit r.yI m)

def rowOK (a : Bool) (p : Weights.Key) (w : Box) (r : Row) (e : Radii) :=
  checkWeight w && exactSample (-(Weights.node a 20 p)) (sample (-(Weights.node a 20 p))) &&
    (List.range (orders a)).all (stepOK a p w r e)

def radii (a : Bool) (p : Weights.Key) : Radii := Id.run do
  let mut u := Radii.mk 0 0
  for m in [:orders a] do
    let x := Weights.values a 20 p m
    u := ⟨u.r + (x.re.err.toNat <<< (40*m)),u.i + (x.im.err.toNat <<< (40*m))⟩
  return u

end TrackBatch.Columns
