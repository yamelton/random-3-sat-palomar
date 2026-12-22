module
public import TrackGrams.GramRaw
import all TrackGrams.GramRaw
public import TrackGrams.Frame
import all TrackGrams.Frame
@[expose] public section


/- Numerical component of the damping certificates. Work on the nonnegative
   magnitude of the negative part of the node value. For the exponential
   only its upper endpoint is consumed by subsequent checks. -/
namespace TrackGrams

structure Dot where
  pos : Nat
  neg : Nat

def dotStart (r : Frame) (v : RawNode) : Dot :=
  ⟨Nat.mul (Nat.add v.root 1) r.tail,0⟩

def dotNext (r : Frame) (v : RawNode) (i : Nat) (s : Dot) : Dot :=
  let a := digit v.re i
  ⟨Nat.add s.pos (Nat.mul (Nat.sub a bias640) (digit r.high i)),
   Nat.add s.neg (Nat.mul (Nat.sub bias640 a) (digit r.low i))⟩

def dot (r : Frame) (v : RawNode) (h : Nat) : Dot :=
  Nat.rec (motive:=fun _ => Dot) (dotStart r v) (dotNext r v) h

def rawGap (r : Frame) (v : RawNode) :=
  let s := dot r v 256
  Nat.shiftRight (Nat.sub s.neg s.pos) 384

def shiftGap (r : Frame) (a b : Nat) :=
  Nat.sub (Nat.min a b) r.error

def downMul (x y : Nat) := Nat.shiftRight (Nat.mul x y) 384
def upMul (x y : Nat) := Nat.shiftRight (Nat.add (Nat.mul x y) (Nat.sub fineOne 1)) 384

def upInv (x : Nat) := Nat.div (Nat.add (Nat.pow 2 768) (Nat.sub x 1)) x

def maxArg := Nat.mul 384 fineOne
def minArg := Nat.shiftRight fineOne 5

structure Reduction where
  lo : Nat
  hi : Nat
  count : Nat

def reduceHalf (v : Reduction) : Reduction :=
  ⟨Nat.shiftRight v.lo 1,Nat.shiftRight (Nat.add v.hi 1) 1,Nat.add v.count 1⟩

def reduceArg (v : Reduction) (n : Nat) : Reduction :=
  Nat.rec (motive:=fun _ => Reduction) v
    (fun _ s => cond (Nat.ble s.hi minArg) s (reduceHalf s)) n

structure PartialSum where
  term : Nat
  total : Nat

def taylorStep (x i : Nat) (s : PartialSum) : PartialSum :=
  let a := Nat.div (downMul s.term x) (Nat.add i 1)
  ⟨a,Nat.add s.total a⟩

def taylor (x n : Nat) : PartialSum :=
  Nat.rec (motive:=fun _ => PartialSum) ⟨fineOne,fineOne⟩ (taylorStep x) n

def upSquares (x n : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat) x (fun _ z => upMul z z) n

def rawExp (a b : Nat) : Nat :=
  cond (Nat.ble maxArg a) 1
    (let v := reduceArg ⟨a,Nat.min b maxArg,0⟩ 20
     upSquares (upInv (taylor v.lo 56).total) v.count)

def rawPsi (r : Frame) (g : Nat) :=
  rawExp (downMul r.rLo g) (upMul r.rHi g)

def rawDamp (r : Frame) (g : Nat) :=
  let x := rawPsi r g
  let d := Nat.sub r.sLo (upMul r.tHi x)
  upMul (upMul (Nat.sub r.sHi r.tLo) x) (upInv d)

def rawBound (sn f w : Nat) :=
  Nat.shiftRight (downMul (Nat.sub sn f) w) 6

end TrackGrams
