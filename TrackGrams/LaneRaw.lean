module
public import TrackGrams.Build
import all TrackGrams.Build
public import TrackBatch.Lanes
import all TrackBatch.Lanes
@[expose] public section


namespace TrackGrams.Lane
open TrackBatch

def width : ℕ := 1600
def count : ℕ := 17
def mask := Nat.sub (Nat.pow 2 1200) 1
def allMask (C : ℕ) := Lanes.tiles width C mask
def ceilMask (C : ℕ) := Lanes.tiles width C (Nat.sub fineOne 1)

structure Column where
  sign : ℕ
  low : ℕ
  high : ℕ

def maskOf (b : Bool) := cond b mask 0

def gather (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i z =>
    Nat.add z (Nat.shiftLeft (f i) (Nat.mul width i))) n

def encode (C : ℕ) (f : ℕ → SignedBox) : Column :=
  ⟨gather (fun i => maskOf (f i).negative) C,
    gather (fun i => (f i).lo) C,gather (fun i => (f i).hi) C⟩

def vector (a : ℕ → Averages) (t c : ℕ) :=
  let n := Nat.div t 768
  let j := Nat.mod t 768
  getAvg a n j c

def col (a : ℕ → Averages) (t : ℕ) := encode count (vector a t)

def columnTest (a : ℕ → Averages) (t : ℕ) (v : Column) :=
  let z := col a t
  Nat.beq z.sign v.sign && Nat.beq z.low v.low && Nat.beq z.high v.high

def blend (C : ℕ) (x : SignedBox) (y : Column) (z : Score) : Score :=
  let s := cond x.negative (Nat.sub (allMask C) y.sign) y.sign
  let a := Nat.land (Nat.shiftRight (Nat.mul x.lo y.low) 384) (allMask C)
  let b := Nat.land (Nat.shiftRight (Nat.add (Nat.mul x.hi y.high) (ceilMask C)) 384) (allMask C)
  let v := Nat.land a s
  let w := Nat.land b s
  ⟨Nat.add z.ll (Nat.sub a v),Nat.add z.lr w,Nat.add z.hl (Nat.sub b w),Nat.add z.hr v⟩

def index (n q i : ℕ) := Nat.add (Nat.mul n 768) (Nat.add (Nat.mul 64 q) i)

def inner (u : ℕ → Column) (n q p : ℕ) (a : Averages) (z : Score) (k : ℕ) :=
  Nat.rec (motive:=fun _ => Score) z (fun i s =>
    blend count ((a.get i).scale (digit p i)) (u (index n q i)) s) k

def block (u : ℕ → Column) (e : Trial) (n r q : ℕ) (z : Score) :=
  inner u n q (e.packs n q) (e.w.batch n r q) z 64

def zero : Score := ⟨0,0,0,0⟩

def sweep (u : ℕ → Column) (e : Trial) (n r m : ℕ) :=
  Nat.rec (motive:=fun _ => Score) zero (block u e n r) m

def matchesScore (x y : Score) :=
  Nat.beq x.ll y.ll && Nat.beq x.lr y.lr && Nat.beq x.hl y.hl && Nat.beq x.hr y.hr

def result (e : ℕ → Trial) (u : ℕ → Column) (t : ℕ) :=
  let p := Nat.div t 136
  let n := Nat.mod (Nat.div t 17) 8
  let r := Nat.mod t 17
  sweep u (e p) n r (e p).w.T

def resultTest (e : ℕ → Trial) (u : ℕ → Column) (t : ℕ) (z : Score) :=
  matchesScore (result e u t) z

end TrackGrams.Lane

