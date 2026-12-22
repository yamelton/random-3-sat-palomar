module
public import TrackGrams.RawPolys
import all TrackGrams.RawPolys
public import TrackGrams.Slice
import all TrackGrams.Slice
@[expose] public section


namespace TrackGrams

structure Horner where
  l : Nat
  u : Nat
  good : Bool

def hornerStart : Horner := ⟨bias640,bias640,true⟩

def spread (j x y : Nat) :=
  Nat.add (Nat.mul j (Nat.add x y)) (Nat.pow 2 645)

def advance (p : RawPoly) (j i : Nat) (s : Horner) : Horner :=
  let a := spread j s.l (digit p.lower i)
  let b := spread j s.u (digit p.opposite i)
  let k := Nat.shiftLeft j 640
  ⟨Nat.shiftRight (Nat.sub a k) 6,Nat.shiftRight (Nat.sub b k) 6,
    s.good && Nat.ble k a && Nat.ble k b⟩

def horner (p : RawPoly) (j i : Nat) : Horner :=
  Nat.rec (motive:=fun _ => Horner) hornerStart (advance p j) i

structure SignedBox where
  negative : Bool
  lo : Nat
  hi : Nat

def SignedBox.magnitude (a : SignedBox) : SPA.I := ⟨a.lo,a.hi⟩
def SignedBox.value (a : SignedBox) : SPA.I :=
  cond a.negative (SPA.neg a.magnitude) a.magnitude

structure Averages where
  primLo : Nat
  primOpp : Nat
  signs : Nat
  low : Nat
  high : Nat

def Averages.get (v : Averages) (i : Nat) : SignedBox :=
  ⟨Nat.beq (Nat.land (Nat.shiftRight v.signs i) 1) 1,digit v.low i,digit v.high i⟩

def Averages.primitiveOK (v : Averages) (p : RawPoly) (b i : Nat) :=
  let s := horner p (Nat.add b i) p.len
  s.good && Nat.beq (digit v.primLo i) s.l && Nat.beq (digit v.primOpp i) s.u

def shifted (a b : Nat) := Nat.shiftLeft (Nat.add a b) 6

def Averages.averageOK (v : Averages) (i : Nat) :=
  let x := v.get i
  let a := shifted (digit v.primLo (Nat.add i 1)) (digit v.primOpp i)
  let b := shifted (digit v.primOpp (Nat.add i 1)) (digit v.primLo i)
  Nat.beq (cond x.negative b a) (Nat.add (Nat.pow 2 646) x.lo) &&
    Nat.beq (Nat.add (cond x.negative a b) x.hi) (Nat.pow 2 646)

def averageTest (t : Nat → RawPoly) (i : Nat) (v : Averages) :=
  let p := t (Nat.div i 12)
  let b := Nat.mul 64 (Nat.mod i 12)
  testAll 65 (v.primitiveOK p b) && testAll 64 v.averageOK

def getAvg (src : Nat → Averages) (n j r : Nat) :=
  let id := Nat.add (Nat.mul 17 n) r
  (src (Nat.add (Nat.mul 12 id) (Nat.div j 64))).get (Nat.mod j 64)

namespace AverageData
open Lean

def plan : Table.Plan :=
  ⟨`TrackGrams.RawAverages,mkConst `TrackGrams.Averages,
    mkApp (mkConst `TrackGrams.averageTest) (mkConst `TrackGrams.Polynomials.table)⟩

def propose (p : RawPoly) (b : Nat) : Averages := Id.run do
  let mut l := 0
  let mut u := 0
  let mut s := 0
  let mut a := 0
  let mut d := 0
  let mut prev := hornerStart
  for i in [:65] do
    let x := horner p (b+i) p.len
    l := l + (x.l <<< (640*i))
    u := u + (x.u <<< (640*i))
    if i≠0 then
      let left := x.l+prev.u
      let right := x.u+prev.l
      let sign := left<2^640
      if sign then s := s + (1 <<< (i-1))
      let low := (if sign then right else left)-2^640
      let high := 2^640-(if sign then left else right)
      a := a + (low <<< (640*(i-1)+6))
      d := d + (high <<< (640*(i-1)+6))
    prev := x
  return ⟨l,u,s,a,d⟩

def make (i : Nat) : CoreM Expr := do
  let #[n,l,u] ← Readback.numbers (PolyData.plan.valueKey (i/12))
    | throwError s!"Malformed polynomial {i}"
  let v := propose ⟨n,l,u⟩ (64*(i%12))
  return mkAppN (mkConst `TrackGrams.Averages.mk)
    (#[v.primLo,v.primOpp,v.signs,v.low,v.high].map mkRawNatLit)

end AverageData
end TrackGrams
