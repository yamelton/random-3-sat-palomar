module
public import TrackGrams.PackedRow
import all TrackGrams.PackedRow
public import GlobalAudit.Spectral
import all GlobalAudit.Spectral
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.ThreeBox

structure Task where
  k : Nat
  bounds : MomentBounds
  sigma : I
  tau : I
  dampRate : I
  weightRate : I

def Task.rate (u : Task) := scale u.dampRate u.k
def Task.amplitude (u : Task) := overNat (scale u.weightRate (u.k*(u.k-1))) 2
def Task.active (u : Task) := positiveBlock u.k u.bounds u.amplitude u.tau
def Task.caps (u : Task) := spectralInput u.k u.bounds
def Task.guard (u : Task) := pos u.tau && below u.tau u.sigma && pos u.rate

def fiveTask (i : Nat) : Task :=
  let b := boundsFive
  let s := mul (qBound 5) (divPos (scale (mul b.left b.right) 4) (powI (add b.left b.right) 2))
  let r := if i=0 then b.left else b.right
  ⟨5,b,s,rat 1 50,r,r⟩

structure Frame where
  high : Nat
  low : Nat
  tail : Nat
  error : Nat
  active : Nat
  dim : Nat
  sLo : Nat
  sHi : Nat
  tLo : Nat
  tHi : Nat
  rLo : Nat
  rHi : Nat
  deriving Inhabited

def point (x : Int) : I := ⟨x,x⟩

def Frame.capsOK (r : Frame) (c : SpectralInput) : Bool :=
  (List.range 256).all (fun i =>
    decide (c.upper[i]! = (digit r.high i: Int) ∧ c.lower[i]! = (digit r.low i: Int))) &&
  decide (c.tail=(r.tail:Int) ∧ c.meshError.lo=(r.error:Int) ∧ c.meshError.hi=(r.error:Int))

def Frame.activeOK (r : Frame) (a : Box) : Bool :=
  decide (a.size=r.dim) &&
  (List.range r.dim).all (fun i =>
    let x := a[i]!
    decide (x.lo=(digit r.active i:Int) ∧ x.hi=(digit r.active i:Int)))

def Frame.scalarsOK (r : Frame) (u : Task) : Bool :=
  u.guard && decide (u.sigma.lo=(r.sLo:Int) ∧ u.sigma.hi=(r.sHi:Int) ∧
    u.tau.lo=(r.tLo:Int) ∧ u.tau.hi=(r.tHi:Int) ∧ u.rate.lo=(r.rLo:Int) ∧ u.rate.hi=(r.rHi:Int))

def frameAccept (u : Task) (r : Frame) : Bool :=
  match u.caps, u.active with
  | some c, some a => r.capsOK c && r.activeOK a && r.scalarsOK u
  | _, _ => false

def packNat (a : Array Int) := a.foldr (fun x p => x.toNat + (p <<< 640)) 0

def proposeFrame (u : Task) : Frame :=
  match u.caps, u.active with
  | some c, some a => ⟨packNat c.upper,packNat c.lower,c.tail.toNat,c.meshError.hi.toNat,
      packNat (a.map (·.hi)),a.size,u.sigma.lo.toNat,u.sigma.hi.toNat,
      u.tau.lo.toNat,u.tau.hi.toNat,u.rate.lo.toNat,u.rate.hi.toNat⟩
  | _, _ => default

def fiveAccept (i : Nat) (r : Frame) := frameAccept (fiveTask i) r

end TrackGrams
