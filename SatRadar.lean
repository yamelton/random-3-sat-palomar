module
public import SatPacket
import all SatPacket
public import SatGrid
import all SatGrid
public import SatPos
import all SatPos
@[expose] public section


/-! Storage of proposed complex transforms. The decoder need not be
trusted. All hypotheses on the decoded values are checked separately. -/
namespace ThreeSat.Radar

open Linear Enclosure Weights

def radix : Int := 2^25
def S : Int := 2^47
def W : Int := 2^43
def unit : Int := 2^50
def D0 : Nat := 14

structure Beam where
  key : Key
  wt : Int
  re : Big
  im : Big
  deriving Inhabited

abbrev Chart := Array Beam
def beam (A : Chart) (i : Nat) := A.getD i default
def coord (p : Beam) (b : Bool) := if b then p.im else p.re

def reflect (p : Key) : Key := (p.1,-1-p.2)
def mirror (r : Beam) : Beam := ⟨reflect r.key,r.wt,r.re,r.im.map (- ·)⟩

def takeBits (a : ByteArray) (i : Nat) : Nat → Nat → Nat
 | 0, v => v
 | n+1, v => takeBits a (i+1) n (64*v + (a[i]?.getD 48).toNat-48)

def readRow (n : Nat) (a : ByteArray) (i : Nat) :=
  let v (k : Nat) := takeBits a (8*(2*(n+1)*i+k)) 8 0
  let key : Key := (v 0/4096,((v 0%4096:Nat):Int)-2048)
  let re := tab n fun j => (v (2+j):Int)-S
  let im := tab n fun j => (v (2+n+j):Int)-S
  Beam.mk key (v 1) re im

def assemble (n : Nat) (both : Bool) (L : Array String) : Chart :=
  L.foldl (fun (t : Chart) s =>
    let a := s.toUTF8
    (Array.range (a.size/(8*(2*n+2)))).foldl (fun z i =>
       let r := readRow n a i
       if both then (z.push r).push (mirror r) else z.push r) t) #[]

def arr {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn fun i : Fin n => f i
def get {α : Type} [Inhabited α] (T : Array α) (j : Nat) := T.getD j default

def fits (n : Nat) (p : Beam) :=
  decide (p.key.1 ≤ 40 ∧ mag (1+2*p.key.2) ≤ 364 ∧
    0 < p.wt ∧ p.wt ≤ 5*W ∧
    (stats p.re n).1 ≤ 16*S ∧ (stats p.im n).1 ≤ 16*S)

def ready (n : Nat) (A : Chart) :=
  decide (A.size ≤ 12000) && Packet.rangeAll A.size fun i => fits n (beam A i)

end ThreeSat.Radar
