module
public import SatPrice
import all SatPrice
public import SatPos
import all SatPos
@[expose] public section


/-! Blocked contractions of a nonnegative grid multiplier with two
complex families of sampled columns. All large tables are temporary.
The two symmetric product families use the same arithmetic. -/
namespace ThreeSat.Batch

open Enclosure Phase Weights Discount Linear

def S : Int := 2^45
def radix : Int := 2^24
def orders (a : Bool) : Nat := if a then 64 else 22

def series (z : CBox) : Nat → Array CBox
  | 0 => #[1]
  | i+1 =>
    let b := series z i
    b.push (((⟨Box.int i,0⟩ - z)*lookup b i).div (i+1))

def axis (j : Bool) (x : CBox) := if j then x.im else x.re

structure Term where
  src : Array CBox
  scaled : Array CBox
  deriving Inhabited

def term (a : Bool) (p : Key) : Term :=
  let v := series (Weights.node a 20 p) (orders a+1)
  let u := arr (orders a) fun i => lookup v (if a then i+2 else i)
  let w := wt a 20 p
  ⟨u,u.map fun z => ⟨w*z.re,w*z.im⟩⟩

abbrev Chart := Array (List Term)
def chart (a : Bool) : Chart := arr G fun i => (block i).map (term a)

def component (b c : Bool) (m n : Nat) (t : Term) :=
  axis b (lookup t.src m) * axis c (lookup t.scaled n)
def aggregate (b c : Bool) (m n : Nat) (L : List Term) :=
  L.foldl (fun x t => x + component b c m n t) 0

def fit (x : Box) : Bool := decide (x.err*S ≤ D)
def center (x : Box) := x.mid*S/D

structure Slice where
  ok : Bool
  data : Big
  deriving Inhabited

def slice (A : Chart) (b c : Bool) (m n : Nat) : Slice :=
  let T := arr G fun i => aggregate b c m n (lookup A i)
  let v := T.map center
  ⟨T.all fit && decide ((stats v G).1 ≤ 2*S),v⟩

def entries (A : Chart) (b c : Bool) (k : Nat) :=
  arr k fun m => arr k fun n => slice A b c m n

abbrev Packed := Array (Pack G)
abbrev Parts := Array (Array (Split G))

def weights (T : ExpGrid) : Packed :=
  arr G fun i => row G fun j => Discount.price T moves i j

def mult (W : Packed) (a : Big) : Big :=
  let v := pack G a
  Linear.tab G fun i => dot (lookup W i) v / Discount.unit

def parts (a : Big) := split G radix a

instance : Inhabited (Split G) := ⟨⟨default,default⟩⟩

abbrev Entry := Nat × Nat
abbrev Support := Array Entry

def cov (A B : Parts) (p q : Entry) :=
  exactDot radix (lookup (lookup A p.1) q.1) (lookup (lookup B p.2) q.2)

abbrev Numbers := Array (Array Int)
def cross (A B : Parts) (L : Support) : Numbers :=
  L.map fun p => L.map fun q => cov A B p q

def pass (W : Packed) (L : Support) (A B : Chart) (b c : Bool) : Bool × Numbers :=
  let X := entries A b c (orders true)
  let Y := entries B b c (orders false)
  let ok := X.all (fun r => r.all Slice.ok) && Y.all (fun r => r.all Slice.ok)
  let U := X.map fun r => r.map fun s => parts s.data
  let V := Y.map fun r => r.map fun s => parts (mult W s.data)
  (ok,cross U V L)

end ThreeSat.Batch
