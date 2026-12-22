module
public import SatGrid
import all SatGrid
public import SatCalc.Log
import all SatCalc.Log
@[expose] public section


/-! Real parts of all the required Mellin powers at the trial.
The computation evaluates the exact product list and rounds outwards.
Separate tables of powers use the real and imaginary frequencies. -/

namespace ThreeSat.Phase

open Enclosure

abbrev Atom := Int × Int
abbrev Panel := List Atom

def logs (p : Atom) : Box :=
  -((Box.int (FixedLog.fixed 130 p.1)).grow (400000*D)).div FixedLog.prec

def half (p : Atom) := ((logs p).div 2).evalExp
def turn (N : Nat) (p : Atom) :=
  CBox.evalExp ⟨0,(logs p).div (2*N)⟩

def takePower (j : Nat) (z : Box × Int) := (z.1.pow j).scale z.2
def takePhase (k : Nat) (z : CBox) := (z.pow k).re

def blend (L R : List Box) (a : Box) : Box :=
  match L,R with
  | x::xs,y::ys => blend xs ys (a+x*y)
  | _,_ => a

def evalRow (L R : List Box) := (blend L R 0).div (2^150)

def lookup {α : Type} [Inhabited α] (T : Array α) (j : Nat) := T.getD j default
def arr {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn fun i : Fin n => f i

def imag (N : Nat) (L : Panel) (K : Nat) :=
  let Z := L.map (turn N)
  arr K fun k => Z.map (takePhase k)

def real (L : Panel) (J : Nat) :=
  let Y := L.map (fun p => (half p,p.2))
  arr J fun j => Y.map (takePower j)

abbrev Table := Array (Array Box)
def cell (T : Table) (j k : Nat) := lookup (lookup T j) k

def panel (N : Nat) (L : Panel) (J K : Nat) : Table :=
  let Y := real L J
  let Z := imag N L K
  arr J fun j =>
    let v := lookup Y j
    arr K fun k => evalRow v (lookup Z k)

def rateBox := Box.widen
  (Box.rat 128003528820733314317 (10^19)) (Box.rat 128003528820733314319 (10^19))

def toll (N k : Nat) :=
  ((Weights.piBox * Box.rat k (4*N)).evalExp).div (10^11)

def budget (N j k : Nat) := ((toll N k).scale (3*2^((j+1)/2))).hi

def trueLevel (N j k : Nat) (v : Box) :=
  rateBox * (v.grow (budget N j k) - 1)

def levels (N J K : Nat) (L : Panel) : Table :=
  let T := panel N L J K
  let B := arr K fun k => toll N k
  arr J fun j =>
    arr K fun k =>
      let a := ((lookup B k).scale (3*2^((j+1)/2))).hi
      rateBox * ((cell T j k).grow a - 1)

end ThreeSat.Phase
