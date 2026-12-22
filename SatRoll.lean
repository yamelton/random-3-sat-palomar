module
public import SatCap
import all SatCap
public import SatSignal
import all SatSignal
@[expose] public section


/-! Applying the forward and transpose maps with the same two integer
contractions. Matrices and intermediate results use denominator 2^47. -/
namespace ThreeSat.Roll
open Radar Linear Enclosure Packet Prior

def shift (N M : Nodes) (P : PriorTable) (G : Limit.Grid) (pol : Bool) (i j : Nat) :=
  let x := Box.rat (Limit.getAt G i j).x Tint.R
  Phase.rateBox * ((read N i).scale * (read M j).scale * (x*x - readAt P pol i j))

def shiftArr (N M : Nodes) (P : PriorTable) (G : Limit.Grid) (pol : Bool) :=
  arr N.size fun i => arr M.size fun j => shift N M P G pol i j

def error (v : Box) := v.err*S+D
def shiftTest (N M : Nodes) (b : Phase.Table) :=
  decide (10^14 * Radar.total N.size (fun i =>
    Radar.total M.size fun j => (error (Phase.cell b i j))^2) ≤ 9*(S*D)^2)
def first (b : Phase.Table) (i j : Nat) := (Phase.cell b i j).mid*S/D

def col (A : Chart) (n i : Nat) (b : Bool) :=
  tab n fun k => val (coord (beam A k) b) i

abbrev Series (n : Nat) := Array (Split n)
abbrev Pair (n : Nat) := Split n × Split n

def bundle (n m : Nat) (x : Nat → Nat → Int) : Series n :=
  arr m fun j => split n radix (tab n fun i => x i j)
def transpose (A : Chart) (r n : Nat) : Parts r :=
  arr n fun i => (split r radix (col A r i false),split r radix (col A r i true))

def inner {n : Nat} (a : Split n) (b : Split n) := exactDot radix a b / S
def outer {n : Nat} (a : Pair n) (b : Pair n) :=
  (exactDot radix a.1 b.1 - exactDot radix a.2 b.2) / S

def pass {n : Nat} (m : Nat) (p : Pair n) (t : Series n) : Pair m :=
  (split m radix (tab m fun j => inner p.1 (get t j)),
   split m radix (tab m fun j => inner p.2 (get t j)))

def roll {n m : Nat} (s : Nat) (p : Pair n) (t : Series n) (q : Parts m) : Big :=
  let b := pass m p t
  tab s fun l => outer b (get q l)

def transposeRow {s : Nat} (m : Nat) (v : Big) (q : Parts s) : Big × Big :=
  let z := split s radix v
  (tab m fun j => inner z (get q j).1, tab m fun j => inner z (get q j).2)

def columns (r m : Nat) (D : Nat → Big × Big) : Parts r :=
  arr m fun j =>
    (split r radix (tab r fun k => val (D k).1 j),
     split r radix (tab r fun k => val (D k).2 j))

def back (r n m : Nat) (A : Chart) (D : Nat → Big × Big) : Limit.Inputs :=
  let t := columns r m D
  let a := transpose A r n
  arr n fun i => tab m fun j => outer (get a i) (get t j)

end ThreeSat.Roll

