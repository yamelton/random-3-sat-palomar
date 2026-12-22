module
public import SatLinear
import all SatLinear
@[expose] public section


/-! Generating and checking a decomposition into a real Gram matrix
and an error matrix with uniformly small entries. The generator is
only a heuristic. The result is checked against every ordered entry. -/
namespace ThreeSat.Linear

abbrev Grid := Nat → Nat → Int
def norm : Int := 2^56

def pivot (x : Int) : Nat → Int
  | 0 => 2^(x.natAbs.log2/2+1)
  | j+1 => let t := pivot x j; (t+x/t)/2

def step (h : Grid) (slack : Int) (prev : Array Row) (i : Nat) : Row :=
  let v : Row := (Array.range i).foldl (fun (v : Row) j =>
    let w := prev.getD j #[]
    let d := (w.getD j 0).toInt
    v.push (Int64.ofInt ((h i j - dotFast j v w + d/2)/d))) #[]
  v.push (Int64.ofInt (pivot (h i i - slack - dotFast i v v) 8))

def proposal (n : Nat) (h : Grid) (slack : Int) : Array (Pack n) :=
  let A := (Array.range n).foldl (fun a i => a.push (step h slack a i)) #[]
  A.map (fun v => pack n (v.map Int64.toInt))

instance (n : Nat) : Inhabited (Pack n) := ⟨pack n #[]⟩

def guess {n : Nat} (a : Array (Pack n)) (i : Nat) :=
  a.getD i default

def gram {n : Nat} (a : Array (Pack n)) (i j : Nat) :=
  dot (guess a i) (guess a j)

def delta (s : Int) (i j : Nat) := if i=j then s else 0
def checkGram {n : Nat} (a : Array (Pack n)) (h : Grid) (s e : Int) :=
  (List.range n).all fun i => (List.range n).all fun j =>
    decide ((h i j-gram a i j-delta s i j).natAbs ≤ e)

def check (n : Nat) (h : Grid) (s e : Int) :=
  checkGram (proposal n h s) h s e

end ThreeSat.Linear
