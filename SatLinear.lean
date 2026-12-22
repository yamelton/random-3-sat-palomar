module
public import Std
@[expose] public section


/-! Fast dense integer contractions. Theorems in ThreeSat.Linear
verify that the results agree with the exact products whenever the
checked bounds suffice, with a fallback to unbounded integers. -/

namespace ThreeSat.Linear

abbrev Row := Array Int64
abbrev Big := Array Int

def dotLoop (a b : Row) : Nat → Int64 → Int64
  | 0, s => s
  | n+1, s => dotLoop a b n (s+a.getD n 0*b.getD n 0)

def dotFast (n : Nat) (a b : Row) := (dotLoop a b n 0).toInt

def dotBigLoop (a b : Big) : Nat → Int → Int
  | 0, s => s
  | n+1, s => dotBigLoop a b n (s+a.getD n 0*b.getD n 0)

def dotBig (n : Nat) (a b : Big) := dotBigLoop a b n 0

def val (a : Big) (i : Nat) := a.getD i 0
def tab (n : Nat) (f : Nat → Int) : Big :=
  Array.ofFn fun i : Fin n => f i.val

def stats (a : Big) : Nat → Int × Int
  | 0 => (0,0)
  | j+1 =>
    let g := stats a j
    let x := max (val a j) (-val a j)
    (g.1+x,max g.2 x)

structure Pack (n : Nat) where
  data : Big
  bound : Int × Int
  fast : Row
  bounds : bound = stats data n
  word : fast = data.map Int64.ofInt

def pack (n : Nat) (a : Big) : Pack n :=
  ⟨a, stats a n, a.map Int64.ofInt, rfl,rfl⟩
def row (n : Nat) (f : Nat → Int) := pack n (tab n f)

def dot {n : Nat} (a b : Pack n) :=
  if min (a.bound.1*b.bound.2) (b.bound.1*a.bound.2) < 2^63 then
    dotFast n a.fast b.fast
  else dotBig n a.data b.data

structure Split (n : Nat) where
  hi : Pack n
  lo : Pack n

def split (n : Nat) (d : Int) (a : Big) : Split n :=
  ⟨pack n (a.map (· / d)),pack n (a.map (· % d))⟩

def exactDot {n : Nat} (d : Int) (a b : Split n) : Int :=
  d * (d * dot a.hi b.hi + dot a.hi b.lo + dot a.lo b.hi) + dot a.lo b.lo

def oneDot {n : Nat} (d : Int) (a : Pack n) (b : Split n) : Int :=
  d * dot a b.hi + dot a b.lo

end ThreeSat.Linear
