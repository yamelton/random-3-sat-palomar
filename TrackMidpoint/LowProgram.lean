module
public import TrackMidpoint.LowAfter
import all TrackMidpoint.LowAfter
public import TrackMidpoint.RowStream
import all TrackMidpoint.RowStream
@[expose] public section


/-! Specialize repeated row and coefficient lookups. Each program is
checked for equality with a generic iteration over the public table.
Executing the program then only requires the arithmetic operations. -/
namespace TrackMidpoint.Low.Program
open TrackPower.Dense
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Add := Nat → Nat → Nat
abbrev Source := LowRows.Row → Nat → Nat → Nat → Nat → Nat
abbrev Weighted := LowRows.Row → Nat → Nat → Nat
abbrev Compact := Add → Source → Nat
abbrev Expanded := Add → Weighted → Nat

def weigh (f : Weighted) : Source :=
  fun x a b c d =>
    f x (LowWord.apply a b x.re x.im) (LowWord.apply c d x.re x.im)

def piece (t : Nat) : Weighted :=
  fun x u v =>
    Nat.add (Nat.mul x.wideRe (digit 1024 u t)) (Nat.mul x.wideIm (digit 1024 v t))

def compact (r : Nat) (M : Rows) (T : FormData) (a b : Nat) : Compact :=
  fun add f =>
    Nat.rec (motive := fun _ => Nat) 0 (fun k acc =>
      add acc (f (M k) (T k (2*a) (2*b)) (T k (2*a) (2*b+1))
        (T k (2*a+1) (2*b)) (T k (2*a+1) (2*b+1)))) r

def expanded (r : Nat) (M : Rows) (T : FormData) (a b : Nat) : Expanded :=
  fun add f => compact r M T a b add (weigh f)

def runCompact (r sx d : Nat) (p : Compact) :=
  finish r sx (p Nat.add (weigh (piece d)))

def runExpanded (r sx d : Nat) (p : Expanded) :=
  finish r sx (p Nat.add (piece d))

theorem compact_eq (r : Nat) (M : Rows) (T : FormData) (sx a b d : Nat) :
    runCompact r sx d (compact r M T a b) = tile r M T sx a b d := rfl

theorem expanded_eq (r : Nat) (M : Rows) (T : FormData) (sx a b d : Nat) :
    runExpanded r sx d (expanded r M T a b) = tile r M T sx a b d := rfl

theorem compact_valid (r : Nat) (M : Rows) (T : FormData) (sx i z : Nat) (p : Compact)
    (hc : p = compact r M T (i/105) (i/21%5))
    (h : z = runCompact r sx (i%21) p) : SliceOK r M T sx i z := by
  rw [hc,compact_eq] at h
  exact h

theorem expanded_valid (r : Nat) (M : Rows) (T : FormData) (sx i z : Nat) (p : Expanded)
    (hc : p = expanded r M T (i/105) (i/21%5))
    (h : z = runExpanded r sx (i%21) p) : SliceOK r M T sx i z := by
  rw [hc,expanded_eq] at h
  exact h

abbrev Step := Nat → Nat → Nat × Bool → Nat × Bool
abbrev Action := Nat → Nat → Nat → Nat → Nat → Nat
abbrev Line := Step → Action → Nat × Bool

def line (U : Nat → Factor) (W : Nat → Nat) (t n : Nat) : Line :=
  fun add f =>
    Nat.rec (motive := fun _ => Nat × Bool) (0,true) (fun j acc =>
      add j (f j (U j).d (U j).m (W ((t*5+j%5)*21+j/5/8)) (j/5%8)) acc) n

def step : Step :=
  fun i q a =>
    (Nat.add a.1 (Nat.shiftLeft q (Nat.mul 64 i)),a.2 && fits 64 q && Nat.ble 1 q)

def action (gap theta : Nat) (u : Factor) (i : Nat) : Action :=
  fun j d m word lane =>
    let v := Factor.mk d m
    divide (credit gap theta u v i j) (debit u v (read word (i/5) lane))

def execute (gap theta : Nat) (U : Nat → Factor) (i : Nat) (p : Line) :=
  p step (action gap theta (U i) i)

theorem execute_eq (gap theta : Nat) (U : Nat → Factor) (W : Nat → Nat) (i n : Nat) :
    execute gap theta U i (line U W (i%5) n) =
      stream (code gap theta U (get W) i) n := rfl

theorem line_valid (gap theta : Nat) (U : Nat → Factor) (W : Nat → Nat)
    (i z : Nat) (p : Line)
    (hc : p = line U W (i%5) 830) (h : execute gap theta U i p = (z,true)) :
    RowOK gap theta U (get W) i z := by
  rw [hc,execute_eq,stream_eq] at h
  exact h

#print axioms compact_valid
#print axioms expanded_valid
#print axioms line_valid
end TrackMidpoint.Low.Program
