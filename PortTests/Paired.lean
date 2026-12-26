module
public import TrackGrams.WinCross
import all TrackGrams.WinCross
@[expose] public section

/-! Test the two reflection signs with distinct adjacent weights, boundary
digits, a non-power-of-two width and both reasons to use the fallback. -/
namespace PortTests.Paired
open TrackBatch TrackHigh.Paired
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false

def word (f : ℕ → ℕ) (n : ℕ) :=
  data (Nat.rec (motive := fun _ => Nat) 0 (fun i z => z + (f i <<< (128*i))) n)

def x (n : ℕ) := word (fun i =>
  if i%4 == 0 then 0 else if i%4 == 3 then 2^64 else 2^63 + i*i) n

def y (n : ℕ) (flip : Bool) :=
  word (fun i =>
    let v := if i < 2 then 0 else 2^47 + 3*(i/2)
    if flip && i%2 == 0 then 2^48-v else v) n

def agrees (n : ℕ) (b : Bool) (x y : Radix.Data) :=
  decide (TrackHigh.Paired.inner n b x y = Radix.inner 128 n (2^63) (2^47) x y)

theorem real : paired false 6 (y 12 false).word = true ∧
    agrees 12 false (x 12) (y 12 false) = true := by decide +kernel

theorem imaginary : paired true 6 (y 12 true).word = true ∧
    agrees 12 true (x 12) (y 12 true) = true := by decide +kernel

theorem different : paired true 6 (y 12 false).word = false ∧
    agrees 12 true (x 12) (y 12 false) = true := by decide +kernel

theorem short : agrees 6 false (x 6) (y 6 false) = true := by decide +kernel

/-- Include a negative diagonal and an inexact negative quotient. -/
def compare (s i j : ℕ) (f : ℤ) (b : Bool) :=
  let band : ThreeSat.Cascade.Band := { (default : ThreeSat.Cascade.Band) with s, f }
  let r := fun k : ℕ => 2^46 + 17*k
  let d := TrackHigh.dot s i j (x s) (y s b)
  let z := (TrackHigh.formula band r i j d + Gram.code).toNat
  cell band r i j z (x s) (y s b)

theorem entries : compare 12 3 3 (-337) true && compare 12 2 0 0 false &&
    compare 12 3 2 0 false && compare 12 2 1 0 true &&
    compare 12 1 1 337 false && compare 6 0 0 337 false := by decide +kernel

theorem reject : charge 0 1 0 (1 <<< 400) 0 = false ∧
    charge 0 1 Gram.code 1 0 = false := by decide +kernel

#print axioms TrackHigh.Paired.cell_ok
#print axioms TrackHigh.Paired.dot_eq
#print axioms real
#print axioms imaginary
end PortTests.Paired
