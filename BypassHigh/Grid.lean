module
public import BypassHigh.Polynomial
import all BypassHigh.Polynomial
@[expose] public section


/-! A rational enclosure on fifty intervals of each of the two root
coordinates. The numerator and denominator are evaluated as naturals. -/
namespace BypassHigh.Polynomial
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000

def series (x y n : ℕ) := Nat.rec (motive:=fun _ => ℕ) 1
  (fun i r => Nat.add (Nat.mul y r) (Nat.mul (Nat.add i 2) (Nat.pow x (Nat.add i 1)))) n

def xGrid (i : ℕ) := Nat.sub (50^6) (Nat.pow i 6)
def yGrid (j : ℕ) := Nat.sub (50^6) (Nat.pow (Nat.mul 50 j) 3)

def check (i j : ℕ) :=
  let a := Nat.add i 1
  let u := Nat.pow a 2
  let v := Nat.mul 50 (Nat.add j 1)
  let s := Nat.add (Nat.add (Nat.pow u 2) (Nat.mul u v)) (Nat.pow v 2)
  let w := series (xGrid i) (yGrid j) 19
  Nat.ble (Nat.mul (Nat.mul (Nat.pow a 5) (Nat.pow s 2)) w)
    (Nat.mul (Nat.mul 2 (Nat.add u (Nat.mul 2 v))) (50^125))

def row (i : ℕ) := (List.range 50).all (check i)
theorem certified : (List.range 50).all row = true := by decide +kernel

theorem at_cell {i j : ℕ} (hi : i < 50) (hj : j < 50) : check i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp certified i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)

#print axioms certified
end BypassHigh.Polynomial
