module
public import BypassLow.Next.Integer
import all BypassLow.Next.Integer
public import TrackBatch.PriceData
import all TrackBatch.PriceData
@[expose] public section


/-! A natural number evaluator for the nine columns. We use the original
two-row blocks, root proposal (including fallback), rounding and totals. -/
namespace BypassNext.Prices
open TrackBatch.Prices (root ceilCost Rule total)

def mix (D s A B q j : Nat) :=
  let v := Nat.mul 20 D
  let c := ceilCost (Nat.mul (Nat.mul 20 A) B) (Nat.mul B (Nat.sub v (Nat.mul s A)))
    (Nat.add (Nat.mul (Nat.mul s A) (Nat.sub D B)) (Nat.mul (Nat.mul 20 B) D)) j
  let w := ceilCost (Nat.mul 20 (Nat.add q 1)) (Nat.sub v (Nat.mul s q))
    (Nat.sub (Nat.add v (Nat.mul s D)) (Nat.mul s (Nat.add q 1))) j
  Nat.add (Nat.mul 338 c) (Nat.mul 171 w)

def cost (D A B j : Nat) :=
  let x := Nat.mul A B
  let q := root x 10
  bif (Nat.ble (Nat.mul q q) x && Nat.ble x (Nat.mul (Nat.add q 1) (Nat.add q 1))) then
    Nat.add (Nat.add (Nat.mul 528 (mix D 17 A B q j)) (Nat.mul 462 (mix D 10 A B q j)))
      (Nat.mul 10 (mix D 0 A B q j))
  else 1000000000000

noncomputable def subtotal (D : Nat) (L R : Rule) (j : Nat) :=
  total L (fun A => total R (fun B => cost D A B j))

def nine (a b c d e f g h i : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | _ => i

def check (f g : Nat → Nat) :=
  TrackBatch.Prices.check f g && Nat.beq (f 7) (g 7) && Nat.beq (f 8) (g 8)

end BypassNext.Prices
