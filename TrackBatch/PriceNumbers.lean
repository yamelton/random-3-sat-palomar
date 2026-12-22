module
public import SatProfile
import all SatProfile
@[expose] public section


namespace TrackBatch
namespace Prices

/-- Try to locate ⌊log₄(x)⌋ by six bisections. The caller validates both
bounds, so no hypothesis about the magnitude or positivity of x is needed. -/
def propose (x : Nat) :=
  let step := fun a k => bif Nat.ble (Nat.pow 2 (Nat.mul 2 (Nat.add a k))) x then Nat.add a k else a
  step (step (step (step (step (step 110 32) 16) 8) 4) 2) 1

def level (x : Nat) :=
  let a := propose x
  bif Nat.ble (Nat.pow 2 (Nat.mul 2 a)) x &&
      !(Nat.ble (Nat.pow 2 (Nat.mul 2 (Nat.add a 1))) x)
  then a else Nat.div x.log2 2

def root (x : Nat) (k : Nat) := Nat.rec (motive := fun _ => Nat)
  (Nat.pow 2 (Nat.add (level x) 1))
  (fun _ t => Nat.div (Nat.add t (Nat.div x t)) 2) k

def ceilCost (u v w j : Nat) :=
  Nat.add (Nat.div (Nat.mul (Nat.mul 1000000 u) (Nat.pow v j)) (Nat.pow w (Nat.add j 1))) 1

def mix (D s A B q j : Nat) :=
  let v := Nat.mul 20 D
  let c := ceilCost (Nat.mul (Nat.mul 20 A) B) (Nat.mul B (Nat.sub v (Nat.mul s A)))
    (Nat.add (Nat.mul (Nat.mul s A) (Nat.sub D B)) (Nat.mul (Nat.mul 20 B) D)) j
  let w := ceilCost (Nat.mul 20 (Nat.add q 1)) (Nat.sub v (Nat.mul s q))
    (Nat.sub (Nat.add v (Nat.mul s D)) (Nat.mul s (Nat.add q 1))) j
  Nat.add (Nat.mul 20 c) (Nat.mul 11 w)

def cost (D A B j : Nat) :=
  let x := Nat.mul A B
  let q := root x 10
  bif (Nat.ble (Nat.mul q q) x && Nat.ble x (Nat.mul (Nat.add q 1) (Nat.add q 1))) then
    Nat.add (Nat.add (Nat.mul 28 (mix D 20 A B q j)) (Nat.mul 69 (mix D 11 A B q j)))
      (Nat.mul 3 (mix D 0 A B q j))
  else 10000000000

abbrev Rule := List (Nat × Nat)

noncomputable def total (L : Rule) (f : Nat → Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ t => Nat.add (Nat.mul p.2 (f p.1)) t) L

noncomputable def subtotal (D : Nat) (L R : Rule) (j : Nat) :=
  total L (fun A => total R (fun B => cost D A B j))

def isSeven (f : Nat → Nat) (a b c d e g h : Nat) : Bool :=
  Nat.beq (f 0) a && Nat.beq (f 1) b && Nat.beq (f 2) c &&
  Nat.beq (f 3) d && Nat.beq (f 4) e && Nat.beq (f 5) g && Nat.beq (f 6) h

end Prices
end TrackBatch

namespace TrackBatch.Prices

def denom : Nat := 22835963083295358096932575511191922182123945984

def seven (a b c d e g h : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => g
  | _ => h

def check (f g : Nat → Nat) :=
  isSeven f (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6)

end TrackBatch.Prices
