module
public import TrackReference.Rows
import all TrackReference.Rows
@[expose] public section


/-! A symmetric product only needs its diagonal and one triangle.
The following decomposition checks the digit of each suffix of a
single rule, halving the number of fixed logarithms. -/

namespace TrackReference
open ThreeSat ThreeSat.Reference ThreeSat.Quadrature Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def phi (e x y : ℕ) := fixedNat e (Nat.sub (Nat.pow 2 e) (Nat.mul x y))
def within (e x : ℕ) (Q : Rule) := weighted (phi e x) Q

theorem phi_symm (e x y : ℕ) : phi e x y = phi e y x := by
  unfold phi
  rw [show Nat.mul x y = Nat.mul y x from Nat.mul_comm ..]

theorem pair_left (e : ℕ) (p : Point) (Q R : Rule) :
    pairNat e (p::Q) R = p.2.toNat * within e p.1.toNat R + pairNat e Q R := rfl

theorem pair_right (e : ℕ) (p : Point) (Q R : Rule) :
    pairNat e Q (p::R) = p.2.toNat * within e p.1.toNat Q + pairNat e Q R := by
  induction Q with
  | nil =>
    change 0 = p.2.toNat * 0 + 0
    simp
  | cons q Q ih =>
    rw [pair_left,ih,pair_left]
    change q.2.toNat * (p.2.toNat * phi e q.1.toNat p.1.toNat + within e q.1.toNat R) +
      _ = p.2.toNat * (q.2.toNat * phi e p.1.toNat q.1.toNat + within e p.1.toNat Q) +
      (q.2.toNat * within e q.1.toNat R + pairNat e Q R)
    rw [phi_symm e q.1.toNat p.1.toNat]
    ring

def diagRow (e : ℕ) : Rule → ℕ
  | [] => 0
  | p :: R =>
    let x := p.1.toNat
    let w := p.2.toNat
    Nat.mul w (Nat.add (Nat.mul w (phi e x x)) (Nat.mul 2 (within e x R)))

theorem diag_cons (e : ℕ) (Q : Rule) :
    pairNat e Q Q = diagRow e Q + pairNat e Q.tail Q.tail := by
  cases Q with
  | nil => rfl
  | cons p Q =>
    rw [pair_left,pair_right,List.tail_cons]
    change p.2.toNat * (p.2.toNat * phi e p.1.toNat p.1.toNat + within e p.1.toNat Q) +
      (p.2.toNat * within e p.1.toNat Q + pairNat e Q Q) =
      p.2.toNat * (p.2.toNat * phi e p.1.toNat p.1.toNat + 2 * within e p.1.toNat Q) +
      pairNat e Q Q
    ring


end TrackReference
