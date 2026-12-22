module
public import TrackGrams.WinRadius
import all TrackGrams.WinRadius
@[expose] public section


/-! Exact replay of the discarded-column angle test. -/
namespace TrackHigh
open ThreeSat Packet Radar Cascade TrackBatch TrackPower
open TrackPower.Window (GridOK Mat)
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def sumNat (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 fun i r => Nat.add r (f i)

theorem sumNat_eq (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℤ)
    (h : ∀ i < n, (f i : ℤ) = g i) : (sumNat f n : ℤ) = Radar.total n g := by
  induction n with
  | zero => unfold Radar.total; rw [show Array.range 0 = #[] from Array.eq_empty_of_size_eq_zero (by simp)]; rfl
  | succ n ih =>
    rw [Radar.total,Array.range_succ,Array.foldl_append]
    change (↑(sumNat f n + f n) : ℤ) = Radar.total n g + g n
    rw [Int.natCast_add,h n (by omega),ih (fun i hi => h i (by omega))]

def energy (N : Nodes) (i : ℕ) :=
  let p := Packet.read N i
  let a := (p.coeff * p.angle).natAbs
  Nat.mul a a

def term (d : Mat) (i j : ℕ) :=
  let a := d i j
  Nat.mul (energy left i) (Nat.mul (energy right j) (Nat.mul a a))

def charge (d : Mat) :=
  sumNat (fun i => sumNat (fun j => term d i (Nat.add 5 j)) 86) 166

def angleTest (b : Band) (d : Mat) :=
  decide (b.theta1*b.theta*(charge d : ℤ) ≤
    (b.theta-b.theta1)*(b.res-b.eps)*(Tint.R*fDen)^2)

theorem energy_eq (N : Nodes) (i : ℕ) :
    (energy N i : ℤ) = ((Packet.read N i).coeff * (Packet.read N i).angle)^2 := by
  let x := (Packet.read N i).coeff * (Packet.read N i).angle
  change (↑(x.natAbs * x.natAbs) : ℤ) = x^2
  rw [Int.natCast_mul,← pow_two,Int.natAbs_sq]

theorem term_eq {G : Limit.Grid} {x v d : Mat} (hg : GridOK G x v d)
    {i j : ℕ} (hi : i < 166) (hj : j < 91) :
    (term d i j : ℤ) = piece left right G i j ^ 2 := by
  rw [piece,hg i hi j hj]
  change (↑(energy left i * (energy right j * (d i j * d i j))) : ℤ) =
    (fNum left right i j * (d i j : ℤ)) ^ 2
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,energy_eq,energy_eq]
  unfold fNum
  ring

theorem charge_eq {G : Limit.Grid} {x v d : Mat} (hg : GridOK G x v d) :
    (charge d : ℤ) = remainder left right G := by
  rw [charge,remainder,left_size,right_size]
  refine sumNat_eq 166 _ _ fun i hi => ?_
  refine sumNat_eq 86 _ _ fun j hj => ?_
  exact term_eq hg hi (show 5+j < 91 by omega)

theorem angle_ok {G : Limit.Grid} {x v d : Mat} (hg : GridOK G x v d)
    {b : Band} (ht : angleTest b d = true) : Cascade.angle left right G b = true := by
  unfold angleTest at ht
  rw [charge_eq hg] at ht
  exact ht

#print axioms angle_ok
end TrackHigh
